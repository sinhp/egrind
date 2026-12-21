/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Lean
import EGrind.Attr

open Lean Meta Elab Tactic

namespace EGrind

/-- An E-graph backed by an uncompressed spanning forest.
    `parents[i] = some (p, pf, forward)` means:
    - `forward = true`  => `pf : exprs[i] = exprs[p]`
    - `forward = false` => `pf : exprs[p] = exprs[i]` -/
structure CCState where
  exprs   : Array Expr := #[]
  parents : Array (Option (Nat × Expr × Bool)) := #[]
  apps    : Array (Nat × Nat × Nat) := #[]  -- (appId, fnId, argId)
  deriving Inhabited

def CCState.findId? (cc : CCState) (e : Expr) : Option Nat :=
  cc.exprs.findIdx? (fun x => x == e)

def CCState.addTerm (cc : CCState) (e : Expr) : CCState × Nat :=
  match e with
  | .mdata _ inner => cc.addTerm inner
  | .app fn arg =>
    match cc.findId? e with
    | some id => (cc, id)
    | none =>
      let (cc, fnId) := cc.addTerm fn
      let (cc, argId) := cc.addTerm arg
      let id := cc.exprs.size
      ({ exprs   := cc.exprs.push e
         parents := cc.parents.push none
         apps    := cc.apps.push (id, fnId, argId) }, id)
  | _ =>
    match cc.findId? e with
    | some id => (cc, id)
    | none =>
      let id := cc.exprs.size
      ({ cc with
         exprs   := cc.exprs.push e
         parents := cc.parents.push none }, id)
termination_by e

partial def CCState.root (cc : CCState) (i : Nat) : Nat :=
  match cc.parents[i]! with
  | none => i
  | some (p, _, _) => cc.root p

private partial def reRootGo (cc : CCState) (cur : Nat)
    (prev : Option (Nat × Expr × Bool)) : CCState :=
  match cc.parents[cur]! with
  | none => { cc with parents := cc.parents.set! cur prev }
  | some (p, pf, dir) =>
    let cc' := { cc with parents := cc.parents.set! cur prev }
    reRootGo cc' p (some (cur, pf, !dir))

def CCState.reRoot (cc : CCState) (x : Nat) : CCState :=
  reRootGo cc x none

def CCState.merge (cc : CCState) (a b : Nat) (pf : Expr) : CCState × Bool :=
  if cc.root a == cc.root b then
    (cc, false)
  else
    let cc := cc.reRoot a
    ({ cc with parents := cc.parents.set! a (some (b, pf, true)) }, true)

partial def CCState.ancestors (cc : CCState) (i : Nat) (acc : Array Nat := #[]) : Array Nat :=
  let acc := acc.push i
  match cc.parents[i]! with
  | none => acc
  | some (p, _, _) => cc.ancestors p acc

partial def CCState.pathProof (cc : CCState) (cur target : Nat)
    (acc? : Option Expr := none) : MetaM Expr := do
  if cur == target then
    match acc? with
    | some acc => return acc
    | none => mkEqRefl cc.exprs[cur]!
  else
    match cc.parents[cur]! with
    | none => throwError "egrind: internal error (missing ancestor)"
    | some (p, pf, forward) =>
      let step ← if forward then pure pf else mkEqSymm pf
      let acc ← match acc? with
        | none => pure step
        | some a => mkEqTrans a step
      cc.pathProof p target (some acc)

/-- Extract a direct `Eq.refl`/`Eq.symm`/`Eq.trans` proof of `exprs[a] = exprs[b]`. -/
def CCState.explain (cc : CCState) (a b : Nat) : MetaM (Option Expr) := do
  if a == b then
    return some (← mkEqRefl cc.exprs[a]!)
  let ancA := cc.ancestors a
  let ancB := cc.ancestors b
  match ancA.find? (fun x => ancB.contains x) with
  | none => return none
  | some lca =>
    if a == lca then
      return some (← mkEqSymm (← cc.pathProof b lca))
    else if b == lca then
      return some (← cc.pathProof a lca)
    else
      let pfA ← cc.pathProof a lca
      let pfB ← cc.pathProof b lca
      return some (← mkEqTrans pfA (← mkEqSymm pfB))

/-- Safe wrapper around `mkCongrArg` / `mkCongrFun` / `mkCongr` for non-dependent apps. -/
def mkAppCongr? (f1 f2 a1 a2 pfF pfA : Expr) : MetaM (Option Expr) := do
  try
    let pf ←
      if f1 == f2 && a1 == a2 then mkEqRefl (mkApp f1 a1)
      else if f1 == f2 then mkCongrArg f1 pfA
      else if a1 == a2 then mkCongrFun pfF a1
      else mkCongr pfF pfA
    let ty ← inferType pf
    let expected ← mkEq (mkApp f1 a1) (mkApp f2 a2)
    if ← withoutModifyingState (isDefEq ty expected) then
      return some pf
    else
      return none
  catch _ =>
    return none

def closeCongruence (cc : CCState) : MetaM (CCState × Bool) := do
  let mut cc := cc
  let mut changed := false
  let apps := cc.apps
  for i in [:apps.size] do
    let (id1, fn1, arg1) := apps[i]!
    for j in [i + 1 : apps.size] do
      let (id2, fn2, arg2) := apps[j]!
      if cc.root id1 == cc.root id2 then
        continue
      if cc.root fn1 == cc.root fn2 && cc.root arg1 == cc.root arg2 then
        if let (some pfF, some pfA) := (← cc.explain fn1 fn2, ← cc.explain arg1 arg2) then
          if let some pf ← mkAppCongr? cc.exprs[fn1]! cc.exprs[fn2]!
                                       cc.exprs[arg1]! cc.exprs[arg2]! pfF pfA then
            let (cc', merged) := cc.merge id1 id2 pf
            if merged then
              cc := cc'
              changed := true
  return (cc, changed)

def saturateCongruence (cc : CCState) (maxIters : Nat := 16) : MetaM CCState := do
  let mut cc := cc
  for _ in [:maxIters] do
    let (cc', changed) ← closeCongruence cc
    cc := cc'
    if !changed then break
  return cc

/-- Match `pat` (whose holes are metavariables) against node `nodeId` modulo the E-graph.
    Each returned pair `(mctx, pf)` satisfies `pf : exprs[nodeId] = instantiateMVars(pat)`
    under `mctx`. -/
partial def eMatch (cc : CCState) (pat : Expr) (nodeId : Nat)
    (maxMatches : Nat := 16) : MetaM (Array (MetavarContext × Expr)) := do
  let mut results : Array (MetavarContext × Expr) := #[]
  if pat.isMVar then
    if !(← pat.mvarId!.isAssigned) then
      let s ← saveState
      try
        if ← withTransparency .instances (isDefEq pat cc.exprs[nodeId]!) then
          let pf ← mkEqRefl cc.exprs[nodeId]!
          return #[(← getMCtx, pf)]
      finally
        s.restore
      return #[]
  let r := cc.root nodeId
  for v in [:cc.exprs.size] do
    if results.size ≥ maxMatches then break
    if cc.root v != r then continue
    -- 1. Direct match against class member `v`
    let s ← saveState
    try
      if ← withTransparency .instances (isDefEq pat cc.exprs[v]!) then
        if let some bridge ← cc.explain nodeId v then
          results := results.push (← getMCtx, bridge)
          continue
    finally
      s.restore
    -- 2. Structural E-match on binary application `patFn patArg` vs `vFn vArg`
    if let .app patFn patArg := pat then
      if let some (fnId, argId) := cc.apps.findSome? fun (aid, fid, gid) =>
          if aid == v then some (fid, gid) else none then
        let fnMatches ← eMatch cc patFn fnId maxMatches
        for (mctx1, pfFn) in fnMatches do
          if results.size ≥ maxMatches then break
          let s1 ← saveState
          try
            setMCtx mctx1
            let argMatches ← eMatch cc patArg argId maxMatches
            for (mctx2, pfArg) in argMatches do
              if results.size ≥ maxMatches then break
              let s2 ← saveState
              try
                setMCtx mctx2
                let patFn'  ← instantiateMVars patFn
                let patArg' ← instantiateMVars patArg
                let pfFn'   ← instantiateMVars pfFn
                let pfArg'  ← instantiateMVars pfArg
                if let some stepPf ← mkAppCongr? cc.exprs[fnId]! patFn'
                                                 cc.exprs[argId]! patArg' pfFn' pfArg' then
                  if let some bridge ← cc.explain nodeId v then
                    let fullPf ← mkEqTrans bridge stepPf
                    results := results.push (mctx2, fullPf)
              finally
                s2.restore
          finally
            s1.restore
  return results

def eMatchRound (cc : CCState) (rules : Array Expr) : MetaM (CCState × Bool) := do
  let mut cc := cc
  let mut changed := false
  let nodeCount := cc.exprs.size
  for ruleProof in rules do
    let ruleTy ← inferType ruleProof
    for nodeId in [:nodeCount] do
      let s ← saveState
      try
        let (mvars, binderInfos, body) ← forallMetaTelescopeReducing ruleTy
        if let some (_, patLhs, patRhs) ← matchEq? (← instantiateMVars body) then
          let found ← eMatch cc patLhs nodeId
          for (mctx, matchPf) in found do
            let sm ← saveState
            try
              setMCtx mctx
              let mut ok := true
              for (mv, bi) in mvars.zip binderInfos do
                if !(← mv.mvarId!.isAssigned) then
                  if bi.isInstImplicit then
                    try
                      let inst ← synthInstance (← inferType mv)
                      mv.mvarId!.assign inst
                    catch _ =>
                      ok := false
                  else
                    ok := false
              if ok then
                let rulePf  ← instantiateMVars (mkAppN ruleProof mvars)
                let rhsInst ← instantiateMVars patRhs
                let matchPf ← instantiateMVars matchPf
                if !rhsInst.hasExprMVar && !rulePf.hasExprMVar && !matchPf.hasExprMVar then
                  let fullPf ← mkEqTrans matchPf rulePf
                  let (cc', rhsId) := cc.addTerm rhsInst
                  let (cc'', merged) := cc'.merge nodeId rhsId fullPf
                  if merged then
                    cc := cc''
                    changed := true
            finally
              sm.restore
      finally
        s.restore
  return (cc, changed)

def isEqualityRule (pf : Expr) : MetaM Bool := do
  let ty ← inferType pf
  forallTelescopeReducing ty fun _ body =>
    return (← matchEq? body).isSome

end EGrind

syntax (name := egrind) "egrind" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| egrind $[[$args,*]]?) => do
    let goal ← getMainGoal
    let (_, goal) ← goal.intros
    goal.withContext do
      let target ← instantiateMVars (← goal.getType)
      let some (_, lhs, rhs) ← matchEq? target
        | throwError "egrind: expected an equality goal `lhs = rhs`, got{indentExpr target}"
      let mut cc : EGrind.CCState := {}
      let (cc1, lhsId) := cc.addTerm lhs
      let (cc2, rhsId) := cc1.addTerm rhs
      cc := cc2
      let mut rules : Array Expr := #[]
      -- Ingest local equality hypotheses (ground or quantified)
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if let some (_, a, b) ← matchEq? ty then
          let (cc', aId) := cc.addTerm a
          let (cc'', bId) := cc'.addTerm b
          let (cc''', _) := cc''.merge aId bId ldecl.toExpr
          cc := cc'''
        else if ← EGrind.isEqualityRule ldecl.toExpr then
          rules := rules.push ldecl.toExpr
      -- Ingest user-supplied lemma rules
      for n in EGrind.egrindExt.getState (← getEnv) do
        let pf ← mkConstWithFreshMVarLevels n
        if ← EGrind.isEqualityRule pf then
          rules := rules.push pf
      let argElems := (args.map (·.getElems)).getD #[]
      for arg in argElems do
        -- A bare global lemma name is used as a constant, so its implicit and
        -- instance arguments stay open for E-matching instead of getting stuck.
        let pf ← match arg with
          | `($id:ident) =>
            try mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo id)
            catch _ => elabTerm arg none
          | _ => elabTerm arg none
        if ← EGrind.isEqualityRule pf then
          rules := rules.push pf
        else
          throwError "egrind: rule is not an equality{indentExpr (← inferType pf)}"
      -- Main saturation loop: stop immediately when lhs and rhs merge
      for _ in [:5] do
        cc ← EGrind.saturateCongruence cc
        if let some pf ← cc.explain lhsId rhsId then
          goal.assign pf
          return
        let (cc', changed) ← EGrind.eMatchRound cc rules
        cc := cc'
        if !changed then break
      cc ← EGrind.saturateCongruence cc
      if let some pf ← cc.explain lhsId rhsId then
        goal.assign pf
      else
        throwError "egrind: failed to connect{indentExpr lhs}\nand{indentExpr rhs}"
