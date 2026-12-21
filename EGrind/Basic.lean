/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import EGrind.Attr

/-!
# `egrind`: constructive equational E-graph reasoning

`egrind` proves `lhs = rhs` from local equations, quantified rules and `@[egrind]` lemmas.
Every proof it builds uses only `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, `congrFun`,
`congr` and instances of the given rules, so it adds no axioms.

The implementation follows the standard designs from the SMT literature:

* **Hash-consed terms.** Each distinct term is one node; lookup is a hash-map probe.
* **Congruence closure** (Downey–Sethi–Tarjan; Nieuwenhuis–Oliveras, *Fast congruence
  closure and extensions*, 2007). Union-find with union by size and eager representatives,
  class member lists, use-lists and a signature table make closure incremental:
  merging two classes only revisits the applications that use the smaller class.
* **Proof forest with lazy explanations** (Nieuwenhuis–Oliveras). Each edge records
  *why* two nodes were merged: an equation, or a congruence between two applications.
  Proof terms are built only once, for the path that connects `lhs` and `rhs`.
* **E-matching** (de Moura–Bjørner, *Efficient E-matching for SMT solvers*, 2007).
  Rule left-hand sides are compiled once to patterns and matched purely syntactically
  modulo the E-graph, starting only from nodes with the right head symbol and arity
  (a head-symbol index). Each rule instance is added once.
* **Instances through congruence.** A matched instance `l = r` is added as an equation
  between `l` and `r`; congruence closure joins `l` to the matched term, so no separate
  match proof is needed.
* **Goal-directed stopping.** Saturation stops as soon as `lhs` and `rhs` share a class.

Applications whose function type is dependent in the argument are congruent only when the
arguments are the same node, since rewriting such an argument would need `HEq`.
-/

open Lean Meta Elab Tactic

namespace EGrind

/-! ## E-graph -/

/-- Head symbol of an application, used to index nodes for E-matching. -/
inductive Head where
  | const (n : Name)
  | fvar (id : FVarId)
  deriving BEq, Hashable, Inhabited

def Head.ofExpr? : Expr → Option Head
  | .const n _ => some (.const n)
  | .fvar id => some (.fvar id)
  | _ => none

/-- Why two nodes are equal: the label of a proof-forest edge. -/
inductive Just where
  /-- `pf : exprs[lhs] = exprs[rhs]`. -/
  | eq (pf : Expr) (lhs rhs : Nat)
  /-- Nodes `u` and `v` are congruent applications. -/
  | congr (u v : Nat)
  deriving Inhabited

/-- The binary application structure of a node `fn arg`. -/
structure AppInfo where
  fn : Nat
  arg : Nat
  /-- The function type is dependent in this argument; congruence then requires the
  argument to be the same node. -/
  dep : Bool
  deriving Inhabited

structure EGraph where
  exprs   : Array Expr := #[]
  ids     : Std.HashMap Expr Nat := {}
  app     : Array (Option AppInfo) := #[]
  /-- Head symbol and number of arguments of `getAppFn`/`getAppArgs`. -/
  head    : Array (Option (Head × Nat)) := #[]
  /-- Node ids of `getAppArgs`. -/
  args    : Array (Array Nat) := #[]
  /-- Representative of each node's class (kept exact: no find needed). -/
  rep     : Array Nat := #[]
  /-- Members of each class, valid at representatives. -/
  members : Array (Array Nat) := #[]
  /-- Applications whose function or argument is in the class, valid at representatives. -/
  uses    : Array (Array Nat) := #[]
  /-- Proof forest: `parent[x] = some (p, j)` where `j` justifies `x = p` (in some direction). -/
  parent  : Array (Option (Nat × Just)) := #[]
  /-- Signature table: `(rep fn, rep arg)` (or the argument node, if dependent) ↦ application. -/
  sig     : Std.HashMap (Nat × Nat) Nat := {}
  /-- Head-symbol index: `(head, arity)` ↦ nodes. -/
  index   : Std.HashMap (Head × Nat) (Array Nat) := {}
  pending : Array (Nat × Nat × Just) := #[]
  /-- Full-application parents of each node: `(parent, argument position)`. -/
  parents : Array (Array (Nat × Nat)) := #[]
  /-- Representatives of classes merged since the last matching round. -/
  dirty   : Array Nat := #[]
  /-- Nodes created since the last matching round. -/
  fresh   : Array Nat := #[]
  /-- Cache: is binder `k` of head `h`'s type dependent? -/
  depCache : Std.HashMap (Head × Nat) Bool := {}
  /-- Cache for `normalize`. -/
  nf : Std.HashMap Expr Expr := {}
  deriving Inhabited

abbrev GM := StateT EGraph MetaM

/-- Is `f`'s type a dependent function type? (Unknown counts as dependent.) -/
def isDepFn (f : Expr) : MetaM Bool := do
  try
    match ← whnf (← inferType f) with
    | .forallE _ _ b _ => return b.hasLooseBVars
    | _ => return true
  catch _ => return true

/-- Is binder `k` of `ty` dependent, read syntactically? `none` if `ty` does not show `k + 1`
binders. Only the bound variable of binder `k` itself counts (`hasLooseBVar _ 0`). -/
def binderDep? : Expr → Nat → Option Bool
  | .forallE _ _ b _, 0 => some (b.hasLooseBVar 0)
  | .forallE _ _ b _, k + 1 => binderDep? b k
  | _, _ => none

/-- Is the function `f` (to be applied to one more argument) dependent? Read from the type
of `f`'s head when possible and cached per `(head, position)`; otherwise inferred. -/
def isDepFnCached (f : Expr) : GM Bool := do
  let k := f.getAppNumArgs
  let some h := Head.ofExpr? f.getAppFn | isDepFn f
  if let some d := (← get).depCache[(h, k)]? then return d
  let ty? ← match h with
    | .const n => pure ((← getEnv).find? n |>.map (·.type))
    | .fvar id => pure ((← getLCtx).find? id |>.map (·.type))
  let d ← match ty?.bind (binderDep? · k) with
    | some d => pure d
    | none => isDepFn f
  modify fun g => { g with depCache := g.depCache.insert (h, k) d }
  return d

/- Performance note: every update goes through `modify`/`modifyGet` with a pure function,
so the state is uniquely referenced and Lean updates its arrays and hash maps in place.
Holding a copy (`let g ← get` followed by `set { g with .. }`) would copy them each time. -/

def newNode (e : Expr) (app : Option AppInfo) : GM Nat := modifyGet fun g => Id.run do
  let id := g.exprs.size
  let hd := (Head.ofExpr? e.getAppFn).map (·, e.getAppNumArgs)
  let args := e.getAppArgs.map fun x => g.ids[x.consumeMData]?.getD id
  let mut g := { g with
    exprs := g.exprs.push e, ids := g.ids.insert e id, app := g.app.push app,
    head := g.head.push hd, args := g.args.push args, rep := g.rep.push id,
    members := g.members.push #[id], uses := g.uses.push #[], parent := g.parent.push none,
    parents := g.parents.push #[], fresh := g.fresh.push id }
  if let some k := hd then
    g := { g with index := g.index.alter k fun
      | some a => some (a.push id)
      | none => some #[id] }
  for j in [:args.size] do
    g := { g with parents := g.parents.modify args[j]! (·.push (id, j)) }
  return (id, g)

def sigKey (g : EGraph) (u : Nat) : Nat × Nat :=
  let i := g.app[u]!.get!
  (g.rep[i.fn]!, if i.dep then i.arg else g.rep[i.arg]!)

/-- Insert application `u` into the signature table, queueing a congruence if an
application with the same signature is already in another class. -/
def insertSig (u : Nat) : GM Unit := modify fun g =>
  let k := sigKey g u
  match g.sig[k]? with
  | some v =>
    if g.rep[v]! != g.rep[u]! then { g with pending := g.pending.push (u, v, .congr u v) }
    else g
  | none => { g with sig := g.sig.insert k u }

/-- Reverse the proof-forest path from `x` to its root, making `x` the root. -/
def EGraph.reroot (g : EGraph) (x : Nat) : EGraph := Id.run do
  let mut g := g
  let mut cur := x
  let mut newParent : Option (Nat × Just) := none
  repeat
    let old := g.parent[cur]!
    g := { g with parent := g.parent.set! cur newParent }
    match old with
    | none => break
    | some (p, j) =>
      newParent := some (cur, j)
      cur := p
  return g

/-- Merge the classes of `a` and `b` (justified by `j`), smaller into larger. Returns the
applications that used the smaller class, which must be re-signed. -/
def EGraph.union (g : EGraph) (a b : Nat) (j : Just) : Array Nat × EGraph := Id.run do
  let (ra, rb) := (g.rep[a]!, g.rep[b]!)
  if ra == rb then return (#[], g)
  -- Union by size: the smaller class (`a`'s, after the swap) joins the larger.
  let (a, b, ra, rb) :=
    if g.members[ra]!.size > g.members[rb]!.size then (b, a, rb, ra) else (a, b, ra, rb)
  let mut g := g.reroot a
  g := { g with parent := g.parent.set! a (some (b, j)) }
  let mems := g.members[ra]!
  let usesA := g.uses[ra]!
  for m in mems do
    g := { g with rep := g.rep.set! m rb }
  g := { g with
    members := (g.members.set! ra #[]).modify rb (· ++ mems)
    uses := (g.uses.set! ra #[]).modify rb (· ++ usesA)
    dirty := g.dirty.push rb }
  return (usesA, g)

/-- Process queued merges until none remain. -/
partial def processPending : GM Unit := do
  let next ← modifyGet fun g => match g.pending.back? with
    | none => (none, g)
    | some t => (some t, { g with pending := g.pending.pop })
  let some (a, b, j) := next | return
  let usesA ← modifyGet (·.union a b j)
  for u in usesA do
    insertSig u
  processPending

/-- `projFn params s rest` where `s` is a constructor application: the selected field,
applied to `rest` and beta-reduced. -/
def projCtor? (info : ProjectionFunctionInfo) (s : Expr) (rest : Array Expr) :
    MetaM (Option Expr) := do
  let .const c _ := s.getAppFn | return none
  let some (.ctorInfo cv) := (← getEnv).find? c | return none
  let fields := s.getAppArgs
  let some fld := fields[cv.numParams + info.i]? | return none
  return some (mkAppN fld rest).headBeta

/-- `s` as a constructor application, if it is one or reduces to one by projecting out of a
constructor or unfolding a (non-instance) definition, such as `F ⋙ G` or `𝟭 C`. -/
partial def ctorView? (s : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let .const c _ := s.getAppFn | return none
  match env.find? c with
  | some (.ctorInfo _) => return some s
  | some (.defnInfo _) =>
    if let some info := env.getProjectionFnInfo? c then
      let args := s.getAppArgs
      let some t := args[info.numParams]? | return none
      let some t ← ctorView? t | return none
      let some s' ← projCtor? info t (args.extract (info.numParams + 1) args.size) | return none
      return ← ctorView? s'
    if isInstanceCore env c then return none
    let some s' ← unfoldDefinition? s | return none
    let s' := s'.headBeta
    if (s'.getAppFn.constName?.bind env.find?) matches some (.ctorInfo _) then
      return some s'
    return none
  | _ => return none

/-- If `e` is a beta-redex or a projection of a constructor (such as `{ app := f, .. }.app X`
or `(F ⋙ G).map f`, after unfolding `F ⋙ G`), its reduct; these are joined to `e` by `rfl`. -/
def reduceStep? (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .lam .. => return some e.headBeta
  | .const n _ =>
    let some info := (← getEnv).getProjectionFnInfo? n | return none
    let args := e.getAppArgs
    let some s := args[info.numParams]? | return none
    let some t ← ctorView? s | return none
    projCtor? info t (args.extract (info.numParams + 1) args.size)
  | _ => return none

/-- `e` with every subterm, implicit arguments included, reduced by `reduceStep?` (cached).
Normalizing implicit arguments matters: `F.map ((𝟭 C).map f)` and `F.map f` differ in the
implicit object `(𝟭 C).obj X` versus `X`, so congruence alone cannot join them. -/
partial def normalize (e : Expr) : GM Expr := do
  if let some n := (← get).nf[e]? then return n
  let n ← match e with
    | .app .. =>
      let args := e.getAppArgs
      let args' ← args.mapM normalize
      let e1 := if (args.zip args').all (fun (a, b) => a.equal b) then e
        else mkAppN e.getAppFn args'
      match ← reduceStep? e1 with
      | some e2 => normalize e2
      | none => pure e1
    | .mdata _ b => normalize b
    | _ => pure e
  modify fun g => { g with nf := (g.nf.insert e n).insert n n }
  return n

/-- Add a term (and its subterms) to the E-graph; returns its node. -/
partial def addTerm (e : Expr) : GM Nat := do
  let e := e.consumeMData
  if let some id := (← get).ids[e]? then return id
  match e with
  | .app f a =>
    let fId ← addTerm f
    let aId ← addTerm a
    let dep ← isDepFnCached f
    let id ← newNode e (some { fn := fId, arg := aId, dep })
    modify fun g =>
      let uses := g.uses.modify g.rep[fId]! (·.push id)
      { g with uses := if dep then uses else uses.modify g.rep[aId]! (·.push id) }
    insertSig id
    processPending
    -- Definitional unfolding: join the term to its normal form by `rfl` (no axioms).
    let n ← normalize e
    unless n == e do
      let r ← addTerm n
      let pf ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e n)
      modify fun g => { g with pending := g.pending.push (id, r, .eq pf id r) }
      processPending
    return id
  | _ => newNode e none

/-- Record `pf : exprs[a] = exprs[b]` and close under congruence. -/
def merge (a b : Nat) (pf : Expr) : GM Unit := do
  modify fun g => { g with pending := g.pending.push (a, b, .eq pf a b) }
  processPending

def EGraph.sameClass (g : EGraph) (a b : Nat) : Bool := g.rep[a]! == g.rep[b]!

/-! ## Explanations -/

def pathToRoot (g : EGraph) (x : Nat) : Array Nat := Id.run do
  let mut path := #[x]
  let mut cur := x
  repeat
    match g.parent[cur]! with
    | some (p, _) => path := path.push p; cur := p
    | none => break
  return path

def transOpt (acc : Option Expr) (step : Expr) : MetaM Expr :=
  match acc with
  | none => pure step
  | some a => mkEqTrans a step

mutual
  /-- A proof of `exprs[a] = exprs[b]` (`none` when `a = b`), for nodes in one class. -/
  partial def explain (g : EGraph) (a b : Nat) : MetaM (Option Expr) := do
    if a == b then return none
    let pa := pathToRoot g a
    let mut pos : Std.HashMap Nat Nat := {}
    for i in [:pa.size] do
      pos := pos.insert pa[i]! i
    let mut pb : Array Nat := #[]
    let mut cur := b
    let mut lca := 0
    repeat
      if let some i := pos[cur]? then
        lca := i
        break
      pb := pb.push cur
      match g.parent[cur]! with
      | some (p, _) => cur := p
      | none => throwError "egrind: internal error (explaining nodes in different classes)"
    let mut pfA : Option Expr := none
    for i in [:lca] do
      let x := pa[i]!
      let (p, j) := g.parent[x]!.get!
      pfA := some (← transOpt pfA (← edgeProof g x p j))
    let mut pfB : Option Expr := none
    for x in pb do
      let (p, j) := g.parent[x]!.get!
      pfB := some (← transOpt pfB (← edgeProof g x p j))
    match pfB with
    | none => return pfA
    | some q => return some (← transOpt pfA (← mkEqSymm q))

  /-- A proof of `exprs[x] = exprs[p]` from the edge label `j`. -/
  partial def edgeProof (g : EGraph) (x _p : Nat) (j : Just) : MetaM Expr := do
    match j with
    | .eq pf l _ => if l == x then pure pf else mkEqSymm pf
    | .congr u v =>
      let pf ← congrProof g u v
      if u == x then pure pf else mkEqSymm pf

  /-- A proof of `exprs[u] = exprs[v]` for congruent applications. -/
  partial def congrProof (g : EGraph) (u v : Nat) : MetaM Expr := do
    let iu := g.app[u]!.get!
    let iv := g.app[v]!.get!
    match ← explain g iu.fn iv.fn, ← explain g iu.arg iv.arg with
    | none, none => mkEqRefl g.exprs[u]!
    | none, some pa => mkCongrArg g.exprs[iu.fn]! pa
    | some pf, none => mkCongrFun pf g.exprs[iu.arg]!
    | some pf, some pa => mkCongr pf pa
end

/-! ## E-matching

Patterns are compiled to instruction sequences for a small matching machine and merged
into one **code tree** per root symbol, so patterns that share structure share work
(de Moura–Bjørner, *Efficient E-matching for SMT solvers*, 2007). After the first round,
matching is incremental: an **inverted path index** maps each class merge to the root
nodes whose matches it can affect, and only those (and newly created nodes) are visited.
-/

/-- A pattern: a rule's left-hand side with its binders as variables. -/
inductive Pat where
  /-- Pattern variable (index into the rule's binders). -/
  | var (i : Nat)
  /-- A closed subterm: matched by hash lookup. -/
  | ground (e : Expr)
  /-- An application with a rigid head; `ls` are the head constant's universe levels. -/
  | app (h : Head) (ls : List Level) (args : Array Pat)
  /-- Cannot be matched syntactically (e.g. a flexible head). -/
  | fail
  deriving Inhabited

partial def compilePat (vars : Std.HashMap MVarId Nat) (e : Expr) : Pat :=
  let e := e.consumeMData
  if !e.hasMVar then .ground e
  else match e with
    | .mvar m => match vars[m]? with
      | some i => .var i
      | none => .fail
    | _ =>
      let args := e.getAppArgs.map (compilePat vars)
      match e.getAppFn with
      | .const n ls => .app (.const n) ls args
      | .fvar id => .app (.fvar id) [] args
      | _ => .fail

partial def Pat.hasFail : Pat → Bool
  | .fail => true
  | .app _ _ ps => ps.any (·.hasFail)
  | _ => false

partial def Pat.varCounts (p : Pat) (acc : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
  match p with
  | .var i => acc.insert i (acc.getD i 0 + 1)
  | .app _ _ ps => ps.foldl (fun a q => q.varCounts a) acc
  | _ => acc

/-- An instruction of the matching machine. Registers hold nodes; level registers hold
the universe levels of the constants heading matched nodes. -/
inductive Instr where
  /-- For each member `m` of the class of register `r` with head `h` and `n` arguments,
  push `m`'s arguments as new registers and its levels as a new level register. -/
  | bind (r : Nat) (h : Head) (n : Nat)
  /-- Continue only if the class of register `r` contains the closed term `e`. -/
  | check (r : Nat) (e : Expr)
  /-- Continue only if registers `r₁` and `r₂` are in the same class. -/
  | compare (r₁ r₂ : Nat)
  /-- Report a match of rule `rule`: the register of each variable, and constraints
  `(pattern level, level register, position)`. -/
  | yield (rule : Nat) (vars : Array (Option Nat)) (levels : Array (Level × Nat × Nat))
  deriving BEq, Inhabited

/-- Instruction sequences of many patterns with a common root symbol, sharing prefixes. -/
inductive CodeTree where
  | node (children : Array (Instr × CodeTree))
  deriving Inhabited

partial def CodeTree.insert : CodeTree → List Instr → CodeTree
  | t, [] => t
  | .node cs, i :: is =>
    match cs.findIdx? (·.1 == i) with
    | some k => .node (cs.modify k fun (j, sub) => (j, sub.insert is))
    | none => .node (cs.push (i, (CodeTree.node #[]).insert is))

structure CompileState where
  nextReg : Nat
  nextLReg : Nat
  varReg : Std.HashMap Nat Nat := {}
  levels : Array (Level × Nat × Nat) := #[]
  code : Array Instr := #[]

mutual
  /-- Emit code matching `p` against register `r`. Registers are allocated in
  instruction order, so equal pattern prefixes compile to equal code. -/
  partial def compileAt (p : Pat) (r : Nat) : StateM CompileState Unit := do
    match p with
    | .var i =>
      match (← get).varReg[i]? with
      | some r₀ => modify fun s => { s with code := s.code.push (.compare r₀ r) }
      | none => modify fun s => { s with varReg := s.varReg.insert i r }
    | .ground e => modify fun s => { s with code := s.code.push (.check r e) }
    | .app h ls ps =>
      let s ← get
      let out := s.nextReg
      let lr := s.nextLReg
      let mut levels := s.levels
      let mut k := 0
      for l in ls do
        levels := levels.push (l, lr, k)
        k := k + 1
      set { s with nextReg := out + ps.size, nextLReg := lr + 1, levels,
                   code := s.code.push (.bind r h ps.size) }
      compileArgs ps out
    | .fail => pure ()

  partial def compileArgs (ps : Array Pat) (base : Nat) : StateM CompileState Unit := do
    for j in [:ps.size] do
      compileAt ps[j]! (base + j)
end

/-- Steps `(head, arity, position)` from a pattern's root down to each position where a
class merge can create a new match: subterm patterns, closed terms, and repeated
variables. Single-occurrence variables match any node, so merges there change nothing. -/
partial def triggerPaths (counts : Std.HashMap Nat Nat) (h : Head) (ps : Array Pat)
    (pre : Array (Head × Nat × Nat)) (acc : Array (Array (Head × Nat × Nat))) :
    Array (Array (Head × Nat × Nat)) := Id.run do
  let mut acc := acc
  for j in [:ps.size] do
    let path := pre.push (h, ps.size, j)
    match ps[j]! with
    | .var i => if counts.getD i 0 ≥ 2 then acc := acc.push path
    | .ground _ => acc := acc.push path
    | .app h' _ ps' => acc := triggerPaths counts h' ps' path (acc.push path)
    | .fail => pure ()
  return acc

/-- Inverted path index lookup: the root nodes that reach class `c` along `path`. -/
def collectRoots (g : EGraph) (path : Array (Head × Nat × Nat)) (c : Nat) : Array Nat := Id.run do
  let mut cur : Array Nat := #[c]
  let mut k := path.size
  while k > 0 do
    k := k - 1
    let (h, n, i) := path[k]!
    let mut next : Std.HashSet Nat := {}
    for r in cur do
      for m in g.members[r]! do
        for (p, i') in g.parents[m]! do
          if i' == i && g.head[p]! == some (h, n) then
            next := next.insert (if k == 0 then p else g.rep[p]!)
    cur := next.toArray
  return cur

/-- A partial match: node bound to each pattern variable, plus universe constraints. -/
structure Subst where
  terms : Array (Option Nat)
  levels : List (Level × Level) := []
  deriving Inhabited

/-- Cap on the matches enumerated from one root node. -/
def maxMatchesPerNode : Nat := 64

def constLevels (e : Expr) : List Level :=
  match e.getAppFn with
  | .const _ ls => ls
  | _ => []

/-- Run a code tree with the given registers, collecting `(rule, match)` pairs. -/
partial def runTree (g : EGraph) (t : CodeTree) (regs : Array Nat)
    (lregs : Array (List Level)) (acc : Array (Nat × Subst)) : Array (Nat × Subst) := Id.run do
  let .node cs := t
  let mut acc := acc
  for (ins, sub) in cs do
    if acc.size ≥ maxMatchesPerNode then break
    match ins with
    | .bind r h n =>
      for m in g.members[g.rep[regs[r]!]!]! do
        if g.head[m]! == some (h, n) then
          acc := runTree g sub (regs ++ g.args[m]!) (lregs.push (constLevels g.exprs[m]!)) acc
    | .check r e =>
      if let some u := g.ids[e]? then
        if g.sameClass u regs[r]! then acc := runTree g sub regs lregs acc
    | .compare r₁ r₂ =>
      if g.sameClass regs[r₁]! regs[r₂]! then acc := runTree g sub regs lregs acc
    | .yield rule vars lv =>
      let terms := vars.map fun o => o.map (regs[·]!)
      let levels := lv.toList.map fun (l, lr, k) => (l, (lregs[lr]!)[k]!)
      acc := acc.push (rule, { terms, levels })
  return acc

/-- A rule `∀ xs, lhs = rhs`, opened once with metavariables for `xs`. -/
structure Rule where
  proof : Expr
  mvars : Array Expr
  binfos : Array BinderInfo
  lhs : Expr
  rhs : Expr
  head : Head
  ls : List Level
  args : Array Pat
  /-- Use the equation right to left. -/
  rev : Bool := false
  deriving Inhabited

/-- Build the instance of `r` given by `s`: a proof of `l = r'` with `l`, `r'` closed. -/
def instantiateRule (g : EGraph) (r : Rule) (s : Subst) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let st ← saveState
  try
    for i in [:r.mvars.size] do
      if let some t := s.terms[i]! then
        r.mvars[i]!.mvarId!.assign g.exprs[t]!
    for (lp, lt) in s.levels do
      unless ← isLevelDefEq lp lt do return none
    for i in [:r.mvars.size] do
      let mv := r.mvars[i]!.mvarId!
      unless ← mv.isAssigned do
        unless r.binfos[i]!.isInstImplicit do return none
        try mv.assign (← synthInstance (← instantiateMVars (← mv.getType)))
        catch _ => return none
    let pf ← instantiateMVars (mkAppN r.proof r.mvars)
    let pf ← if r.rev then mkEqSymm pf else pure pf
    let l ← instantiateMVars r.lhs
    let rhs ← instantiateMVars r.rhs
    if pf.hasMVar || l.hasMVar || rhs.hasMVar then return none
    -- Matching is syntactic; reject the rare instance whose bindings are ill-typed.
    unless ← isTypeCorrect pf do return none
    return some (pf, l, rhs)
  finally
    st.restore

/-- Open a rule. Returns `.inl (pf, a, b)` for a closed equation, `.inr rule` otherwise,
or `none` if the left-hand side has no rigid head to match on. -/
def openRule (pf : Expr) (rev : Bool := false) :
    MetaM (Option ((Expr × Expr × Expr) ⊕ Rule)) := do
  let (mvars, binfos, body) ← forallMetaTelescopeReducing (← inferType pf)
  let some (_, lhs, rhs) ← matchEq? (← instantiateMVars body) | return none
  let (lhs, rhs) := if rev then (rhs, lhs) else (lhs, rhs)
  if mvars.isEmpty && !lhs.hasMVar && !rhs.hasMVar && !pf.hasMVar then
    return some (.inl (← if rev then mkEqSymm pf else pure pf, lhs, rhs))
  let mut vars : Std.HashMap MVarId Nat := {}
  for i in [:mvars.size] do
    vars := vars.insert mvars[i]!.mvarId! i
  match compilePat vars lhs with
  | .app h ls args =>
    return some (.inr { proof := pf, mvars, binfos, lhs, rhs, head := h, ls, args, rev })
  | _ => return none

/-! ## Reusing `@[grind]` equations

Libraries such as Mathlib tag their rewrite lemmas `@[grind =]`, `@[grind =_]` and
`@[grind _=_]`. `egrind` reuses the ones whose symbols all occur in the goal, in the same
direction `grind` would, provided the lemma's own axioms are allowed: none for `egrind`, no
`Classical.choice` for `cgrind`. So reusing them never weakens the guarantee. -/

register_option egrind.grindLemmas : Bool := {
  defValue := true
  descr := "let `egrind` use `@[grind =]`/`@[grind _=_]` lemmas whose axioms are allowed"
}

initialize axiomCache : IO.Ref (Std.HashMap Name (Array Name)) ← IO.mkRef {}

/-- The axioms a declaration depends on (cached). -/
def axiomsOf (n : Name) : CoreM (Array Name) := do
  if let some a := (← axiomCache.get)[n]? then return a
  let a ← collectAxioms n
  axiomCache.modify (·.insert n a)
  return a

/-- Rules from `@[grind]` equations whose symbols are all among `heads` and whose axioms
satisfy `allow`, except those in `skip` (lemma, right to left?), already used. -/
def grindRules (heads : Std.HashSet Name) (allow : Array Name → MetaM Bool)
    (skip : Std.HashSet (Name × Bool) := {}) : MetaM (Array Rule) := do
  let thms := (Lean.Meta.Grind.grindExt.getState (← getEnv)).ematch
  let mut out := #[]
  let mut done := skip
  for n in heads do
    let some (cands, _) := thms.retrieve? n | continue
    for thm in cands do
      let .decl d := thm.origin | continue
      if thms.isErased thm.origin then continue
      unless thm.symbols.all (fun | .const m => heads.contains m | _ => false) do continue
      let dirs : List Bool := match thm.kind with
        | .eqLhs _ => [false]
        | .eqRhs _ => [true]
        | .eqBoth _ => [false, true]
        | _ => []
      for rev in dirs do
        if done.contains (d, rev) then continue
        done := done.insert (d, rev)
        unless ← allow (← axiomsOf d) do continue
        if let some (.inr r) ← openRule (← mkConstWithFreshMVarLevels d) rev then
          out := out.push r
  return out

/-- Code trees and trigger paths, one per root key `(head, arity)`. -/
structure Matcher where
  trees : Std.HashMap (Head × Nat) CodeTree := {}
  paths : Std.HashMap (Head × Nat) (Array (Array (Head × Nat × Nat))) := {}

def Matcher.build (rules : Array Rule) : Matcher := Id.run do
  let mut m : Matcher := {}
  for ri in [:rules.size] do
    let r := rules[ri]!
    let root := Pat.app r.head r.ls r.args
    if root.hasFail then continue
    let key := (r.head, r.args.size)
    let mut levels : Array (Level × Nat × Nat) := #[]
    let mut k := 0
    for l in r.ls do
      levels := levels.push (l, 0, k)
      k := k + 1
    let ((), st) := (compileArgs r.args 0).run
      { nextReg := r.args.size, nextLReg := 1, levels }
    let vars := (Array.range r.mvars.size).map (st.varReg[·]?)
    let code := st.code.push (.yield ri vars st.levels)
    let tree := (m.trees.getD key (.node #[])).insert code.toList
    let paths := m.paths.getD key #[] ++ triggerPaths (root.varCounts {}) r.head r.args #[] #[]
    m := { trees := m.trees.insert key tree, paths := m.paths.insert key paths }
  return m

/-- Below this many candidate roots for a symbol, rounds re-match all of them instead of
using the inverted path index. -/
def incrementalThreshold : Nat := 64

/-- Saturate with `rules` until `lhs` and `rhs` meet; returns a proof of `lhs = rhs`. -/
def prove (lhs rhs : Expr) (eqs : Array (Expr × Expr × Expr)) (rules : Array Rule)
    (extraRules : Std.HashSet Name → MetaM (Array Rule) := fun _ => pure #[])
    (maxRounds : Nat := 20) (maxInstances : Nat := 2000) : GM (Option Expr) := do
  let lId ← addTerm lhs
  let rId ← addTerm rhs
  for (pf, a, b) in eqs do
    merge (← addTerm a) (← addTerm b) pf
  let done : GM (Option Expr) := do
    let g ← get
    if g.sameClass lId rId then
      return some ((← explain g lId rId).getD (← mkEqRefl lhs))
    return none
  if let some pf ← done then return some pf
  -- Rules that depend on which symbols occur (e.g. `@[grind]` equations).
  let heads : Std.HashSet Name := (← get).index.fold (init := {}) fun s k _ =>
    match k with
    | (.const n, _) => s.insert n
    | _ => s
  let rules := rules ++ (← extraRules heads)
  let matcher := Matcher.build rules
  let mut seen : Std.HashSet (Nat × Array Nat) := {}
  let mut added := 0
  for round in [:maxRounds] do
    let g ← get
    modify fun g => { g with dirty := #[], fresh := #[] }
    -- Root candidates: every indexed node in the first round; afterwards only fresh
    -- nodes and the roots the inverted path index reaches from merged classes.
    -- (`dirty` is used only on the incremental path.)
    let dirty : Std.HashSet Nat := g.dirty.foldl (fun s c => s.insert g.rep[c]!) {}
    let mut todo : Array (Nat × Subst × Nat) := #[]
    for (key, tree) in matcher.trees do
      let all := g.index[key]?.getD #[]
      -- The inverted path index pays off only when there are many candidate roots;
      -- for a handful, re-matching them all is cheaper than walking the index.
      let roots : Array Nat ←
        if round == 0 || all.size ≤ incrementalThreshold then pure all
        else do
          let mut set : Std.HashSet Nat := {}
          for u in g.fresh do
            if g.head[u]! == some key then set := set.insert u
          for path in matcher.paths.getD key #[] do
            for c in dirty do
              for u in collectRoots g path c do
                set := set.insert u
          pure set.toArray
      for u in roots do
        for (ri, s) in runTree g tree g.args[u]! #[constLevels g.exprs[u]!] #[] do
          let key := (ri, s.terms.map fun o => match o with
            | some t => g.rep[t]!
            | none => g.exprs.size)
          unless seen.contains key do
            seen := seen.insert key
            todo := todo.push (ri, s, u)
    if todo.isEmpty then break
    for (ri, s, u) in todo do
      if added ≥ maxInstances then break
      if let some (pf, l, r) ← instantiateRule (← get) rules[ri]! s then
        added := added + 1
        let lI ← addTerm l
        let rI ← addTerm r
        merge lI rI pf
        -- The instance's left side normally joins the matched term `u` by congruence. When
        -- a dependent argument differs (e.g. an implicit object `(F ⋙ 𝟭 D).obj X` versus
        -- `F.obj X`), congruence cannot apply; join them by `rfl` if definitionally equal.
        let g ← get
        if g.rep[lI]! != g.rep[u]! then
          let eu := g.exprs[u]!
          if ← withNewMCtxDepth (isDefEq l eu) then
            let rfl ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq l eu)
            merge lI u rfl
        if let some pf ← done then return some pf
  done

def isEqualityRule (pf : Expr) : MetaM Bool := do
  let ty ← inferType pf
  forallTelescopeReducing ty fun _ body =>
    return (← matchEq? body).isSome

end EGrind

/-- A rule argument: a term, optionally `← t` to use the equation right to left. -/
syntax egrindArg := ("← ")? term

/-- Run `egrind` on the main goal with the given rule arguments `(term, right-to-left?)`.
`@[grind]` equations are reused if they add no axiom the goal does not already depend on;
with `choiceFree` (for `cgrind`), if they add no `Classical.choice`. -/
def EGrind.evalEGrind (args : Array (Term × Bool)) (choiceFree : Bool) : TacticM Unit := do
  let goal ← getMainGoal
  let (_, goal) ← goal.intros
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) ← matchEq? target
      | throwError "egrind: expected an equality goal `lhs = rhs`, got{indentExpr target}"
    let lhs ← Core.betaReduce lhs
    let rhs ← Core.betaReduce rhs
    -- Gather rule proofs: local hypotheses, `@[egrind]` lemmas, explicit arguments.
    let mut pfs : Array (Expr × Bool) := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if ← isEqualityRule ldecl.toExpr then
        pfs := pfs.push (ldecl.toExpr, false)
    for (n, rev) in egrindExt.getState (← getEnv) do
      let pf ← mkConstWithFreshMVarLevels n
      if ← isEqualityRule pf then
        pfs := pfs.push (pf, rev)
    for (arg, rev) in args do
      -- A bare global lemma name is used as a constant, so its implicit and
      -- instance arguments stay open for E-matching instead of getting stuck.
      let pf ← match arg with
        | `($id:ident) =>
          try mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo id)
          catch _ => elabTerm arg none
        | _ => elabTerm arg none
      if ← isEqualityRule pf then
        pfs := pfs.push (pf, rev)
      else
        throwError "egrind: rule is not an equality{indentExpr (← inferType pf)}"
    let mut eqs : Array (Expr × Expr × Expr) := #[]
    let mut rules : Array Rule := #[]
    for (pf, rev) in pfs do
      match ← openRule pf rev with
      | some (.inl (pf, a, b)) => eqs := eqs.push (pf, ← Core.betaReduce a, ← Core.betaReduce b)
      | some (.inr r) => rules := rules.push r
      | none => pure ()
    -- A `@[grind]` equation may be used if it adds no axiom the goal does not already
    -- depend on (for `cgrind`: no `Classical.choice` the goal does not already depend on).
    -- The goal's axioms are computed only if some lemma needs the comparison.
    let goalAxsRef ← IO.mkRef (none : Option (Std.HashSet Name))
    let goalAxs : MetaM (Std.HashSet Name) := do
      if let some s := ← goalAxsRef.get then return s
      let mut consts : Std.HashSet Name := {}
      for e in #[target] ++ (← getLCtx).getFVars do
        let ty ← instantiateMVars (← if e.isFVar then inferType e else pure e)
        consts := ty.getUsedConstants.foldl (·.insert ·) consts
      let mut s : Std.HashSet Name := {}
      for c in consts do
        for a in ← axiomsOf c do s := s.insert a
      goalAxsRef.set (some s)
      return s
    let allow : Array Name → MetaM Bool := fun axs => do
      let bad := if choiceFree then axs.filter (· == ``Classical.choice) else axs
      if bad.isEmpty then return true
      let g ← goalAxs
      return bad.all g.contains
    let skip := (egrindExt.getState (← getEnv)).foldl (·.insert ·) {}
    let extra := if egrind.grindLemmas.get (← getOptions) then (grindRules · allow skip)
      else fun _ => pure #[]
    let (pf?, _) ← (prove lhs rhs eqs rules extra).run {}
    match pf? with
    | some pf => goal.assign (← mkExpectedTypeHint pf target)
    | none => throwError "egrind: failed to connect{indentExpr lhs}\nand{indentExpr rhs}"

def EGrind.parseArgs (args : Array (TSyntax ``egrindArg)) : Array (Term × Bool) :=
  args.map fun a => match a with
    | `(egrindArg| ← $t) => (t, true)
    | `(egrindArg| $t:term) => (t, false)
    | _ => (⟨a⟩, false)

/-- `egrind [r₁, ← r₂, …]` proves `lhs = rhs` by congruence closure and E-matching over
local equations, the given rules, `@[egrind]` lemmas and axiom-free `@[grind]` equations.
The proof uses no axioms beyond those of the local hypotheses and given rules. -/
syntax (name := egrind) "egrind" (" [" egrindArg,* "]")? : tactic

/-- `egrind` that may reuse `@[grind]` equations depending on any axiom but
`Classical.choice`. Used by `cgrind`; prefer `cgrind`. -/
syntax (name := egrindCF) "egrind_cf" (" [" egrindArg,* "]")? : tactic

elab_rules : tactic
  | `(tactic| egrind $[[$args,*]]?) =>
    EGrind.evalEGrind (EGrind.parseArgs ((args.map (·.getElems)).getD #[])) false
  | `(tactic| egrind_cf $[[$args,*]]?) =>
    EGrind.evalEGrind (EGrind.parseArgs ((args.map (·.getElems)).getD #[])) true
