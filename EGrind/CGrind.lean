/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import EGrind.Basic

/-!
# `cgrind`: choice-free `grind`

`cgrind` is `egrind` plus extensionality. It runs

```lean
intros; (try dsimp only) <;> ((try ext) <;> egrind)
```

the same pipeline Mathlib's category-theory discharger uses in front of `grind`, but with
`egrind` as the solver. `dsimp only` and `intros` change the goal only up to definitional
equality, and `ext` applies `@[ext]` lemmas and `funext`. The solver `egrind_cf` is `egrind`
that may also reuse `@[grind]` equations whose proofs avoid `Classical.choice`. So `cgrind`
may add `Quot.sound` (through `funext`) and the axioms of such lemmas, but never
`Classical.choice`: unlike `grind`, it never argues by contradiction or splits cases.
-/

/-- `cgrind [r₁, ← r₂, …]`: choice-free `grind`. Runs
`intros; (try dsimp only) <;> ((try ext) <;> egrind_cf [..])`. May add `Quot.sound` (through
`funext`) and the axioms of reused `@[grind]` lemmas, but never `Classical.choice`. -/
syntax (name := cgrind) "cgrind" (" [" egrindArg,* "]")? : tactic

macro_rules
  | `(tactic| cgrind) => `(tactic| (intros; (try dsimp only) <;> ((try ext) <;> egrind_cf)))
  | `(tactic| cgrind [$args,*]) =>
    `(tactic| (intros; (try dsimp only) <;> ((try ext) <;> egrind_cf [$args,*])))
