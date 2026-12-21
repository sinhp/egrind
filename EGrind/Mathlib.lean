/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import EGrind

/-!
# `egrind` as Mathlib's category-theory discharger

Importing this module makes Mathlib's `cat_disch`, the default tactic for proof fields
such as `map_id`, `map_comp` and `hom_inv_id`, run `egrind` while the option
`egrind.category` is on:

```lean
import EGrind.Mathlib

set_option egrind.category true
```

With the option on, `cat_disch` first tries `egrind`, which adds no axioms. If `egrind`
cannot prove the goal, it falls back to Mathlib's own discharger (`grind` or Aesop, as
chosen by `mathlib.tactic.category.grind`), so every goal Mathlib proves is still proved.
With the option off, `cat_disch` behaves exactly as in Mathlib.

To see which goals fall back, and so still need classical reasoning, also set

```lean
set_option egrind.category.logFallback true
```

Each fallback is then reported as an info message showing the goal.

This module needs Mathlib, which the `egrind` package does not depend on, so the root
`EGrind` module does not import it. It builds in any workspace that has Mathlib, such
as `MathlibTest/`.
-/

open CategoryTheory Lean Elab Tactic

register_option egrind.category.logFallback : Bool := {
  defValue := false
  descr := "log each goal for which `cat_disch` falls back from `egrind` to Mathlib's discharger"
}

/-- While `egrind.category` is on, Mathlib's `cat_disch` tries `egrind` first and falls back
to Mathlib's own discharger (`grind` or Aesop) if `egrind` fails. While it is off, this
elaborator steps aside and Mathlib's runs unchanged. -/
elab_rules : tactic
  | `(tactic| cat_disch) => do
    unless egrind.category.get (← getOptions) do throwUnsupportedSyntax
    let goal ← getMainGoal
    let saved ← saveState
    try
      evalTactic (← `(tactic| egrind_cat))
    catch _ =>
      saved.restore
      if egrind.category.logFallback.get (← getOptions) then
        let backend := if ← getBoolOption `mathlib.tactic.category.grind then "grind" else "Aesop"
        logInfo m!"egrind could not prove this goal; cat_disch falls back to {backend}:\
          {indentExpr (← instantiateMVars (← goal.getType))}"
      categoryTheoryDischarger

namespace EGrind

/-- `Functor.map_comp` read right to left. `egrind` uses rules only left to right, so
this direction is needed to fold `F.map f ≫ F.map g` back into `F.map (f ≫ g)`. -/
theorem map_comp_rev {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : F.map f ≫ F.map g = F.map (f ≫ g) :=
  (F.map_comp f g).symm

end EGrind

attribute [egrind] Category.id_comp Category.comp_id Functor.map_id Functor.map_comp
  EGrind.map_comp_rev Iso.hom_inv_id Iso.inv_hom_id
