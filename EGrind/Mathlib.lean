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

With the option off, `cat_disch` behaves as in Mathlib (Aesop or `grind`).

This module needs Mathlib, which the `egrind` package does not depend on, so the root
`EGrind` module does not import it. It builds in any workspace that has Mathlib, such
as `MathlibTest/`.
-/

open CategoryTheory

/-- Route Mathlib's `cat_disch` to `egrind` while `egrind.category` is on;
otherwise fall through to Mathlib's own elaborator. -/
elab_rules : tactic
  | `(tactic| cat_disch) => do
    unless egrind.category.get (← Lean.getOptions) do Lean.Elab.throwUnsupportedSyntax
    Lean.Elab.Tactic.evalTactic (← `(tactic| egrind_cat))

namespace EGrind

/-- `Functor.map_comp` read right to left. `egrind` uses rules only left to right, so
this direction is needed to fold `F.map f ≫ F.map g` back into `F.map (f ≫ g)`. -/
theorem map_comp_rev {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : F.map f ≫ F.map g = F.map (f ≫ g) :=
  (F.map_comp f g).symm

end EGrind

attribute [egrind] Category.id_comp Category.comp_id Functor.map_id Functor.map_comp
  EGrind.map_comp_rev Iso.hom_inv_id Iso.inv_hom_id
