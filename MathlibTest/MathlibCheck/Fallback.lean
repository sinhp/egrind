/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Iso
import EGrind.Mathlib

/-! The fallback chain: when `egrind` cannot prove a proof field, `cat_disch` falls back to
Mathlib's discharger, and `egrind.category.logFallback` reports the goal. -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

set_option egrind.category true
set_option egrind.category.logFallback true
set_option mathlib.tactic.category.grind true

namespace Fallback

#guard_msgs in
/-- `inv f` is chosen with `Classical.choose`, so `Classical.choice` is unavoidable here. Still,
`egrind` proves both fields, reusing Mathlib's `@[grind]` lemma `IsIso.hom_inv_id`: its only
axiom, `Classical.choice`, is one the goal already depends on through `inv`. Nothing else is
added (`grind` would add `propext` and `Quot.sound`), and nothing falls back. -/
noncomputable def ofIsIso {X Y : C} (f : X ⟶ Y) [IsIso f] : X ≅ Y where
  hom := f
  inv := inv f

#guard_msgs in
/-- Composing isomorphisms needs associativity, an `@[egrind]` rule: nothing is logged. -/
def trans {X Y Z : C} (i : X ≅ Y) (j : Y ≅ Z) : X ≅ Z where
  hom := i.hom ≫ j.hom
  inv := j.inv ≫ i.inv

/--
info: egrind could not prove this goal; cat_disch falls back to grind:
  f ≫ inv f = 𝟙 X ∧ inv f ≫ f = 𝟙 Y
-/
#guard_msgs in
/-- `egrind` proves only equations, so a conjunction falls back to `grind` and is logged. -/
theorem both {X Y : C} (f : X ⟶ Y) [IsIso f] : f ≫ inv f = 𝟙 X ∧ inv f ≫ f = 𝟙 Y := by
  cat_disch

end Fallback

/-- info: 'Fallback.ofIsIso' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Fallback.ofIsIso

/-- info: 'Fallback.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Fallback.trans

/-- info: 'Fallback.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fallback.both
