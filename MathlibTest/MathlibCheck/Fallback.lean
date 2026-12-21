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

/--
info: egrind could not prove this goal; cat_disch falls back to grind:
  (i.hom ≫ j.hom) ≫ j.inv ≫ i.inv = 𝟙 X
---
info: egrind could not prove this goal; cat_disch falls back to grind:
  (j.inv ≫ i.inv) ≫ i.hom ≫ j.hom = 𝟙 Z
-/
#guard_msgs in
/-- Composing isomorphisms needs associativity, which is not an `@[egrind]` rule here, so
both proof fields fall back to `grind`. -/
def trans {X Y Z : C} (i : X ≅ Y) (j : Y ≅ Z) : X ≅ Z where
  hom := i.hom ≫ j.hom
  inv := j.inv ≫ i.inv

#guard_msgs in
/-- `egrind` proves these fields, so nothing is logged. -/
def refl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X

end Fallback

/-- info: 'Fallback.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fallback.trans

/-- info: 'Fallback.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Fallback.refl
