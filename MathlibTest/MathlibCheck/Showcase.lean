/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.NatIso
import EGrind.Mathlib

/-! Larger examples: each proof chains several rule instances through congruence,
and none adds axioms. -/

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {B : Type u₄} [Category.{v₄} B]

set_option egrind.category true

namespace Showcase

/-- Composite of three functors; its proof fields come from `cat_disch`, which runs
`egrind`. `map_comp` needs `F.map_comp`, then congruence under `G.map`, then
`G.map_comp`, then congruence under `H.map`, then `H.map_comp`. -/
def comp₃ (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) : C ⥤ B where
  obj X := H.obj (G.obj (F.obj X))
  map f := H.map (G.map (F.map f))


/-- A functor maps isomorphisms to isomorphisms (Mathlib's `Functor.mapIso`); its proof
fields come from `cat_disch`, which runs `egrind`. `hom_inv_id` folds `F.map i.hom ≫ F.map i.inv` into `F.map (i.hom ≫ i.inv)`, rewrites
the inside with `i.hom_inv_id`, and finishes with `F.map_id`. -/
def mapIso (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.obj X ≅ F.obj Y where
  hom := F.map i.hom
  inv := F.map i.inv

/-- Mixing a local hypothesis with rules: `hgh` rewrites deep inside three functor
applications (by congruence), then `map_comp` splits the result at the outer level. -/
theorem chain (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) :
    H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  egrind [Functor.map_comp]

/-- Mathlib's `Functor.copyObj`: conjugate `F` by isomorphisms `e X : F.obj X ≅ obj X`.
`map_comp` needs the inner `(e Y).hom ≫ (e Y).inv` to cancel, after re-associating and
`map_comp`. Mathlib's own version (proved by `grind`) depends on `Classical.choice`; here
the proof fields come from `cat_disch` running `egrind`, and it depends on no axioms. -/
def copyObj (F : C ⥤ D) (obj : C → D) (e : ∀ X, F.obj X ≅ obj X) : C ⥤ D where
  obj := obj
  map f := (e _).inv ≫ F.map f ≫ (e _).hom

end Showcase

/-- info: 'Showcase.comp₃' does not depend on any axioms -/
#guard_msgs in
#print axioms Showcase.comp₃

/-- info: 'Showcase.mapIso' does not depend on any axioms -/
#guard_msgs in
#print axioms Showcase.mapIso

/-- info: 'Showcase.copyObj' does not depend on any axioms -/
#guard_msgs in
#print axioms Showcase.copyObj

/-- info: 'CategoryTheory.Functor.copyObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Functor.copyObj

/-- info: 'Showcase.chain' does not depend on any axioms -/
#guard_msgs in
#print axioms Showcase.chain
