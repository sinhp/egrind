import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

/-! Proof fields left to `cat_disch` with the `grind` backend.
Kept in its own module: Lean reuses an earlier auxiliary proof (`_proof_n`) with the
same statement, so mixing approaches in one file lets one's axioms leak into another. -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

namespace ViaGrind

set_option mathlib.tactic.category.grind true

def twice (F : C ⥤ C) : C ⥤ C where
  obj X := F.obj (F.obj X)
  map f := F.map (F.map f)

def isoRefl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X

end ViaGrind

/-- info: 'ViaGrind.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ViaGrind.twice

/-- info: 'ViaGrind.isoRefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ViaGrind.isoRefl
