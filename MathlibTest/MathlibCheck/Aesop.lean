import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

/-! Proof fields left to `cat_disch` with the Aesop backend.
Kept in its own module: Lean reuses an earlier auxiliary proof (`_proof_n`) with the
same statement, so mixing approaches in one file lets one's axioms leak into another. -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

namespace ViaAesop

set_option mathlib.tactic.category.grind false

def twice (F : C ⥤ C) : C ⥤ C where
  obj X := F.obj (F.obj X)
  map f := F.map (F.map f)

def isoRefl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X

end ViaAesop

/-- info: 'ViaAesop.twice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ViaAesop.twice

/-- info: 'ViaAesop.isoRefl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ViaAesop.isoRefl
