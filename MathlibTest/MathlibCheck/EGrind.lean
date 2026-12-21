import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import EGrind

/-! Proof fields discharged by `egrind`.
Kept in its own module: Lean reuses an earlier auxiliary proof (`_proof_n`) with the
same statement, so mixing approaches in one file lets one's axioms leak into another. -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

namespace ViaEGrind

def twice (F : C ⥤ C) : C ⥤ C where
  obj X := F.obj (F.obj X)
  map f := F.map (F.map f)
  map_id X := by egrind [Functor.map_id]
  map_comp f g := by egrind [Functor.map_comp]

def isoRefl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X
  hom_inv_id := by egrind [Category.id_comp]
  inv_hom_id := by egrind [Category.id_comp]

end ViaEGrind

/-- info: 'ViaEGrind.twice' does not depend on any axioms -/
#guard_msgs in
#print axioms ViaEGrind.twice

/-- info: 'ViaEGrind.isoRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms ViaEGrind.isoRefl
