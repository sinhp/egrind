import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

/-! Mathlib's own `F ⋙ F` and `Iso.refl` (as in the original post).
Kept in its own module: Lean reuses an earlier auxiliary proof (`_proof_n`) with the
same statement, so mixing approaches in one file lets one's axioms leak into another. -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

namespace ViaMathlib

def twice (F : C ⥤ C) : C ⥤ C := F ⋙ F

def isoRefl (X : C) : X ≅ X := Iso.refl X

end ViaMathlib

/-- info: 'ViaMathlib.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ViaMathlib.twice

/-- info: 'ViaMathlib.isoRefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ViaMathlib.isoRefl
