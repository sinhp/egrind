/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

/-! Mathlib's own definitions, as in the original post.
Each approach is in its own module: Lean reuses an earlier auxiliary proof
(`_proof_n`) with the same statement, so sharing a file lets axioms leak between them. -/

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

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
