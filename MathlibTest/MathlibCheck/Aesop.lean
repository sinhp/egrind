/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

/-! Proof fields from `cat_disch` with the Aesop backend.
Each approach is in its own module: Lean reuses an earlier auxiliary proof
(`_proof_n`) with the same statement, so sharing a file lets axioms leak between them. -/

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

set_option mathlib.tactic.category.grind false

namespace ViaAesop

/-- Functor composition; its proof fields come from `cat_disch`. -/
def comp (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)

/-- The identity isomorphism; its proof fields come from `cat_disch`. -/
def refl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X

def twice (F : C ⥤ C) : C ⥤ C := comp F F

def isoRefl (X : C) : X ≅ X := refl X

end ViaAesop

/-- info: 'ViaAesop.twice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ViaAesop.twice

/-- info: 'ViaAesop.isoRefl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ViaAesop.isoRefl
