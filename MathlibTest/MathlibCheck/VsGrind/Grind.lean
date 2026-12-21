/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import EGrind.Mathlib
import MathlibCheck.VsGrind.Timed

/-! # `F ⋙ F` and `Iso.refl X` with `grind`

Mathlib's two most basic constructions, with every proof field proved by `grind`.
Compare with [`CGrind.lean`](CGrind.lean): same definitions, same goals.
(Separate files, because Lean reuses an earlier proof of the same statement in a file.) -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

namespace WithGrind

/-- `F ⋙ F`. -/
def twice (F : C ⥤ C) : C ⥤ C where
  obj X := F.obj (F.obj X)
  map f := F.map (F.map f)
  map_id := by timed grind
  map_comp := by timed grind

/-- `Iso.refl X`. -/
def isoRefl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X
  hom_inv_id := by timed grind
  inv_hom_id := by timed grind

end WithGrind

/-- info: 'WithGrind.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WithGrind.twice

/-- info: 'WithGrind.isoRefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WithGrind.isoRefl
