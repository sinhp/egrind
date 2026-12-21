/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import EGrind.Mathlib
import MathlibCheck.VsGrind.Timed

/-! # `F ⋙ F` and `Iso.refl X` with `cgrind`

Mathlib's two most basic constructions, with every proof field proved by `cgrind`.
Compare with [`Grind.lean`](Grind.lean): same definitions, same goals.
(Separate files, because Lean reuses an earlier proof of the same statement in a file.) -/

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

namespace WithCGrind

/-- `F ⋙ F`. -/
def twice (F : C ⥤ C) : C ⥤ C where
  obj X := F.obj (F.obj X)
  map f := F.map (F.map f)
  map_id := by timed cgrind
  map_comp := by timed cgrind

/-- `Iso.refl X`. -/
def isoRefl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X
  hom_inv_id := by timed cgrind
  inv_hom_id := by timed cgrind

end WithCGrind

/-- info: 'WithCGrind.twice' does not depend on any axioms -/
#guard_msgs in
#print axioms WithCGrind.twice

/-- info: 'WithCGrind.isoRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms WithCGrind.isoRefl
