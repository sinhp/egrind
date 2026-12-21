/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Mathlib.CategoryTheory.Functor.Category
import EGrind.Mathlib

/-! The functor category, with `cgrind`.

Equality of natural transformations is equality of their components, a function: `ext`
needs `funext`, so `Quot.sound` is unavoidable. With `egrind.funext`, `cat_disch` tries
`cgrind` (`ext`, then `egrind`) after `egrind`, and the category depends on `Quot.sound`
alone. Mathlib's `Functor.category` depends on all three axioms. -/

open CategoryTheory

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

set_option egrind.category true
set_option egrind.funext true

namespace FunctorCat

/-- The identity natural transformation; `naturality` from `egrind`. -/
def id (F : C ⥤ D) : NatTrans F F where
  app X := 𝟙 (F.obj X)

/-- Vertical composition; `naturality` from `egrind` (`naturality` and `assoc`). -/
def vcomp {F G H : C ⥤ D} (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app X := α.app X ≫ β.app X

/-- Functors `C ⥤ D`, a synonym that carries the category below. -/
def Fun (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] := C ⥤ D

/-- The functor category: data only. `id_comp`, `comp_id` and `assoc` come from
`cat_disch`, which proves them with `cgrind`. -/
instance category : Category.{max u₁ v₂} (Fun C D) where
  Hom F G := NatTrans F G
  id := id
  comp := vcomp

end FunctorCat

/-- info: 'FunctorCat.vcomp' does not depend on any axioms -/
#guard_msgs in
#print axioms FunctorCat.vcomp

/-- info: 'FunctorCat.category' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms FunctorCat.category

/-- info: 'CategoryTheory.Functor.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Functor.category
