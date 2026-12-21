/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import EGrind

/-!
A self-contained, Mathlib-style slice of category theory (`Quiver`, `CategoryStruct`,
`Category`, `Functor`, `Iso`, with the usual `⟶`, `𝟙`, `≫`, `⥤`, `⋙`, `≅` notation),
used to check that `egrind`-discharged proof fields add no axioms.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

set_option egrind.category true

/-- Local stand-in for Mathlib's `cat_disch`, backed by `egrind`. -/
macro "cat_disch" : tactic => `(tactic| egrind_cat)

namespace CategoryTheory

class Quiver (V : Type u) where
  Hom : V → V → Type v

infixr:10 " ⟶ " => Quiver.Hom

class CategoryStruct (obj : Type u) extends Quiver.{v} obj where
  id : ∀ X : obj, X ⟶ X
  comp : ∀ {X Y Z : obj}, (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)

scoped notation "𝟙" => CategoryStruct.id
scoped infixr:80 " ≫ " => CategoryStruct.comp

class Category (obj : Type u) extends CategoryStruct.{v} obj where
  id_comp : ∀ {X Y : obj} (f : X ⟶ Y), 𝟙 X ≫ f = f := by cat_disch
  comp_id : ∀ {X Y : obj} (f : X ⟶ Y), f ≫ 𝟙 Y = f := by cat_disch
  assoc : ∀ {W X Y Z : obj} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
    (f ≫ g) ≫ h = f ≫ g ≫ h := by cat_disch

attribute [egrind] Category.id_comp Category.comp_id

structure Functor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] where
  obj : C → D
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)
  map_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X) := by cat_disch
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map f ≫ map g := by
    cat_disch

attribute [egrind] Functor.map_id Functor.map_comp

scoped infixr:26 " ⥤ " => Functor

structure Iso {C : Type u} [Category.{v} C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv_id : hom ≫ inv = 𝟙 X := by cat_disch
  inv_hom_id : inv ≫ hom = 𝟙 Y := by cat_disch

scoped infixr:10 " ≅ " => Iso

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Functor composition; its proof fields come from `cat_disch`. -/
def Functor.comp (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)

scoped infixr:80 " ⋙ " => Functor.comp

/-- The identity isomorphism; its proof fields come from `cat_disch`. -/
def Iso.refl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X

/-- The category of types; its law fields come from `cat_disch` (here by `rfl`). -/
instance types : Category.{u} (Type u) where
  Hom X Y := X → Y
  id _ := fun x => x
  comp f g := fun x => g (f x)

def twice (F : C ⥤ C) : C ⥤ C := F ⋙ F

def isoRefl (X : C) : X ≅ X := Iso.refl X

end CategoryTheory

/-- info: 'CategoryTheory.twice' does not depend on any axioms -/
#guard_msgs in
#print axioms CategoryTheory.twice

/-- info: 'CategoryTheory.isoRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms CategoryTheory.isoRefl

/-- info: 'CategoryTheory.types' does not depend on any axioms -/
#guard_msgs in
#print axioms CategoryTheory.types
