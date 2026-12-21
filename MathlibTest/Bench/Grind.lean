import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import EGrind.Mathlib

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {B : Type u₄} [Category.{v₄} B]

theorem map_id2_0 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_0 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_0 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_0 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_1 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_1 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_1 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_1 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_2 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_2 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_2 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_2 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_3 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_3 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_3 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_3 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_4 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_4 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_4 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_4 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_5 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_5 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_5 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_5 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_6 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_6 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_6 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_6 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_7 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_7 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_7 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_7 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_8 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_8 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_8 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_8 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_9 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_9 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_9 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_9 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_10 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_10 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_10 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_10 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_11 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_11 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_11 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_11 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_12 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_12 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_12 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_12 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_13 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_13 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_13 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_13 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_14 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_14 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_14 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_14 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_15 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_15 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_15 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_15 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_16 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_16 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_16 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_16 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_17 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_17 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_17 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_17 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_18 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_18 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_18 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_18 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_19 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_19 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_19 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_19 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_20 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_20 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_20 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_20 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_21 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_21 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_21 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_21 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_22 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_22 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_22 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_22 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_23 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_23 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_23 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_23 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

theorem map_id2_24 (F : C ⥤ D) (G : D ⥤ E) (X : C) : G.map (F.map (𝟙 X)) = 𝟙 (G.obj (F.obj X)) := by
  grind [Functor.map_id]

theorem map_comp3_24 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : H.map (G.map (F.map (f ≫ g))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map g)) := by
  grind [Functor.map_comp]

theorem mapIso_24 (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  grind [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

theorem chain_24 (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B) {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hgh : g ≫ h = k) : H.map (G.map (F.map (f ≫ g ≫ h))) = H.map (G.map (F.map f)) ≫ H.map (G.map (F.map k)) := by
  grind [Functor.map_comp]

