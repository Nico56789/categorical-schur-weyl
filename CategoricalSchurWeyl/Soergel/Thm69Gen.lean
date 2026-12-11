/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Omega

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 5: conjugates of the structural maps and of the (R4) maps

`cj` (Thm69Omega.lean) of the re-bracketings and unit maps of words, of `σ_ij`, of
`ε_i (x_i F_i)^r` and of `(F_i x_i)^r η_i`, for the Khovanov–Lauda datum `DKL`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

section Coh

variable {𝔅 : Type*} [Bicategory 𝔅]

lemma coh_assoc_word {a b : 𝔅} {A B C : a ⟶ a} {M P X Y : a ⟶ b}
    (oA : P ≅ A ≫ X) (oB : X ≅ B ≫ Y) (oC : Y ≅ C ≫ M) :
    (oA ≪≫ whiskerLeftIso A oB ≪≫ (α_ A B Y).symm ≪≫ whiskerLeftIso (A ≫ B) oC ≪≫
      (α_ (A ≫ B) C M).symm).inv ≫ 𝟙 P ≫
    (oA ≪≫ whiskerLeftIso A (oB ≪≫ whiskerLeftIso B oC ≪≫ (α_ B C M).symm) ≪≫
      (α_ A (B ≫ C) M).symm).hom = (α_ A B C).hom ▷ M := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv,
    Iso.symm_hom, Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_comp]
  rw [← Bicategory.whiskerLeft_comp_assoc A oB.inv oB.hom, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp, ← associator_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp]
  bicategory

lemma coh_assoc_word' {a b : 𝔅} {A B C : a ⟶ a} {M P X Y : a ⟶ b}
    (oA : P ≅ A ≫ X) (oB : X ≅ B ≫ Y) (oC : Y ≅ C ≫ M) :
    (oA ≪≫ whiskerLeftIso A (oB ≪≫ whiskerLeftIso B oC ≪≫ (α_ B C M).symm) ≪≫
      (α_ A (B ≫ C) M).symm).inv ≫ 𝟙 P ≫
    (oA ≪≫ whiskerLeftIso A oB ≪≫ (α_ A B Y).symm ≪≫ whiskerLeftIso (A ≫ B) oC ≪≫
      (α_ (A ≫ B) C M).symm).hom = (α_ A B C).inv ▷ M := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv,
    Iso.symm_hom, Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_comp]
  rw [← Bicategory.whiskerLeft_comp_assoc A oB.inv oB.hom, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp, associator_inv_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp]
  bicategory

lemma coh_leftUnit_word {a b : 𝔅} {W : a ⟶ a} {M P : a ⟶ b} (oW : P ≅ W ≫ M) :
    ((λ_ P).symm ≪≫ whiskerLeftIso (𝟙 a) oW ≪≫ (α_ (𝟙 a) W M).symm).inv ≫ 𝟙 P ≫ oW.hom =
      (λ_ W).hom ▷ M := by
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc, Category.id_comp,
    leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  bicategory

lemma coh_leftUnit_word' {a b : 𝔅} {W : a ⟶ a} {M P : a ⟶ b} (oW : P ≅ W ≫ M) :
    oW.inv ≫ 𝟙 P ≫ ((λ_ P).symm ≪≫ whiskerLeftIso (𝟙 a) oW ≪≫ (α_ (𝟙 a) W M).symm).hom =
      (λ_ W).inv ▷ M := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.id_comp]
  rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  bicategory

lemma coh_rightUnit_word {a b : 𝔅} {W : a ⟶ a} {M P : a ⟶ b} (oW : P ≅ W ≫ M) :
    (oW ≪≫ whiskerLeftIso W (λ_ M).symm ≪≫ (α_ W (𝟙 a) M).symm).inv ≫ 𝟙 P ≫ oW.hom =
      (ρ_ W).hom ▷ M := by
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]
  bicategory

lemma coh_rightUnit_word' {a b : 𝔅} {W : a ⟶ a} {M P : a ⟶ b} (oW : P ≅ W ≫ M) :
    oW.inv ≫ 𝟙 P ≫ (oW ≪≫ whiskerLeftIso W (λ_ M).symm ≪≫ (α_ W (𝟙 a) M).symm).hom =
      (ρ_ W).inv ▷ M := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.id_comp,
    Iso.inv_hom_id_assoc]
  bicategory

end Coh

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable {τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i}

lemma cj_assoc_hom (A B C : Word (Fin n)) (M : Vcat k n m) :
    cj (W := .comp (.comp A B) C) (W' := .comp A (.comp B C)) τ (𝟙 _ : _ ⟶ (Word.functor (D τ)
      (.comp A (.comp B C))).obj M) = (α_ (wordB k m A) (wordB k m B) (wordB k m C)).hom ▷ M.obj := by
  unfold cj
  rw [ω_comp, ω_comp, ω_comp, ω_comp]
  exact coh_assoc_word (ω τ A ((Word.functor (D τ) (.comp B C)).obj M))
    (ω τ B ((Word.functor (D τ) C).obj M)) (ω τ C M)

lemma cj_assoc_inv (A B C : Word (Fin n)) (M : Vcat k n m) :
    cj (W := .comp A (.comp B C)) (W' := .comp (.comp A B) C) τ (𝟙 _ : _ ⟶ (Word.functor (D τ)
      (.comp (.comp A B) C)).obj M) = (α_ (wordB k m A) (wordB k m B) (wordB k m C)).inv ▷ M.obj := by
  unfold cj
  rw [ω_comp, ω_comp, ω_comp, ω_comp]
  exact coh_assoc_word' (ω τ A ((Word.functor (D τ) (.comp B C)).obj M))
    (ω τ B ((Word.functor (D τ) C).obj M)) (ω τ C M)

lemma cj_leftUnit_hom (W : Word (Fin n)) (M : Vcat k n m) :
    cj (W := .comp .one W) (W' := W) τ (𝟙 _ : _ ⟶ (Word.functor (D τ) W).obj M) =
      (λ_ (wordB k m W)).hom ▷ M.obj := by
  unfold cj
  rw [ω_comp, ω_one]
  exact coh_leftUnit_word (ω τ W M)

lemma cj_leftUnit_inv (W : Word (Fin n)) (M : Vcat k n m) :
    cj (W := W) (W' := .comp .one W) τ (𝟙 _ : _ ⟶ (Word.functor (D τ) (.comp .one W)).obj M) =
      (λ_ (wordB k m W)).inv ▷ M.obj := by
  unfold cj
  rw [ω_comp, ω_one]
  exact coh_leftUnit_word' (ω τ W M)

lemma cj_rightUnit_hom (W : Word (Fin n)) (M : Vcat k n m) :
    cj (W := .comp W .one) (W' := W) τ (𝟙 _ : _ ⟶ (Word.functor (D τ) W).obj M) =
      (ρ_ (wordB k m W)).hom ▷ M.obj := by
  unfold cj
  rw [ω_comp, ω_one]
  exact coh_rightUnit_word (ω τ W M)

lemma cj_rightUnit_inv (W : Word (Fin n)) (M : Vcat k n m) :
    cj (W := W) (W' := .comp W .one) τ (𝟙 _ : _ ⟶ (Word.functor (D τ) (.comp W .one)).obj M) =
      (ρ_ (wordB k m W)).inv ▷ M.obj := by
  unfold cj
  rw [ω_comp, ω_one]
  exact coh_rightUnit_word' (ω τ W M)

section KL

lemma cj_σ (i j : Fin n) (M : Vcat k n m) :
    cj (W := .comp (.E j) (.F i)) (W' := .comp (.F i) (.E j)) (τKL k n m)
      (((D (τKL k n m)).σ i j).app M) = sigmaB k n m i j ▷ M.obj := by
  simp [cj, ω_comp, ω_E, ω_F, KMData.σ, sigmaB]
  bicategory

lemma cj_capDots (i : Fin n) (r : ℕ) (M : Vcat k n m) :
    cj (W := .comp (.E i) (.F i)) (W' := .one) (τKL k n m)
      (((D (τKL k n m)).capDots i r).app M) = capDotsB k m i r ▷ M.obj := by
  induction r with
  | zero => exact cj_ε i M
  | succ r ih =>
    have e : ((D (τKL k n m)).capDots i (r + 1)).app M =
        ((D (τKL k n m)).x i).app (((D (τKL k n m)).F i).obj M) ≫
          ((D (τKL k n m)).capDots i r).app M := rfl
    rw [e]
    refine (cj_comp (W := .comp (.E i) (.F i)) (W' := .comp (.E i) (.F i)) (W'' := .one) (M := M)
      (((D (τKL k n m)).x i).app (((D (τKL k n m)).F i).obj M))
      (((D (τKL k n m)).capDots i r).app M)).trans ?_
    rw [ih, capDotsB, comp_whiskerRight]
    congr 1
    simp [cj, ω_comp, ω_E, ω_F]

lemma cj_cupDots (i : Fin n) (r : ℕ) (M : Vcat k n m) :
    cj (W := .one) (W' := .comp (.F i) (.E i)) (τKL k n m)
      (((D (τKL k n m)).cupDots i r).app M) = cupDotsB k m i r ▷ M.obj := by
  induction r with
  | zero => exact cj_η i M
  | succ r ih =>
    have e : ((D (τKL k n m)).cupDots i (r + 1)).app M =
        ((D (τKL k n m)).cupDots i r).app M ≫
          ((D (τKL k n m)).F i).map (((D (τKL k n m)).x i).app M) := rfl
    rw [e]
    refine (cj_comp (W := .one) (W' := .comp (.F i) (.E i)) (W'' := .comp (.F i) (.E i)) (M := M)
      (((D (τKL k n m)).cupDots i r).app M)
      (((D (τKL k n m)).F i).map (((D (τKL k n m)).x i).app M))).trans ?_
    rw [ih, cupDotsB, comp_whiskerRight]
    congr 1
    simp [cj, ω_comp, ω_E, ω_F]

end KL

end Vmn

end CatSW
