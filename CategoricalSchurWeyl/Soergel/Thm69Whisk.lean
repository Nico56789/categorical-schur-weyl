/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Ind2
public import CategoricalSchurWeyl.Soergel.Thm69Bim

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 10: the closure operations of `PolyDiag` are the paper's

`whL_eq`: under the compositor `VW_comp_iso` (`𝕍(U W)1_μ ≅ 𝕍(U)1_ν ⊗ 𝕍(W)1_μ`), the operation
`whL U h` (constructor `PolyDiag.whiskerLeft`) is the horizontal composition `1_{𝕍(U)1_ν} ⊗ h`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

lemma coh_whL {𝔅 : Type*} [Bicategory 𝔅] {a b c : 𝔅} {U W W' : a ⟶ a} {Pμ : a ⟶ c}
    {Pν : a ⟶ b} {Q Q' : b ⟶ c} (π : W ≫ Pμ ⟶ Pν ≫ Q) (h : Q ⟶ Q') (ι : Pν ≫ Q' ⟶ W' ≫ Pμ) :
    (α_ U W Pμ).hom ≫ U ◁ (π ≫ Pν ◁ h ≫ ι) ≫ (α_ U W' Pμ).inv =
      ((α_ U W Pμ).hom ≫ U ◁ π ≫ (α_ U Pν Q).inv) ≫ (U ≫ Pν) ◁ h ≫
        ((α_ U Pν Q').hom ≫ U ◁ ι ≫ (α_ U W' Pμ).inv) := by
  bicategory

omit [IsDomain k] in
/-- **`PolyDiag.whiskerLeft` is horizontal composition**: for `W, W'` with target `ν` from `μ`,
`whL U h = 1_{𝕍(U)1_ν} ⊗ h` through the compositors. -/
lemma whL_eq (U : Word (Fin n)) {W W' : Word (Fin n)} {μ ν : WeakComp n m} (μ' : WeakComp n m)
    (hW : ∀ ρ, ρ ≠ ν → IsZero (VW k m μ ρ W)) (hW' : ∀ ρ, ρ ≠ ν → IsZero (VW k m μ ρ W'))
    (h : VW k m μ ν W ⟶ VW k m μ ν W') :
    whL U h μ' = (VW_comp_iso U W μ' hW).hom ≫ GrBimod.whiskerLeft (VW k m ν μ' U) h ≫
      (VW_comp_iso U W' μ' hW').inv := by
  have nat := pieceTensorIso_naturality (𝟙 (wordB k m U ≫ Pw k ν)) h μ'
  rw [pieceMap_id] at nat
  have nat₁ : (pieceTensorIso (wordB k m U ≫ Pw k ν) (VW k m μ ν W) μ').hom ≫
      GrBimod.whiskerLeft (VW k m ν μ' U) h = pieceMap ((wordB k m U ≫ Pw k ν) ◁ h) μ' ≫
        (pieceTensorIso (wordB k m U ≫ Pw k ν) (VW k m μ ν W') μ').hom := nat.symm
  have nat' : (pieceTensorIso (wordB k m U ≫ Pw k ν) (VW k m μ ν W) μ').hom ≫
      GrBimod.whiskerLeft (VW k m ν μ' U) h ≫
        (pieceTensorIso (wordB k m U ≫ Pw k ν) (VW k m μ ν W') μ').inv =
      pieceMap ((wordB k m U ≫ Pw k ν) ◁ h) μ' := by
    rw [← Category.assoc, nat₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold VW_comp_iso
  erw [Iso.trans_hom, Iso.trans_inv, Category.assoc, reassoc_of% nat']
  unfold pieceIsoOf whL liftP
  dsimp only
  rw [coh_whL (U := wordB k m U) (pπ _ ν) h (pι _ ν)]
  exact (pm_comp μ' _ _).trans (congrArg _ (pm_comp μ' _ _))

omit [IsDomain k] in
/-- **`PolyDiag.whiskerRight` is horizontal composition**: for `U` with target `ν` from `μ` and
`h : 𝕍(W)1_ν ⟶ 𝕍(W')1_ν` (target `μ'`), `whR U h = h ⊗ 1_{𝕍(U)1_μ}` through the compositors. -/
lemma whR_eq (U : Word (Fin n)) {W W' : Word (Fin n)} {μ ν μ' : WeakComp n m}
    (hU : ∀ ρ, ρ ≠ ν → IsZero (VW k m μ ρ U)) (h : VW k m ν μ' W ⟶ VW k m ν μ' W') :
    whR (μ := μ) U h μ' = (VW_comp_iso W U μ' hU).hom ≫ GrBimod.whiskerRight (VW k m μ ν U) h ≫
      (VW_comp_iso W' U μ' hU).inv := by
  have nat := pieceTensorIso_naturality (liftP μ' h) (𝟙 (VW k m μ ν U)) μ'
  rw [pieceMap_liftP] at nat
  have nat₁ : (pieceTensorIso (wordB k m W ≫ Pw k ν) (VW k m μ ν U) μ').hom ≫
      GrBimod.whiskerRight (VW k m μ ν U) h = pieceMap (liftP μ' h ▷ VW k m μ ν U) μ' ≫
        (pieceTensorIso (wordB k m W' ≫ Pw k ν) (VW k m μ ν U) μ').hom := nat.symm
  have nat' : (pieceTensorIso (wordB k m W ≫ Pw k ν) (VW k m μ ν U) μ').hom ≫
      GrBimod.whiskerRight (VW k m μ ν U) h ≫
        (pieceTensorIso (wordB k m W' ≫ Pw k ν) (VW k m μ ν U) μ').inv =
      pieceMap (liftP μ' h ▷ VW k m μ ν U) μ' := by
    rw [← Category.assoc, nat₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold VW_comp_iso
  erw [Iso.trans_hom, Iso.trans_inv, Category.assoc, reassoc_of% nat']
  unfold pieceIsoOf whR
  dsimp only
  have key : (α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫
      real (liftP μ' h) (wordB k m U ≫ Pw k μ) ≫ (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv =
      ((α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ wordB k m W ◁ pπ (wordB k m U ≫ Pw k μ) ν ≫
        (α_ (wordB k m W) (Pw k ν) (VW k m μ ν U)).inv) ≫ liftP μ' h ▷ VW k m μ ν U ≫
        ((α_ (wordB k m W') (Pw k ν) (VW k m μ ν U)).hom ≫
          wordB k m W' ◁ pι (wordB k m U ≫ Pw k μ) ν ≫
            (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv) := by
    simp only [real, Category.assoc]
  rw [key]
  exact (pm_comp μ' _ _).trans (congrArg _ (pm_comp μ' _ _))

end Vmn

end CatSW
