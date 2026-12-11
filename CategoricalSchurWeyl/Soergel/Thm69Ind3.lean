/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Ind2

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 8: the induction over `Diag`

`realizes_of_diag`: every diagram (Definition 4.1, with polynomials `Zsys` in the regions) between
words, on the objects of weight `ofComp μ` of `𝒱_{m,n}`, is realized (up to the canonical
isomorphisms `ω`) by a bimodule map `H : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` all of whose weight pieces are in
`PolyDiag`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "τ₀" => τKL k n m

/-- **Step 3 of the proof of Theorem 6.9.** -/
theorem realizes_of_diag {lam : Wt n} {W W' : Word (Fin n)} {a : WtFamily (D τ₀) lam W W'}
    (ha : Diag (D τ₀) pairing (Zsys τ₀) lam W W' a) : Realizes lam W W' a := by
  induction ha with
  | dot lam i =>
    rintro μ rfl
    exact ⟨gcell (W := .E i) (W' := .E i) (xGlobal i) μ, fun μ' => PolyDiag.dot μ μ' i,
      fun M h => (cj_x i M).trans (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | cross lam i j =>
    rintro μ rfl
    exact ⟨gcell (W := .comp (.E i) (.E j)) (W' := .comp (.E j) (.E i)) (τKL k n m i j) μ,
      fun μ' => PolyDiag.cross μ μ' i j,
      fun M h => (cj_τ i j M).trans (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | cup lam i =>
    rintro μ rfl
    exact ⟨gcell (W := .one) (W' := .comp (.F i) (.E i)) (cupGlobal i) μ,
      fun μ' => PolyDiag.cup μ μ' i,
      fun M h => (cj_η i M).trans (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | cap lam i =>
    rintro μ rfl
    exact ⟨gcell (W := .comp (.E i) (.F i)) (W' := .one) (capGlobal i) μ,
      fun μ' => PolyDiag.cap μ μ' i,
      fun M h => (cj_ε i M).trans (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | sigmaInv i j hij σ' h₁ h₂ =>
    rintro μ rfl
    obtain ⟨H, hp, hr⟩ := sigma_real i j σ' h₁ h₂
    exact ⟨H, fun μ' => PolyDiag.sigmaInv μ μ' i j hij _ (hp μ').1 (hp μ').2, hr⟩
  | rhoPosInv i c hc σ' γ hinv =>
    rintro μ rfl
    obtain ⟨Hs, Hγ, hp, hs, _⟩ := rhoPos_real i c σ' γ hinv
    exact ⟨Hs, fun μ' => PolyDiag.rhoPosInv μ μ' i c hc _ _ (hp μ'), hs⟩
  | rhoPosInvDot i c hc σ' γ hinv r =>
    rintro μ rfl
    obtain ⟨Hs, Hγ, hp, _, hγ⟩ := rhoPos_real i c σ' γ hinv
    exact ⟨Hγ r, fun μ' => PolyDiag.rhoPosInvDot μ μ' i c hc _ _ (hp μ') r, hγ r⟩
  | rhoNegInv i c hc σ' δ hinv =>
    rintro μ rfl
    obtain ⟨Hs, Hδ, hp, hs, _⟩ := rhoNeg_real i c σ' δ hinv
    exact ⟨Hs, fun μ' => PolyDiag.rhoNegInv μ μ' i c hc _ _ (hp μ'), hs⟩
  | rhoNegInvDot i c hc σ' δ hinv r =>
    rintro μ rfl
    obtain ⟨Hs, Hδ, hp, _, hδ⟩ := rhoNeg_real i c σ' δ hinv
    exact ⟨Hδ r, fun μ' => PolyDiag.rhoNegInvDot μ μ' i c hc _ _ (hp μ') r, hδ r⟩
  | central lam z hz =>
    rintro μ rfl
    obtain ⟨p, hp⟩ := hz μ rfl
    refine ⟨gcell (W := .one) (W' := .one) (polyG k m μ p) μ, fun μ' => PolyDiag.poly μ μ' p,
      fun M h => ?_⟩
    rw [hp M h]
    exact (cj_lampV p M).trans (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm
  | id lam W =>
    rintro μ rfl
    refine ⟨𝟙 _, fun μ' => ?_, fun M h => ?_⟩
    · rw [pm_id]; exact PolyDiag.id μ μ' W
    · exact (cj_id W M).trans (real_id_wt h).symm
  | comp _ _ ih₁ ih₂ =>
    rintro μ hμ
    obtain ⟨H₁, p₁, r₁⟩ := ih₁ μ hμ
    obtain ⟨H₂, p₂, r₂⟩ := ih₂ μ hμ
    refine ⟨H₁ ≫ H₂, fun μ' => ?_, fun M h => ?_⟩
    · rw [pm_comp]; exact (p₁ μ').comp (p₂ μ')
    · exact (cj_comp _ _).trans (by rw [r₁, r₂, real_comp])
  | whiskerLeft U _ ih =>
    rintro μ hμ
    obtain ⟨H, p, r⟩ := ih μ hμ
    refine ⟨_, good_whiskerLeft U H p, fun M h => ?_⟩
    exact (cj_whiskerLeft U _).trans (by rw [r M h]; exact (real_whiskerLeft _ _ _).symm)
  | @whiskerRight lam lam' W W' a U hU _ ih =>
    rintro μ rfl
    by_cases hex : ∃ ν : WeakComp n m, ofComp ν = lam'
    · obtain ⟨ν, rfl⟩ := hex
      obtain ⟨H, p, r⟩ := ih ν rfl
      refine ⟨(α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ real H (wordB k m U ≫ Pw k μ) ≫
        (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv, good_whiskerRight U H p, fun M h => ?_⟩
      refine (cj_whiskerRight U _).trans ?_
      have key : wordB k m W ◁ (ω τ₀ U M).inv ≫ real H ((U.functor (D τ₀)).obj M).obj ≫
          wordB k m W' ◁ (ω τ₀ U M).hom = real H (wordB k m U ≫ M.obj) := by
        rw [← Category.assoc, ← real_naturality, Category.assoc, ← Bicategory.whiskerLeft_comp,
          Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id]
      rw [r _ (hU M h)]
      refine Eq.trans ?_ (real_real H (wordB k m U) μ M.obj (pπ_pι_of_wt h)).symm
      rw [← key]
      simp only [Category.assoc]
      rfl
    · refine ⟨0, fun μ' => ?_, fun M h => ?_⟩
      · rw [pm_zero]; exact PolyDiag.zero _ _ _ _
      · have hz : IsZero ((U.functor (D τ₀)).obj M) :=
          D_hzero τ₀ lam' (fun ⟨ν, hν⟩ => hex ⟨ν, hν⟩) _ (hU M h)
        have : a _ (hU M h) = 0 := ((W.functor (D τ₀)).map_isZero hz).eq_of_src _ _
        exact (congrArg (cj (W := .comp W U) (W' := .comp W' U) (M := M) τ₀) this).trans
          (cj_zero.trans (real_zero _).symm)
  | assoc_hom lam A B C =>
    rintro μ rfl
    exact ⟨gcell (W := .comp (.comp A B) C) (W' := .comp A (.comp B C))
      (α_ (wordB k m A) (wordB k m B) (wordB k m C)).hom μ, fun μ' => PolyDiag.assoc_hom μ μ' A B C,
      fun M h => (cj_assoc_hom A B C M).trans
        (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | assoc_inv lam A B C =>
    rintro μ rfl
    exact ⟨gcell (W := .comp A (.comp B C)) (W' := .comp (.comp A B) C)
      (α_ (wordB k m A) (wordB k m B) (wordB k m C)).inv μ, fun μ' => PolyDiag.assoc_inv μ μ' A B C,
      fun M h => (cj_assoc_inv A B C M).trans
        (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | leftUnit_hom lam W =>
    rintro μ rfl
    exact ⟨gcell (W := .comp .one W) (W' := W) (λ_ (wordB k m W)).hom μ,
      fun μ' => PolyDiag.leftUnit_hom μ μ' W,
      fun M h => (cj_leftUnit_hom W M).trans
        (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | leftUnit_inv lam W =>
    rintro μ rfl
    exact ⟨gcell (W := W) (W' := .comp .one W) (λ_ (wordB k m W)).inv μ,
      fun μ' => PolyDiag.leftUnit_inv μ μ' W,
      fun M h => (cj_leftUnit_inv W M).trans
        (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | rightUnit_hom lam W =>
    rintro μ rfl
    exact ⟨gcell (W := .comp W .one) (W' := W) (ρ_ (wordB k m W)).hom μ,
      fun μ' => PolyDiag.rightUnit_hom μ μ' W,
      fun M h => (cj_rightUnit_hom W M).trans
        (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | rightUnit_inv lam W =>
    rintro μ rfl
    exact ⟨gcell (W := W) (W' := .comp W .one) (ρ_ (wordB k m W)).inv μ,
      fun μ' => PolyDiag.rightUnit_inv μ μ' W,
      fun M h => (cj_rightUnit_inv W M).trans
        (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm⟩
  | zero lam W W' =>
    rintro μ rfl
    refine ⟨0, fun μ' => ?_, fun M h => ?_⟩
    · rw [pm_zero]; exact PolyDiag.zero μ μ' W W'
    · exact cj_zero.trans (real_zero _).symm
  | add _ _ ih₁ ih₂ =>
    rintro μ hμ
    obtain ⟨H₁, p₁, r₁⟩ := ih₁ μ hμ
    obtain ⟨H₂, p₂, r₂⟩ := ih₂ μ hμ
    refine ⟨H₁ + H₂, fun μ' => ?_, fun M h => ?_⟩
    · rw [pm_add]; exact (p₁ μ').add (p₂ μ')
    · exact (cj_add _ _).trans (by rw [r₁, r₂, real_add])
  | smul c _ ih =>
    rintro μ hμ
    obtain ⟨H, p, r⟩ := ih μ hμ
    refine ⟨c • H, fun μ' => ?_, fun M h => ?_⟩
    · rw [pm_smul]; exact (p μ').smul c
    · exact (cj_smul _ _).trans (by rw [r, real_smul])

end Vmn

end CatSW
