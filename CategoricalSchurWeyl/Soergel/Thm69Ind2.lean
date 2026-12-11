/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Ind

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 7: the inverses of `ρ_{i,λ}`
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "τ₀" => τKL k n m

variable {μ : WeakComp n m}

section PM

variable {B : GrAlg k} {X Y Z : AA k n m ⟶ B} (ν : WeakComp n m)

omit [IsDomain k]

/-! `pieceMap` lemmas for 2-morphisms of the bicategory `GrAlg k` (the category structure on
`X ⟶ Y` is the one of the bicategory). -/

lemma pm_comp (f : X ⟶ Y) (g : Y ⟶ Z) : pieceMap (f ≫ g) ν = pieceMap f ν ≫ pieceMap g ν :=
  pieceMap_comp f g
lemma pm_id : pieceMap (𝟙 X) ν = 𝟙 _ := pieceMap_id
lemma pm_add (f g : X ⟶ Y) : pieceMap (f + g) ν = pieceMap f ν + pieceMap g ν := pieceMap_add f g
lemma pm_zero : pieceMap (0 : X ⟶ Y) ν = 0 := pieceMap_zero
lemma pm_smul (c : k) (f : X ⟶ Y) : pieceMap (c • f) ν = c • pieceMap f ν := pieceMap_smul c f
lemma pm_sum {ι : Type*} (t : Finset ι) (f : ι → (X ⟶ Y)) :
    pieceMap (∑ j ∈ t, f j) ν = ∑ j ∈ t, pieceMap (f j) ν := pieceMap_sum t f ν
lemma pm_ite (p : Prop) [Decidable p] (f g : X ⟶ Y) :
    pieceMap (if p then f else g) ν = if p then pieceMap f ν else pieceMap g ν := by
  split_ifs <;> rfl

end PM

set_option maxHeartbeats 1600000 in
lemma rhoPos_real (i : Fin n) (c : ℕ)
    (σ' : WtFamily (D τ₀) (ofComp μ) (.comp (.F i) (.E i)) (.comp (.E i) (.F i)))
    (γ : Fin c → WtFamily (D τ₀) (ofComp μ) .one (.comp (.E i) (.F i)))
    (hinv : ∀ M h, (D τ₀).IsRhoPosInverseAt i c M (σ' M h) (fun r => γ r M h)) :
    ∃ (Hs : wordB k m (.comp (.F i) (.E i)) ≫ Pw k μ ⟶ wordB k m (.comp (.E i) (.F i)) ≫ Pw k μ)
      (Hγ : Fin c → (wordB k m .one ≫ Pw k μ ⟶ wordB k m (.comp (.E i) (.F i)) ≫ Pw k μ)),
      (∀ μ', IsRhoPosInvV μ μ' i c (pieceMap Hs μ') (fun r => pieceMap (Hγ r) μ')) ∧
      (∀ M h, cj τ₀ (σ' M h) = real Hs M.obj) ∧ ∀ r M h, cj τ₀ (γ r M h) = real (Hγ r) M.obj := by
  obtain ⟨Hs, Hγ, ⟨G1, G2, G3, G4, G5⟩, h1, h2⟩ :=
    rhoPos_real_gen (W0 := .one) (W1 := .comp (.E i) (.F i)) (W2 := .comp (.F i) (.E i))
      (fun M _ => ((D τ₀).σ i i).app M) (fun r M _ => ((D τ₀).capDots i r).app M)
      (gcell (W := .comp (.E i) (.F i)) (W' := .comp (.F i) (.E i)) (sigmaB k n m i i) μ)
      (fun r => gcell (W := .comp (.E i) (.F i)) (W' := .one) (capDotsB k m i r) μ)
      (fun M h => by rw [cj_σ]; exact (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm)
      (fun r M h => by
        rw [cj_capDots]; exact (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm)
      σ' γ (fun M h => (hinv M h).1) (fun M h => (hinv M h).2.1) (fun r M h => (hinv M h).2.2.1 r)
      (fun r M h => (hinv M h).2.2.2.1 r) (fun r r' M h => (hinv M h).2.2.2.2 r r')
  refine ⟨Hs, Hγ, fun μ' => ⟨?_, ?_, fun r => ?_, fun r => ?_, fun r r' => ?_⟩, h1, h2⟩
  · have := congrArg (fun x => pieceMap x μ') G1
    rw [pm_add, pm_comp, pm_sum, pm_id, Finset.sum_congr rfl (fun r _ => pm_comp μ' _ _)] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') G2
    rw [pm_comp, pm_id] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') (G3 r)
    rw [pm_comp, pm_zero] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') (G4 r)
    rw [pm_comp, pm_zero] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') (G5 r r')
    rw [pm_comp, pm_ite, pm_id, pm_zero] at this
    exact this

set_option maxHeartbeats 1600000 in
lemma rhoNeg_real (i : Fin n) (c : ℕ)
    (σ' : WtFamily (D τ₀) (ofComp μ) (.comp (.F i) (.E i)) (.comp (.E i) (.F i)))
    (δ : Fin c → WtFamily (D τ₀) (ofComp μ) (.comp (.F i) (.E i)) .one)
    (hinv : ∀ M h, (D τ₀).IsRhoNegInverseAt i c M (σ' M h) (fun r => δ r M h)) :
    ∃ (Hs : wordB k m (.comp (.F i) (.E i)) ≫ Pw k μ ⟶ wordB k m (.comp (.E i) (.F i)) ≫ Pw k μ)
      (Hδ : Fin c → (wordB k m (.comp (.F i) (.E i)) ≫ Pw k μ ⟶ wordB k m .one ≫ Pw k μ)),
      (∀ μ', IsRhoNegInvV μ μ' i c (pieceMap Hs μ') (fun r => pieceMap (Hδ r) μ')) ∧
      (∀ M h, cj τ₀ (σ' M h) = real Hs M.obj) ∧ ∀ r M h, cj τ₀ (δ r M h) = real (Hδ r) M.obj := by
  obtain ⟨Hs, Hδ, ⟨G1, G2, G3, G4, G5⟩, h1, h2⟩ :=
    rhoNeg_real_gen (W0 := .one) (W1 := .comp (.E i) (.F i)) (W2 := .comp (.F i) (.E i))
      (fun M _ => ((D τ₀).σ i i).app M) (fun r M _ => ((D τ₀).cupDots i r).app M)
      (gcell (W := .comp (.E i) (.F i)) (W' := .comp (.F i) (.E i)) (sigmaB k n m i i) μ)
      (fun r => gcell (W := .one) (W' := .comp (.F i) (.E i)) (cupDotsB k m i r) μ)
      (fun M h => by rw [cj_σ]; exact (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm)
      (fun r M h => by
        rw [cj_cupDots]; exact (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm)
      σ' δ (fun M h => (hinv M h).1) (fun M h => (hinv M h).2.1) (fun r M h => (hinv M h).2.2.1 r)
      (fun r M h => (hinv M h).2.2.2.1 r) (fun r r' M h => (hinv M h).2.2.2.2 r r')
  refine ⟨Hs, Hδ, fun μ' => ⟨?_, ?_, fun r => ?_, fun r => ?_, fun r r' => ?_⟩, h1, h2⟩
  · have := congrArg (fun x => pieceMap x μ') G1
    rw [pm_add, pm_comp, pm_sum, pm_id, Finset.sum_congr rfl (fun r _ => pm_comp μ' _ _)] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') G2
    rw [pm_comp, pm_id] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') (G3 r)
    rw [pm_comp, pm_zero] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') (G4 r)
    rw [pm_comp, pm_zero] at this
    exact this
  · have := congrArg (fun x => pieceMap x μ') (G5 r r')
    rw [pm_comp, pm_ite, pm_id, pm_zero] at this
    exact this

end Vmn

end CatSW
