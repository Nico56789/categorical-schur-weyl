/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Main

/-!
# Theorem 6.9 (`thm_fullness_Web`) in terms of the images of the 2-functor `𝕍_{m,n}`

Theorem 6.9 (`theorem_6_9`, Thm69.lean) says that every bimodule map
`𝕍(W)1_λ ⟶ 𝕍(W')1_λ` is in `PolyDiag` (images of diagrams with polynomials in their regions,
where "image of a diagram" was defined through the global maps).  Here we restate it with the
2-functor `𝕍_{m,n} = VV` of Theorem 5.2 (Thm52Main.lean).

* **The images of `VV`.**  For a 2-morphism `φ = [p]` of `𝒜_{n+1}` between 1-morphisms
  `f, g : λ ⟶ λ'` (words `W`, `W'`), `VV_map₂_spec` says that `VV.map₂ φ`, inflated by
  `1_{λ'} ⊗ -` and conjugated by the canonical isomorphisms `Ψ : 𝕍(W) ⊗ 1_λ ≅ 1_{λ'} ⊗ VV(f)`,
  is the bimodule map `Hofo p` realizing `p` on `𝒱_{m,n}`; for `λ = ofComp μ` in the support
  this is `Hof p μ`, whose weight piece at `λ' = ofComp μ'` is the bimodule map
  `pieceMap (Hof p μ) μ' : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` of the target `μ'`.  We call these maps the
  *images of `VV`* (`ImgDiag.img`).
* `ImgDiag` : the smallest class of bimodule maps `𝕍(W)1_μ ⟶ 𝕍(W')1_μ` containing the images of
  `VV` and the multiplications by polynomials `p ∈ R^{L(μ)}` on the identity bimodules, closed
  under vertical composition, horizontal composition with identities of word bimodules
  (`whL`, `whR`, i.e. `1 ⊗ h`, `h ⊗ 1`: `whL_eq`, `whR_eq`) and `k`-linear combinations.
* `polyDiag_imgDiag` : `PolyDiag ⊆ ImgDiag` (every generator of `PolyDiag` is an image of `VV`:
  the dot, crossing, cup, cap, the re-bracketings/unitors are the images of the corresponding
  generators of `𝒜_{n+1}`, and the entries of the inverses of the images of `σ_ij`, `ρ_{i,λ}` are
  the images of the formal inverses, by uniqueness of two-sided (matrix) inverses).
* **`theorem_6_9_images`** : every bimodule map `𝕍(W)1_λ ⟶ 𝕍(W')1_λ` is in `ImgDiag`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp TwoKM

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### The images of `VV` -/

/-- **The images of `VV` are the realizing bimodule maps**: for every 2-morphism `η : f ⟶ g` of
`𝒜_{n+1}`, `η = [p]`, the bimodule map `VV.map₂ η`, inflated and conjugated by `Ψ`, is
`Hofo p` (the bimodule map realizing `p` on `𝒱_{m,n}`; `Hofo p (some μ) = Hof p μ`). -/
theorem VV_map₂_spec {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c} (η : f ⟶ g) :
    ∃ p : PreV k n (weight a) (word f) (word g), Quot.mk _ p = η ∧
      (Ψ k m (word f) (weight a) (weight c) (KLData.wordAct f)).hom ≫
          Pwo k (cw m (weight c)) ◁ Θ ((VV k n m).map₂ η) =
        Hofo k p (cw m (weight a)) ≫ (Ψ k m (word g) (weight a) (weight c) (KLData.wordAct g)).hom := by
  obtain ⟨p⟩ := η
  exact ⟨p, rfl, sound p _ _ rfl _ _⟩

variable (k m) in
/-- **Linear combinations of images of `VV` with polynomials in the regions** (paper
l. 3053–3062, with "image of a diagram" read as "image under the 2-functor `𝕍_{m,n}` of
Theorem 5.2"): see the module docstring. -/
inductive ImgDiag : ∀ (μ μ' : WeakComp n m) (W W' : Word (Fin n)),
    (VW k m μ μ' W ⟶ VW k m μ μ' W') → Prop
  /-- the image (in the target weight `μ'`) of a 2-morphism `[p]` of `𝒜_{n+1}` -/
  | img (μ μ' : WeakComp n m) {W W' : Word (Fin n)} (p : PreV k n (ofComp μ) W W') :
      ImgDiag μ μ' W W' (pieceMap (Hof p μ) μ')
  /-- a polynomial `p ∈ R^{L(μ)}` on the identity bimodule of the weight `μ` -/
  | poly (μ μ' : WeakComp n m) (p : Rinv k m (L μ)) :
      ImgDiag μ μ' .one .one (VWmap (W := .one) (W' := .one) (polyG k m μ p) μ μ')
  /-- vertical composition -/
  | comp {μ μ' : WeakComp n m} {W W' W'' : Word (Fin n)} {a : VW k m μ μ' W ⟶ VW k m μ μ' W'}
      {b : VW k m μ μ' W' ⟶ VW k m μ μ' W''} :
      ImgDiag μ μ' W W' a → ImgDiag μ μ' W' W'' b → ImgDiag μ μ' W W'' (a ≫ b)
  /-- horizontal composition with `𝕍(U)` on the left -/
  | whiskerLeft {μ ν : WeakComp n m} {W W' : Word (Fin n)} (U : Word (Fin n))
      {h : VW k m μ ν W ⟶ VW k m μ ν W'} (μ' : WeakComp n m) :
      ImgDiag μ ν W W' h → ImgDiag μ μ' (.comp U W) (.comp U W') (whL U h μ')
  /-- horizontal composition with `𝕍(U)` on the right -/
  | whiskerRight {μ ν ρ : WeakComp n m} {W W' : Word (Fin n)} (U : Word (Fin n))
      {h : VW k m ν ρ W ⟶ VW k m ν ρ W'} (μ' : WeakComp n m) :
      ImgDiag ν ρ W W' h → ImgDiag μ μ' (.comp W U) (.comp W' U) (whR (μ := μ) U h μ')
  /-- zero -/
  | zero (μ μ' : WeakComp n m) (W W' : Word (Fin n)) : ImgDiag μ μ' W W' 0
  /-- sums -/
  | add {μ μ' : WeakComp n m} {W W' : Word (Fin n)} {a b : VW k m μ μ' W ⟶ VW k m μ μ' W'} :
      ImgDiag μ μ' W W' a → ImgDiag μ μ' W W' b → ImgDiag μ μ' W W' (a + b)
  /-- scalar multiples -/
  | smul {μ μ' : WeakComp n m} {W W' : Word (Fin n)} {a : VW k m μ μ' W ⟶ VW k m μ μ' W'}
      (c : k) : ImgDiag μ μ' W W' a → ImgDiag μ μ' W W' (c • a)

/-! ### The generators of `PolyDiag` are images -/

section Gen

variable {a : Wt n}

lemma Hof_sigma (i j : Fin n) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.sigma i j a : PreV k n a _ _) μ =
      gcell (W := .comp (.E j) (.F i)) (W' := .comp (.F i) (.E j)) (sigmaB k n m i j) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp (.E j) (.F i)) (W' := .comp (.F i) (.E j)) _ μ).trans ?_
  simp only [fam, TwoKM.interp_sigma]
  exact (cj_σ i j (RV k μ)).symm

lemma Hof_capDots (i : Fin n) (r : ℕ) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.capDots i a r : PreV k n a _ _) μ =
      gcell (W := .comp (.E i) (.F i)) (W' := .one) (capDotsB k m i r) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp (.E i) (.F i)) (W' := .one) _ μ).trans ?_
  simp only [fam, TwoKM.interp_capDots]
  exact (cj_capDots i r (RV k μ)).symm

lemma Hof_cupDots (i : Fin n) (r : ℕ) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.cupDots i a r : PreV k n a _ _) μ =
      gcell (W := .one) (W' := .comp (.F i) (.E i)) (cupDotsB k m i r) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .one) (W' := .comp (.F i) (.E i)) _ μ).trans ?_
  simp only [fam, TwoKM.interp_cupDots]
  exact (cj_cupDots i r (RV k μ)).symm

lemma Hof_finSum {W W' : Word (Fin n)} (c : ℕ) (f : Fin c → PreV k n a W W') (μ : WeakComp n m) :
    Hof (Pre.finSum c f) μ = ∑ r : Fin c, Hof (f r) μ := by
  induction c with
  | zero => simp [Pre.finSum, Hof_zero]
  | succ c ih => simp [Pre.finSum, Hof_add, ih, Fin.sum_univ_castSucc]

end Gen

lemma img_of_eq {μ μ' : WeakComp n m} {W W' : Word (Fin n)} (p : PreV k n (ofComp μ) W W')
    {g : VW k m μ μ' W ⟶ VW k m μ μ' W'} (h : pieceMap (Hof p μ) μ' = g) :
    ImgDiag k m μ μ' W W' g := h ▸ ImgDiag.img μ μ' p

lemma rhoPos_hof (μ μ' : WeakComp n m) (i : Fin n) (h0 : 0 ≤ pairing (ofComp μ) i) :
    sigmaV (k := k) μ μ' i i ≫ pieceMap (Hof (Pre.rhoInv i (ofComp μ) : PreV k n _ _ _) μ) μ' +
      ∑ r : Fin (pairing (ofComp μ) i).toNat, capDotsV μ μ' i r ≫
        pieceMap (Hof (Pre.rhoInvPos i (ofComp μ) r r.2 : PreV k n _ _ _) μ) μ' = 𝟙 _ := by
  have hk := Hof_congr (Rel.rhoPos_1 (k := k) i (ofComp μ) h0) μ
  rw [Hof_add, Hof_vcomp, Hof_finSum, Hof_id _ μ rfl, Hof_sigma i i μ rfl] at hk
  have e : ∀ r : Fin (pairing (ofComp μ) i).toNat,
      Hof ((Pre.capDots i (ofComp μ) r).vcomp (Pre.rhoInvPos i (ofComp μ) r r.2) : PreV k n _ _ _) μ =
        gcell (W := .comp (.E i) (.F i)) (W' := .one) (capDotsB k m i r) μ ≫
          Hof (Pre.rhoInvPos i (ofComp μ) r r.2 : PreV k n _ _ _) μ := fun r => by
    rw [Hof_vcomp, Hof_capDots i _ μ rfl]
  rw [Finset.sum_congr rfl (fun r _ => e r)] at hk
  have := congrArg (fun H => pieceMap H μ') hk
  refine Eq.trans ?_ (this.trans (pm_id _))
  rw [pm_add, pm_sum]
  congr 1
  · exact (pm_comp _ _ _).symm
  · exact Finset.sum_congr rfl fun r _ => (pm_comp _ _ _).symm

lemma rhoNeg_hof (μ μ' : WeakComp n m) (i : Fin n) (h0 : pairing (ofComp μ) i ≤ 0) :
    pieceMap (Hof (Pre.rhoInv i (ofComp μ) : PreV k n _ _ _) μ) μ' ≫ sigmaV (k := k) μ μ' i i +
      ∑ r : Fin (-pairing (ofComp μ) i).toNat,
        pieceMap (Hof (Pre.rhoInvNeg i (ofComp μ) r r.2 : PreV k n _ _ _) μ) μ' ≫
          cupDotsV μ μ' i r = 𝟙 _ := by
  have hk := Hof_congr (Rel.rhoNeg_1 (k := k) i (ofComp μ) h0) μ
  rw [Hof_add, Hof_vcomp, Hof_finSum, Hof_id _ μ rfl, Hof_sigma i i μ rfl] at hk
  have e : ∀ r : Fin (-pairing (ofComp μ) i).toNat,
      Hof ((Pre.rhoInvNeg i (ofComp μ) r r.2).vcomp (Pre.cupDots i (ofComp μ) r) : PreV k n _ _ _) μ =
        Hof (Pre.rhoInvNeg i (ofComp μ) r r.2 : PreV k n _ _ _) μ ≫
          gcell (W := .one) (W' := .comp (.F i) (.E i)) (cupDotsB k m i r) μ := fun r => by
    rw [Hof_vcomp, Hof_cupDots i _ μ rfl]
  rw [Finset.sum_congr rfl (fun r _ => e r)] at hk
  have := congrArg (fun H => pieceMap H μ') hk
  refine Eq.trans ?_ (this.trans (pm_id _))
  rw [pm_add, pm_sum]
  congr 1
  · exact (pm_comp _ _ _).symm
  · exact Finset.sum_congr rfl fun r _ => (pm_comp _ _ _).symm

/-- **Every `PolyDiag` map is in `ImgDiag`.** -/
theorem polyDiag_imgDiag {μ μ' : WeakComp n m} {W W' : Word (Fin n)}
    {g : VW k m μ μ' W ⟶ VW k m μ μ' W'} (hg : PolyDiag k m μ μ' W W' g) :
    ImgDiag k m μ μ' W W' g := by
  induction hg with
  | dot μ μ' i => exact img_of_eq (Pre.dot i (ofComp μ)) (by rw [Hof_dot i μ rfl]; rfl)
  | cross μ μ' i j => exact img_of_eq (Pre.cross i j (ofComp μ)) (by rw [Hof_cross i j μ rfl]; rfl)
  | cup μ μ' i => exact img_of_eq (Pre.cup i (ofComp μ)) (by rw [Hof_cup i μ rfl]; rfl)
  | cap μ μ' i => exact img_of_eq (Pre.cap i (ofComp μ)) (by rw [Hof_cap i μ rfl]; rfl)
  | sigmaInv μ μ' i j hij s h₁ h₂ =>
    refine img_of_eq (Pre.sigmaInv i j hij (ofComp μ)) ?_
    have hk : Hof (Pre.sigma i j (ofComp μ) : PreV k n _ _ _) μ ≫
        Hof (Pre.sigmaInv i j hij (ofComp μ)) μ = 𝟙 _ := by
      rw [← Hof_vcomp, Hof_congr (Rel.sigma_hom_inv (k := k) i j hij (ofComp μ)), Hof_id _ μ rfl]
    have hk' : sigmaV (k := k) μ μ' i j ≫ pieceMap (Hof (Pre.sigmaInv i j hij (ofComp μ)) μ) μ' = 𝟙 _ := by
      rw [Hof_sigma (k := k) i j μ rfl] at hk
      change pieceMap (gcell (W := .comp (.E j) (.F i)) (W' := .comp (.F i) (.E j))
        (sigmaB k n m i j) μ) μ' ≫ _ = _
      rw [← pieceMap_comp, hk, pieceMap_id]
    exact (inv_unique_left hk' h₂).symm
  | rhoPosInv μ μ' i c hc s γ hinv =>
    obtain rfl : c = (pairing (ofComp μ) i).toNat := by omega
    have h0 : 0 ≤ pairing (ofComp μ) i := by omega
    obtain ⟨e1, -⟩ := rhoPos_unique _ _ s _ γ _ (rhoPos_hof (k := k) μ μ' i h0) hinv.2.1 hinv.2.2.1
      hinv.2.2.2.1 hinv.2.2.2.2
    rw [e1]
    exact ImgDiag.img μ μ' _
  | rhoPosInvDot μ μ' i c hc s γ hinv r =>
    obtain rfl : c = (pairing (ofComp μ) i).toNat := by omega
    have h0 : 0 ≤ pairing (ofComp μ) i := by omega
    obtain ⟨-, e2⟩ := rhoPos_unique _ _ s _ γ _ (rhoPos_hof (k := k) μ μ' i h0) hinv.2.1 hinv.2.2.1
      hinv.2.2.2.1 hinv.2.2.2.2
    rw [e2 r]
    exact ImgDiag.img μ μ' _
  | rhoNegInv μ μ' i c hc s δ hinv =>
    obtain rfl : c = (-pairing (ofComp μ) i).toNat := by omega
    have h0 : pairing (ofComp μ) i ≤ 0 := by omega
    obtain ⟨e1, -⟩ := rhoNeg_unique _ _ s _ δ _ (rhoNeg_hof (k := k) μ μ' i h0) hinv.2.1 hinv.2.2.1
      hinv.2.2.2.1 hinv.2.2.2.2
    rw [e1]
    exact ImgDiag.img μ μ' _
  | rhoNegInvDot μ μ' i c hc s δ hinv r =>
    obtain rfl : c = (-pairing (ofComp μ) i).toNat := by omega
    have h0 : pairing (ofComp μ) i ≤ 0 := by omega
    obtain ⟨-, e2⟩ := rhoNeg_unique _ _ s _ δ _ (rhoNeg_hof (k := k) μ μ' i h0) hinv.2.1 hinv.2.2.1
      hinv.2.2.2.1 hinv.2.2.2.2
    rw [e2 r]
    exact ImgDiag.img μ μ' _
  | poly μ μ' p => exact ImgDiag.poly μ μ' p
  | id μ μ' W =>
    exact img_of_eq (Pre.id (ofComp μ) W) (by rw [Hof_id W μ rfl, pieceMap_id])
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | whiskerLeft U μ' _ ih => exact ih.whiskerLeft U μ'
  | whiskerRight U μ' _ ih => exact ih.whiskerRight U μ'
  | assoc_hom μ μ' A B C =>
    exact img_of_eq (Pre.assocInv (ofComp μ) C B A) (by rw [Hof_assocInv C B A μ rfl]; rfl)
  | assoc_inv μ μ' A B C =>
    exact img_of_eq (Pre.assoc (ofComp μ) C B A) (by rw [Hof_assoc C B A μ rfl]; rfl)
  | leftUnit_hom μ μ' W =>
    exact img_of_eq (Pre.rightUnitor (ofComp μ) W) (by rw [Hof_rightUnitor W μ rfl]; rfl)
  | leftUnit_inv μ μ' W =>
    exact img_of_eq (Pre.rightUnitorInv (ofComp μ) W) (by rw [Hof_rightUnitorInv W μ rfl]; rfl)
  | rightUnit_hom μ μ' W =>
    exact img_of_eq (Pre.leftUnitor (ofComp μ) W) (by rw [Hof_leftUnitor W μ rfl]; rfl)
  | rightUnit_inv μ μ' W =>
    exact img_of_eq (Pre.leftUnitorInv (ofComp μ) W) (by rw [Hof_leftUnitorInv W μ rfl]; rfl)
  | zero μ μ' W W' => exact ImgDiag.zero μ μ' W W'
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c _ ih => exact ih.smul c

/-- **Theorem 6.9** (`thm_fullness_Web`), in terms of the 2-functor `𝕍_{m,n}` of Theorem 5.2:
every bimodule map `𝕍_{m,n}(W)1_λ ⟶ 𝕍_{m,n}(W')1_λ` (`λ = ofComp μ`, target `μ'`) lies in the
smallest class containing the images of 2-morphisms of `𝒜_{n+1}` under `𝕍_{m,n}` and the
multiplications by polynomials on identity bimodules, closed under vertical composition,
whiskering and `k`-linear combinations. -/
theorem theorem_6_9_images (μ μ' : WeakComp n m) (W W' : Word (Fin n))
    (g : VW k m μ μ' W ⟶ VW k m μ μ' W') : ImgDiag k m μ μ' W W' g :=
  polyDiag_imgDiag (theorem_6_9 μ μ' W W' g)

end Thm52

end CatSW
