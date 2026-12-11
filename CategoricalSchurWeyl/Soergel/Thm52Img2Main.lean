/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Img2

/-!
# Theorem 6.9 (`thm_fullness_Web`) literally in terms of `𝕍_{m,n} = VV`, part 2

Paper, `paper/main.tex` l. 3053–3062:

> **Theorem 6.9.** Let `W, W' : λ → μ` be words in the `E_i` and `F_i`, with both weights in the
> support. Every bimodule map from `𝕍_{m,n}(W)` to `𝕍_{m,n}(W')` is a linear combination of
> images of diagrams with polynomials allowed in their regions.

* `isTr_whL`, `isTr_whR` : the transports of the horizontal compositions of `𝒮Bim_0` with an image
  `VV(h)` (through `mapComp`) are T2b's `whL`, `whR`;
* `imgVV_of_imgDiag` : every map of `ImgDiag` (Thm52Img.lean) is the transport of a 2-morphism in
  `ImgVV`, by induction on `ImgDiag`;
* **`theorem_6_9_literal`** : for all 1-morphisms `f, g : λ ⟶ λ'` of `𝒜_{n+1}`, *every*
  2-morphism `VV(f) ⟶ VV(g)` of `𝒮Bim_0` lies in `ImgVV` (no `VW`, no comparison isomorphism in
  the statement; for weights outside the support both sides are the zero bimodule);
* `theorem_6_9_literal_VW` : the version with the word bimodules `𝕍(W)1_μ` of Thm69Basic.lean:
  every bimodule map `𝕍(W)1_μ ⟶ 𝕍(W')1_μ` is the transport (`trV`, along the degree-0
  isomorphisms `Ψ`) of a 2-morphism in `ImgVV`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp TwoKM

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Auxiliary lemmas -/

omit [CommRing k] in
lemma wr_zero {k : Type u} [CommRing k] {A B C : GrAlg k} {f g : A ⟶ B} (h : B ⟶ C) :
    (0 : f ⟶ g) ▷ h = 0 := by
  rw [← zero_smul k (0 : f ⟶ g), wr_smul, zero_smul]

lemma real_zero {B : GrAlg k} {S S' : AA k n m ⟶ AA k n m} {ν : WeakComp n m}
    (X : AA k n m ⟶ B) : real (0 : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) X = 0 := by
  simp [real, wr_zero]

lemma real_of_isZero {B : GrAlg k} {S S' : AA k n m ⟶ AA k n m} {ν : WeakComp n m}
    (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (X : AA k n m ⟶ B) (hX : IsZero (piece X ν)) :
    real H X = 0 := by
  have hz : IsZero (Pw k ν ≫ piece X ν) := SBim0.isZero_comp_right _ hX
  simp only [real]
  rw [hz.eq_of_tgt (pπ X ν) 0, wl_zero, zero_comp]

lemma whL_zero (U : Word (Fin n)) {μ ν : WeakComp n m} {W W' : Word (Fin n)} (μ' : WeakComp n m) :
    whL U (0 : VW k m μ ν W ⟶ VW k m μ ν W') μ' = 0 := by
  unfold whL
  rw [liftP_zero, wl_zero, zero_comp, comp_zero, pieceMap_zero]
  rfl

lemma isZero_of_eq_none_right {o : Option (WeakComp n m)} (e : o = none) {B : GrAlg k}
    (X : B ⟶ Ob k m o) : IsZero X := by
  cases e; exact isZero_of_none_right X

lemma isZero_of_eq_none_left {o : Option (WeakComp n m)} (e : o = none) {B : GrAlg k}
    (X : Ob k m o ⟶ B) : IsZero X := by
  cases e; exact isZero_of_none_left X

/-- The realization step for the horizontal composition on the right (`whR`), in the support. -/
lemma real_step {μ ν : WeakComp n m} {U W W' : Word (Fin n)} {P : Rinv k m (L ν) ⟶ Rinv k m (L μ)}
    (e : wordB k m U ≫ Pw k μ ≅ Pw k ν ≫ P) (Hν : wordB k m W ≫ Pw k ν ⟶ wordB k m W' ≫ Pw k ν) :
    (α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ wordB k m W ◁ e.hom ≫
        (α_ (wordB k m W) (Pw k ν) P).inv ≫ Hν ▷ P =
      ((α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ real Hν (wordB k m U ≫ Pw k μ) ≫
            (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv) ≫
        (α_ (wordB k m W') (wordB k m U) (Pw k μ)).hom ≫ wordB k m W' ◁ e.hom ≫
          (α_ (wordB k m W') (Pw k ν) P).inv := by
  rw [real_via Hν e]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- The realization step for the horizontal composition on the right (`whR`). -/
lemma tro_real {μ ν : WeakComp n m} {U W W' : Word (Fin n)} (oa ob : Option (WeakComp n m))
    (ea : oa = some μ) (eb : ob = some ν) {P : Ob k m ob ⟶ Ob k m oa}
    (e : wordB k m U ≫ Pwo k oa ≅ Pwo k ob ≫ P) (Hν : wordB k m W ≫ Pw k ν ⟶ wordB k m W' ≫ Pw k ν) :
    (α_ (wordB k m W) (wordB k m U) (Pwo k oa)).hom ≫ wordB k m W ◁ e.hom ≫
        (α_ (wordB k m W) (Pwo k ob) P).inv ≫ tro ob eb Hν ▷ P =
      tro (S := wordB k m W ≫ wordB k m U) (S' := wordB k m W' ≫ wordB k m U) oa ea
          ((α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ real Hν (wordB k m U ≫ Pw k μ) ≫
            (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv) ≫
        (α_ (wordB k m W') (wordB k m U) (Pwo k oa)).hom ≫ wordB k m W' ◁ e.hom ≫
          (α_ (wordB k m W') (Pwo k ob) P).inv := by
  cases ea; cases eb
  exact real_step (P := P) e Hν

variable [IsDomain k]

/-! ### Horizontal compositions -/

/-- Moving the structure isomorphism `mapComp` (an `eqToHom`) through `Ψ`. -/
lemma Ψc_eqToHom (U W : Word (Fin n)) {a b c : Wt n} (hW : actW W a = b) (hU : actW U b = c)
    (h1 : actW (.comp U W) a = c)
    (e : (G k n m).wordHom W a b hW ≫ (G k n m).wordHom U b c hU = (G k n m).wordHom (.comp U W) a c h1) :
    (Ψc (Ψ k m U b c hU) (Ψ k m W a b hW)).hom ≫ Pwo k (cw m c) ◁ Θ (eqToHom e) =
      (Ψ k m (.comp U W) a c h1).hom := by
  subst hW
  rw [Θ_eqToHom]
  exact Ψc_mid (k := k) (m := m) U W rfl rfl hU rfl h1

lemma wl_Θ_comp {a c : Wt n} {A B C : Xo k m a ⟶ Xo k m c} (η : A ⟶ B) (θ : B ⟶ C) :
    Pwo k (cw m c) ◁ Θ (η ≫ θ) = Pwo k (cw m c) ◁ Θ η ≫ Pwo k (cw m c) ◁ Θ θ := by
  rw [Θ_comp, Bicategory.whiskerLeft_comp]

lemma Ψc_eqToHom' (U W : Word (Fin n)) {a b c : Wt n} (hW : actW W a = b) (hU : actW U b = c)
    (h1 : actW (.comp U W) a = c)
    (e : (G k n m).wordHom (.comp U W) a c h1 = (G k n m).wordHom W a b hW ≫ (G k n m).wordHom U b c hU) :
    (Ψ k m (.comp U W) a c h1).hom ≫ Pwo k (cw m c) ◁ Θ (eqToHom e) =
      (Ψc (Ψ k m U b c hU) (Ψ k m W a b hW)).hom := by
  subst hW
  rw [Θ_eqToHom]
  exact Ψc_mid (k := k) (m := m) U W rfl rfl hU rfl hU

/-- **`whL` is the transport of the horizontal composition `t ▷ VV(U)` of `𝒮Bim_0`.** -/
lemma isTr_whL {a b c : Wt n} {μ ν μ' : WeakComp n m} (ea : cw m a = some μ)
    (ec : cw m c = some μ') {U W W' : Word (Fin n)}
    (hW : actW W a = b) (hW' : actW W' a = b) (hU : actW U b = c)
    (h1 : actW (.comp U W) a = c) (h2 : actW (.comp U W') a = c)
    (e1 : (G k n m).wordHom (.comp U W) a c h1 = (G k n m).wordHom W a b hW ≫ (G k n m).wordHom U b c hU)
    (e2 : (G k n m).wordHom W' a b hW' ≫ (G k n m).wordHom U b c hU = (G k n m).wordHom (.comp U W') a c h2)
    (t : (G k n m).wordHom W a b hW ⟶ (G k n m).wordHom W' a b hW')
    (x : VW k m μ ν W ⟶ VW k m μ ν W') (ht : IsTr ea hW hW' t x) :
    IsTr ea h1 h2 (eqToHom e1 ≫ t ▷ (G k n m).wordHom U b c hU ≫ eqToHom e2) (whL U x μ') := by
  unfold IsTr at ht ⊢
  rw [wl_Θ_comp, wl_Θ_comp, ← Category.assoc, Ψc_eqToHom' U W hW hU h1 e1, Θ_whiskerRight]
  have step := step_whiskerRight (Ψ k m U b c hU) (Ψ k m W a b hW) (Ψ k m W' a b hW') (Θ t) _ ht
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [step]
  refine (Category.assoc _ _ _).trans ?_
  erw [Ψc_eqToHom U W' hW' hU h2 e2]
  rw [tro_whisker]
  congr 2
  exact eq_liftP_of_concAt (concAt_word ea (.comp U W) h1 ec) _

/-- **`whR` is the transport of the horizontal composition `VV(U) ◁ t` of `𝒮Bim_0`.** -/
lemma isTr_whR {a b c : Wt n} {μ ν μ' : WeakComp n m} {U W W' : Word (Fin n)}
    (ea : cw m a = some μ) (eb : cw m b = some ν) (ec : cw m c = some μ') (hU : actW U a = b)
    (hW : actW W b = c) (hW' : actW W' b = c)
    (h1 : actW (.comp W U) a = c) (h2 : actW (.comp W' U) a = c)
    (e1 : (G k n m).wordHom (.comp W U) a c h1 = (G k n m).wordHom U a b hU ≫ (G k n m).wordHom W b c hW)
    (e2 : (G k n m).wordHom U a b hU ≫ (G k n m).wordHom W' b c hW' = (G k n m).wordHom (.comp W' U) a c h2)
    (t : (G k n m).wordHom W b c hW ⟶ (G k n m).wordHom W' b c hW')
    (x : VW k m ν μ' W ⟶ VW k m ν μ' W') (ht : IsTr eb hW hW' t x) :
    IsTr ea h1 h2 (eqToHom e1 ≫ (G k n m).wordHom U a b hU ◁ t ≫ eqToHom e2)
      (whR (μ := μ) U x μ') := by
  unfold IsTr at ht ⊢
  rw [wl_Θ_comp, wl_Θ_comp, ← Category.assoc, Ψc_eqToHom' W U hU hW h1 e1, Θ_whiskerLeft]
  have hH := tro_real (W := W) (W' := W') (cw m a) (cw m b) ea eb (Ψ k m U a b hU) (liftP μ' x)
  have step := step_whiskerLeft (Ψ k m U a b hU) (Ψ k m W b c hW) (Ψ k m W' b c hW') (Θ t) _ _
    ht hH
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [step]
  refine (Category.assoc _ _ _).trans ?_
  erw [Ψc_eqToHom W' U hU hW' h2 e2]
  congr 2
  exact eq_liftP_of_concAt (concAt_word ea (.comp W U) h1 ec) _

/-! ### Every map of `ImgDiag` is the transport of a 2-morphism in `ImgVV` -/

/-- The 1-morphism of `𝒜_{n+1}` with word `W` from `a` to `c`. -/
abbrev homW {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} (W : Word (Fin n))
    (h : weight a + W.shift Vmn.α = weight c) : a ⟶ c :=
  TwoKM.Hom1.mk W h

variable (k n) in
/-- A weight as an object of `𝒜_{n+1}`. -/
abbrev objW (x : Wt n) : TwoKM k n (Wt n) Vmn.α Vmn.pairing := x

lemma Hof_cast {a b : Wt n} {W W' : Word (Fin n)} (e : a = b) (p : PreV k n a W W')
    (μ : WeakComp n m) : Hof (e ▸ p) μ = Hof p μ := by
  subst e; rfl

lemma act_of_wt {a c : Wt n} {W : Word (Fin n)} (h : a + W.shift Vmn.α = c) : actW W a = c :=
  (TwoKM.act_eq _ _ _).trans h

lemma whR_zero (U : Word (Fin n)) {μ ν ρ : WeakComp n m} {W W' : Word (Fin n)} (μ' : WeakComp n m) :
    whR (μ := μ) U (0 : VW k m ν ρ W ⟶ VW k m ν ρ W') μ' = 0 := by
  unfold whR
  rw [liftP_zero, real_zero, zero_comp, comp_zero, pieceMap_zero]
  rfl

lemma whR_eq_zero (U : Word (Fin n)) {μ ν ρ : WeakComp n m} {W W' : Word (Fin n)} (μ' : WeakComp n m)
    (h : VW k m ν ρ W ⟶ VW k m ν ρ W') (hz : IsZero (VW k m μ ν U)) :
    whR (μ := μ) U h μ' = 0 := by
  unfold whR
  rw [real_of_isZero _ _ hz, zero_comp, comp_zero, pieceMap_zero]
  rfl

lemma ImgVV.of_eq {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    {θ θ' : (VV k n m).map f ⟶ (VV k n m).map g} (h : ImgVV k n m θ') (e : θ = θ') :
    ImgVV k n m θ := e ▸ h

/-- **`ImgDiag ⊆` transports of `ImgVV`**: if `x : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` (target `μ'`) is in
`ImgDiag`, then every 2-morphism `θ : VV(f) ⟶ VV(g)` (`f, g : λ ⟶ λ'` with words `W, W'`,
`λ = ofComp μ`, `λ' = ofComp μ'`) whose transport is `x` lies in `ImgVV`. -/
theorem imgVV_of_imgDiag {μ μ' : WeakComp n m} {W W' : Word (Fin n)}
    {x : VW k m μ μ' W ⟶ VW k m μ μ' W'} (hx : ImgDiag k m μ μ' W W' x) :
    ∀ (a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (ea : cw m (weight a) = some μ)
      (_ : cw m (weight c) = some μ') (hf : weight a + W.shift Vmn.α = weight c)
      (hg : weight a + W'.shift Vmn.α = weight c)
      (θ : (VV k n m).map (homW W hf) ⟶ (VV k n m).map (homW W' hg)),
      IsTr ea (KLData.wordAct (homW W hf)) (KLData.wordAct (homW W' hg)) θ x →
      ImgVV k n m θ := by
  induction hx with
  | @img μ μ' W W' p =>
    intro a c ea ec hf hg θ hθ
    have e : ofComp μ = weight a := cw_eq_some.1 ea
    have h1 := isTr_trV (ea := ea) ec ((VV k n m).map₂ (TwoKM.mk (e ▸ p : PreV k n (weight a) W W') :
      homW W hf ⟶ homW W' hg))
    rw [trV_map₂ ea ec, Hof_cast] at h1
    rw [hθ.unique h1]
    exact ImgVV.img _
  | poly μ μ' p =>
    intro a c ea ec hf hg θ hθ
    obtain rfl : objA k n m μ = a := cw_eq_some.1 ea
    have hc : c = objA k n m μ := by simp at hf; exact hf.symm
    subst hc
    obtain rfl : μ = μ' := Option.some.inj ((cw_ofComp μ).symm.trans ec)
    have hp : IsTr ea (KLData.wordAct (homW .one hf)) (KLData.wordAct (homW .one hg))
        (polyVV k n m μ p) (VWmap (W := .one) (W' := .one) (polyG k m μ p) μ μ) := by
      unfold IsTr VWmap
      rw [← eq_liftP_of_concAt (concAt_word ea .one (KLData.wordAct (homW .one hf)) ec)]
      exact polyO_spec μ p _ ea
    rw [hθ.unique hp]
    exact ImgVV.poly μ p
  | @comp μ μ' W W' W'' x₁ x₂ _ _ ih₁ ih₂ =>
    intro a c ea ec hf hg θ hθ
    by_cases hm : weight a + W'.shift Vmn.α = weight c
    · have i₁ := ih₁ a c ea ec hf hm _ (isTr_mkT x₁)
      have i₂ := ih₂ a c ea ec hm hg _ (isTr_mkT x₂)
      rw [hθ.unique ((isTr_mkT x₁).comp (isTr_mkT x₂))]
      exact i₁.comp i₂
    · have hz : IsZero (VW k m μ μ' W') := isZero_VW_of_conc ea W' rfl μ' fun e => hm
        ((TwoKM.act_eq _ _ _).symm.trans ((cw_eq_some.1 e).symm.trans (cw_eq_some.1 ec)))
      rw [show x₁ ≫ x₂ = 0 by rw [hz.eq_of_tgt x₁ 0, zero_comp]] at hθ
      rw [hθ.unique IsTr.zero]
      exact ImgVV.zero _ _
  | @whiskerLeft μ ν W W' U h μ' _ ih =>
    intro a c ea ec hf hg θ hθ
    have hsh : W'.shift Vmn.α = W.shift Vmn.α := by
      have := hf.trans hg.symm
      simp only [shift_comp] at this
      exact (add_left_cancel (add_left_cancel this)).symm
    have hW : weight a + W.shift Vmn.α = actW W (weight a) := (TwoKM.act_eq _ _ _).symm
    have hW' : weight a + W'.shift Vmn.α = actW W (weight a) := by rw [hsh]; exact hW
    have hU : actW W (weight a) + U.shift Vmn.α = weight c := by
      rw [← hW, ← hf, shift_comp]; abel
    by_cases hb : cw m (actW W (weight a)) = some ν
    · have i := ih a (objW k n (actW W (weight a))) ea hb hW hW' _ (isTr_mkT h)
      have i2 := ImgVV.whiskerRight (homW U hU : objW k n (actW W (weight a)) ⟶ c) i
      refine ImgVV.of_eq i2 (hθ.unique ?_)
      exact isTr_whL ea ec (act_of_wt hW) (act_of_wt hW') (act_of_wt hU) _ _ rfl
        ((G k n m).wordHom_comp U W' _ _ _ _ _ _).symm _ h (isTr_mkT h)
    · have hz : IsZero (VW k m μ ν W) := isZero_VW_of_conc ea W rfl ν hb
      rw [hz.eq_of_src h 0, whL_zero] at hθ
      rw [hθ.unique IsTr.zero]
      exact ImgVV.zero _ _
  | @whiskerRight μ ν ρ W W' U h μ' _ ih =>
    intro a c ea ec hf hg θ hθ
    have hU : weight a + U.shift Vmn.α = actW U (weight a) := (TwoKM.act_eq _ _ _).symm
    have hW : actW U (weight a) + W.shift Vmn.α = weight c := by
      rw [← hU, ← hf, shift_comp]; abel
    have hW' : actW U (weight a) + W'.shift Vmn.α = weight c := by
      rw [← hU, ← hg, shift_comp]; abel
    by_cases hb : cw m (actW U (weight a)) = some ν
    · by_cases hρ : ρ = μ'
      · subst hρ
        have i := ih (objW k n (actW U (weight a))) c hb ec hW hW' _ (isTr_mkT h)
        have i2 := ImgVV.whiskerLeft (homW U hU : a ⟶ objW k n (actW U (weight a))) i
        refine ImgVV.of_eq i2 (hθ.unique ?_)
        exact isTr_whR ea hb ec (act_of_wt hU) (act_of_wt hW) (act_of_wt hW') _ _ rfl rfl _ h
          (isTr_mkT h)
      · have hz : IsZero (VW k m ν ρ W) := isZero_VW_of_conc hb W (act_of_wt hW) ρ
          fun e => hρ (Option.some.inj (e.symm.trans ec))
        rw [hz.eq_of_src h 0, whR_zero] at hθ
        rw [hθ.unique IsTr.zero]
        exact ImgVV.zero _ _
    · rw [whR_eq_zero U μ' h (isZero_VW_of_conc ea U rfl ν hb)] at hθ
      rw [hθ.unique IsTr.zero]
      exact ImgVV.zero _ _
  | zero μ μ' W W' =>
    intro a c ea ec hf hg θ hθ
    rw [hθ.unique IsTr.zero]
    exact ImgVV.zero _ _
  | @add μ μ' W W' x₁ x₂ _ _ ih₁ ih₂ =>
    intro a c ea ec hf hg θ hθ
    rw [hθ.unique ((isTr_mkT x₁).add (isTr_mkT x₂))]
    exact (ih₁ a c ea ec hf hg _ (isTr_mkT x₁)).add (ih₂ a c ea ec hf hg _ (isTr_mkT x₂))
  | @smul μ μ' W W' x₁ r _ ih =>
    intro a c ea ec hf hg θ hθ
    rw [hθ.unique ((isTr_mkT x₁).smul r)]
    exact (ih a c ea ec hf hg _ (isTr_mkT x₁)).smul r

/-! ### Theorem 6.9, literally -/

/-- **Theorem 6.9** (`thm_fullness_Web`, paper l. 3058–3062), literally in terms of the 2-functor
`𝕍_{m,n} = VV : 𝒜_{n+1} → 𝒮Bim_0` of Theorem 5.2: for all 1-morphisms `f, g : λ ⟶ λ'` of
`𝒜_{n+1}` (words in the `E_i`, `F_i`), every 2-morphism `VV(f) ⟶ VV(g)` of `𝒮Bim_0` (i.e. every
bimodule map `𝕍_{m,n}(f) ⟶ 𝕍_{m,n}(g)` of any degree) is a `k`-linear combination of images
`VV.map₂ η` of 2-morphisms of `𝒜_{n+1}` with polynomials `p ∈ R^{L(ν)}` allowed in the regions
(`ImgVV`).  (If `λ` or `λ'` is not in the support, `VV(f)` and `VV(g)` are zero bimodules.) -/
theorem theorem_6_9_literal {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (θ : (VV k n m).map f ⟶ (VV k n m).map g) : ImgVV k n m θ := by
  obtain ha | ⟨μ, ha⟩ : cw m (weight a) = none ∨ ∃ μ, cw m (weight a) = some μ := by
    cases cw m (weight a) <;> simp
  · have : θ = 0 := Θ_injective ((isZero_of_eq_none_right ha (Θo ((VV k n m).map f))).eq_of_src _ _)
    rw [this]
    exact ImgVV.zero f g
  obtain hc | ⟨μ', hc⟩ : cw m (weight c) = none ∨ ∃ μ', cw m (weight c) = some μ' := by
    cases cw m (weight c) <;> simp
  · have : θ = 0 := Θ_injective ((isZero_of_eq_none_left hc (Θo ((VV k n m).map f))).eq_of_src _ _)
    rw [this]
    exact ImgVV.zero f g
  obtain ⟨W, hf⟩ := f
  obtain ⟨W', hg⟩ := g
  exact imgVV_of_imgDiag (theorem_6_9_images μ μ' W W' (trV ha _ _ θ)) a c ha hc hf hg θ
    (isTr_trV hc θ)

/-! ### The version with the word bimodules `𝕍(W)1_μ` -/

variable (k n m) in
/-- **`ImgDiagVV`**: the bimodule maps `x : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` (target `μ'`; `W, W'` words from
`λ = ofComp μ` to `λ' = ofComp μ'`) that are the transport (`trV`, along the degree-0 comparison
isomorphisms `Ψ`) of a 2-morphism `VV(W) ⟶ VV(W')` of `𝒮Bim_0` in `ImgVV`. -/
def ImgDiagVV (μ μ' : WeakComp n m) (W W' : Word (Fin n))
    (hf : ofComp μ + W.shift Vmn.α = ofComp μ') (hg : ofComp μ + W'.shift Vmn.α = ofComp μ')
    (x : VW k m μ μ' W ⟶ VW k m μ μ' W') : Prop :=
  ∃ θ : (VV k n m).map (homW (a := objA k n m μ) (c := objA k n m μ') W hf) ⟶
      (VV k n m).map (homW (a := objA k n m μ) (c := objA k n m μ') W' hg),
    ImgVV k n m θ ∧ trV (cw_ofComp μ) _ _ θ = x

/-- `ImgDiag ⊆ ImgDiagVV`. -/
theorem imgDiag_imgDiagVV {μ μ' : WeakComp n m} {W W' : Word (Fin n)}
    {x : VW k m μ μ' W ⟶ VW k m μ μ' W'} (hx : ImgDiag k m μ μ' W W' x)
    (hf : ofComp μ + W.shift Vmn.α = ofComp μ') (hg : ofComp μ + W'.shift Vmn.α = ofComp μ') :
    ImgDiagVV k n m μ μ' W W' hf hg x :=
  ⟨mkT (cw_ofComp μ) _ _ x,
    imgVV_of_imgDiag hx (objA k n m μ) (objA k n m μ') (cw_ofComp μ) (cw_ofComp μ') hf hg _
      (isTr_mkT x),
    trV_mkT (cw_ofComp μ') x⟩

/-- **Theorem 6.9 with the word bimodules**: every bimodule map `x : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` (of any
degree; `W, W'` words from `λ = ofComp μ` to `λ' = ofComp μ'`) is the transport, along the
degree-0 comparison isomorphisms `Ψ`, of a 2-morphism `VV(W) ⟶ VV(W')` of `𝒮Bim_0` lying in
`ImgVV`. -/
theorem theorem_6_9_literal_VW (μ μ' : WeakComp n m) (W W' : Word (Fin n))
    (hf : ofComp μ + W.shift Vmn.α = ofComp μ') (hg : ofComp μ + W'.shift Vmn.α = ofComp μ')
    (x : VW k m μ μ' W ⟶ VW k m μ μ' W') : ImgDiagVV k n m μ μ' W W' hf hg x :=
  ⟨mkT (cw_ofComp μ) _ _ x, theorem_6_9_literal _, trV_mkT (cw_ofComp μ') x⟩

/-! ### The polynomial-free part is exactly the set of images -/

variable (k n m) in
/-- The polynomial-free part of `ImgVV`: generated by the images `VV.map₂ η` alone. -/
inductive ImgVV₀ : ∀ {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c},
    ((VV k n m).map f ⟶ (VV k n m).map g) → Prop
  | img {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c} (η : f ⟶ g) :
      ImgVV₀ ((VV k n m).map₂ η)
  | comp {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g h : a ⟶ c}
      {θ : (VV k n m).map f ⟶ (VV k n m).map g} {θ' : (VV k n m).map g ⟶ (VV k n m).map h} :
      ImgVV₀ θ → ImgVV₀ θ' → ImgVV₀ (θ ≫ θ')
  | whiskerLeft {a b c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} (f : a ⟶ b) {g h : b ⟶ c}
      {θ : (VV k n m).map g ⟶ (VV k n m).map h} :
      ImgVV₀ θ → ImgVV₀ (((VV k n m).mapComp f g).hom ≫ (VV k n m).map f ◁ θ ≫
        ((VV k n m).mapComp f h).inv)
  | whiskerRight {a b c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ b}
      {θ : (VV k n m).map f ⟶ (VV k n m).map g} (h : b ⟶ c) :
      ImgVV₀ θ → ImgVV₀ (((VV k n m).mapComp f h).hom ≫ θ ▷ (VV k n m).map h ≫
        ((VV k n m).mapComp g h).inv)
  | zero {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} (f g : a ⟶ c) :
      ImgVV₀ (0 : (VV k n m).map f ⟶ (VV k n m).map g)
  | add {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
      {θ θ' : (VV k n m).map f ⟶ (VV k n m).map g} : ImgVV₀ θ → ImgVV₀ θ' → ImgVV₀ (θ + θ')
  | smul {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
      {θ : (VV k n m).map f ⟶ (VV k n m).map g} (r : k) : ImgVV₀ θ → ImgVV₀ (r • θ)

lemma ImgVV₀.imgVV {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    {θ : (VV k n m).map f ⟶ (VV k n m).map g} (h : ImgVV₀ k n m θ) : ImgVV k n m θ := by
  induction h with
  | img η => exact .img η
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | whiskerLeft f _ ih => exact ih.whiskerLeft f
  | whiskerRight h _ ih => exact ih.whiskerRight h
  | zero f g => exact .zero f g
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul r _ ih => exact ih.smul r

lemma VV_map₂_zero {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} (f g : a ⟶ c) :
    (VV k n m).map₂ (0 : f ⟶ g) = 0 := by
  have := VV_map₂_smul (k := k) (n := n) (m := m) (0 : k) (0 : f ⟶ g)
  rwa [zero_smul, zero_smul] at this

/-- **The polynomial-free part of `ImgVV` is exactly the set of images `VV.map₂ η`.** -/
theorem imgVV₀_iff {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (θ : (VV k n m).map f ⟶ (VV k n m).map g) :
    ImgVV₀ k n m θ ↔ ∃ η : f ⟶ g, (VV k n m).map₂ η = θ := by
  constructor
  · intro h
    induction h with
    | img η => exact ⟨η, rfl⟩
    | comp _ _ ih₁ ih₂ =>
      obtain ⟨η, rfl⟩ := ih₁
      obtain ⟨η', rfl⟩ := ih₂
      exact ⟨η ≫ η', (VV k n m).map₂_comp η η'⟩
    | whiskerLeft f _ ih =>
      obtain ⟨η, rfl⟩ := ih
      exact ⟨f ◁ η, (VV k n m).map₂_whisker_left f η⟩
    | whiskerRight h _ ih =>
      obtain ⟨η, rfl⟩ := ih
      exact ⟨η ▷ h, (VV k n m).map₂_whisker_right η h⟩
    | zero f g => exact ⟨0, VV_map₂_zero f g⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨η, rfl⟩ := ih₁
      obtain ⟨η', rfl⟩ := ih₂
      exact ⟨η + η', VV_map₂_add η η'⟩
    | smul r _ ih =>
      obtain ⟨η, rfl⟩ := ih
      exact ⟨r • η, VV_map₂_smul r η⟩
  · rintro ⟨η, rfl⟩
    exact .img η

end Thm52

end CatSW
