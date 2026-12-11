/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremAES2
public import CategoricalSchurWeyl.DoubleCentralizer.SecondAdjunction

/-!
# `𝓑`-linear endomorphisms of `E_i` and `F_i` on `𝒱_{m,n}` are diagrams

For `𝒢 = range Φ` (the functors `- ⊗_R B`, `B ∈ 𝓑`) and the central system `Zsys τ`:

* `Vmn.diag_of_linFamily_EE` : every `𝒢`-linear family `ψ : E_i ⇒ E_i` (on objects of weight
  `lam`) is a diagram: `ψ = ∑_{t < μ_{i+1}} x_i^t ∘ E_i(λ_{p_t})`;
* `Vmn.diag_of_linFamily_FF` : the same for `F_i`, with the downward dot.

These are the hypotheses `hEE`, `hFF` of the abstract results of
`DoubleCentralizer/SecondAdjunction.lean`.

## Proof (for `E_i`, weight `μ`, `μ + α_i = ν`; `F_i` is analogous with the downward dot)

We apply the abstract criterion `SecondAdjunction.diag_of_basis` with `X₀ = R_μ`:

* uniqueness of the coefficients of `∑_{t<b} x^t ∘ E_i(γ_t)` (`E_global_indep'`, from the right
  basis `1, ξ, …, ξ^{b-1}` of `E_i(μ)` over `R^{L(μ)}`);
* every object of weight `μ` is a retract of `R_μ ⊗ B` (`exists_isGradedSummand_Rmu_comp`);
* existence at `R_μ` (`exists_expansion_Rmu`): the dot is
  `x_i = λ_{e_1(Z)} - E_i(λ_{e_1(X)})` (`xGlobal_add_lamp`, `ξ = e_1(X ∪ {ξ}) - e_1(X)`), hence
  every natural `ψ` commutes with it (`comm_dot_E`); writing `ψ(1 ⊗ 1) = ∑_t ξ^t ⊗ r_t`, the two
  bimodule maps `ψ` and `∑_t x^t ∘ E_i(ρ_{r_t})` (right multiplications of `R_μ`) commute with
  the dot and agree on `1 ⊗ 1`, hence everywhere (`exists_expansion_local`).

The coefficients are then automatically natural and `𝓑`-linear (by uniqueness), hence central
by `hbase` (`Vmn.central_eq_lamp`).
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-! ### `E_i`: the dot as a difference of central elements -/

section Elocal

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

/-- `e_1` of the `i`-th block `X` of `μ`, as an element of `R^{L(μ)}`. -/
noncomputable def eX : Rinv k m (L μ) := Rinv.mk (esymmOn hs.Xb 1) (hs.esymmOn_Xb_mem 1)

omit [IsDomain k] in
/-- On `E_i(μ)`, multiplication by `ξ = e_1(X ∪ {ξ}) - e_1(X)`:
`x_i + (· e_1(X)) = e_1(Z) ·`. -/
lemma dotShift_add_rmul :
    dotShift hs + rmul (Ep k i μ ν) (eX hs) = lmul (Ep k i μ ν) (Rinv.esymm (L ν) hs.q 1) := by
  apply GrBimod.hom_ext_apply
  intro x
  apply ringBimod.ext (h₁ := (Set.inter_subset_left : L ν ∩ L μ ⊆ L ν))
    (h₂ := (Set.inter_subset_right : L ν ∩ L μ ⊆ L μ))
  have hpoly : (MvPolynomial.X hs.q : MvPolynomial (Fin m) k) + esymmOn hs.Xb 1 =
      esymmOn hs.Zb 1 := by
    rw [← hs.insert_Xb, show (1 : ℕ) = 0 + 1 from rfl, esymmOn_insert hs.q_notMem_Xb,
      esymmOn_zero]
    ring
  exact (add_mul _ _ _).symm.trans (congrArg (· * _) hpoly)

omit [IsDomain k] in
/-- The global form: on `E_i M`, `M` of weight `μ`, `x_i + E_i(λ_{e_1(X)}) = λ_{e_1(Z)}`. -/
lemma xGlobal_add_lamp (M : AA k n m ⟶ RR k m) (hM : wtZ k m (ofComp μ) M) :
    xGlobal i ▷ M + Ebimod k m i ◁ lamp (eX hs) M =
      lamp (Rinv.esymm (L ν) hs.q 1) (Ebimod k m i ≫ M) := by
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = ν
  · subst hν
    rw [← cancel_mono (EpieceIso hs M).hom, pieceMap_add, Preadditive.add_comp, xGlobal_piece hs M]
    erw [EpieceIso_naturality hs (lamp (eX hs) M)]
    rw [pieceMap_lamp, pieceMap_lamp, lmul_naturality, ← Preadditive.comp_add]
    congr 1
    change dotShift hs ▷ piece M μ + Ep k i μ ν' ◁ lmul (piece M μ) (eX hs) =
      lmul (Ep k i μ ν' ≫ piece M μ) (Rinv.esymm (L ν') hs.q 1)
    rw [GrAlg.whiskerLeft_lmul, GrAlg.lmul_comp, ← PreadditiveBicategory.add_whiskerRight,
      dotShift_add_rmul]
  · have hz : Limits.IsZero (piece (Ebimod k m i ≫ M) ν') := by
      refine wtZ.E hM i ν' fun he => hν (ofComp_injective ?_)
      rw [he, (stepRel_iff_ofComp (i := i)).1 hs]
    exact hz.eq_of_src _ _

end Elocal

omit [IsDomain k] in
lemma Vcat_sub_hom {X Y : Vcat k n m} (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom :=
  (PV k n m).ι.map_sub

omit [IsDomain k] in
lemma comm_sub {C : Type*} [Category C] [Preadditive C] {X : C} (f a b : X ⟶ X)
    (ha : f ≫ a = a ≫ f) (hb : f ≫ b = b ≫ f) : f ≫ (a - b) = (a - b) ≫ f := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, ha, hb]

omit [IsDomain k] in
lemma conj_comm {C : Type*} [Category C] {X Y : C} (φ : X ≅ Y) (a b : X ⟶ X) (a' : Y ⟶ Y)
    (ha : a ≫ φ.hom = φ.hom ≫ a') (hab : b ≫ a = a ≫ b) :
    (φ.inv ≫ b ≫ φ.hom) ≫ a' = a' ≫ (φ.inv ≫ b ≫ φ.hom) := by
  have ha' : φ.inv ≫ a = a' ≫ φ.inv :=
    (Iso.eq_comp_inv φ).2 (by rw [Category.assoc, ha, Iso.inv_hom_id_assoc])
  calc (φ.inv ≫ b ≫ φ.hom) ≫ a' = φ.inv ≫ (b ≫ a) ≫ φ.hom := by
        rw [Category.assoc, Category.assoc, ← ha, Category.assoc]
    _ = (φ.inv ≫ a) ≫ b ≫ φ.hom := by rw [hab, Category.assoc, Category.assoc]
    _ = a' ≫ (φ.inv ≫ b ≫ φ.hom) := by rw [ha', Category.assoc]

omit [IsDomain k] in
lemma conj_eq {C : Type*} [Category C] {X Y : C} (φ : X ≅ Y) (p q : X ⟶ X) (s : Y ⟶ Y)
    (h1 : φ.inv ≫ p ≫ φ.hom = s) (h2 : q ≫ φ.hom = φ.hom ≫ s) : p = q := by
  rw [← cancel_mono φ.hom, h2, ← h1, Iso.hom_inv_id_assoc]

/-- **Step 1**: every natural endomorphism of `E_i` on weight `μ` commutes with the dot
(the dot is `λ_{e_1(Z)} - E_i(λ_{e_1(X)})`, and `ψ` commutes with both terms). -/
lemma comm_dot_E {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)
    (ψ : WtFamily (D τ) (ofComp μ) (.E i) (.E i)) (hψ : ψ.IsNatural) (M : Vcat k n m)
    (h : (D τ).wt (ofComp μ) M) :
    ψ M h ≫ ((D τ).x i).app M = ((D τ).x i).app M ≫ ψ M h := by
  have e : ((D τ).x i).app M = ObjectProperty.homMk (lamp (Rinv.esymm (L ν) hs.q 1)
      (Ebimod k m i ≫ M.obj)) - ((D τ).E i).map (lampV (eX hs) M) := by
    apply ObjectProperty.hom_ext
    rw [Vcat_sub_hom]
    exact eq_sub_of_add_eq (xGlobal_add_lamp hs M.obj h)
  rw [e]
  refine comm_sub _ _ _ ?_ (hψ M M h h (lampV (eX hs) M))
  apply ObjectProperty.hom_ext
  exact (lamp_naturality _ (ψ M h).hom).symm

/-! ### `E_i`: uniqueness of the coefficients (for morphisms between different objects) -/

section Eindep

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

/-- Uniqueness of the coefficients of `1, x, …, x^{b-1}` on `E_i(μ){t} ⊗ P → E_i(μ){t} ⊗ P'`. -/
lemma E_local_indep' {C : GrAlg k} {P P' : Rinv k m (L μ) ⟶ C}
    (β β' : Fin (μ.1 i.succ) → (P ⟶ P'))
    (h : ∑ r : Fin (μ.1 i.succ), endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ β r) =
      ∑ r : Fin (μ.1 i.succ), endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ β' r)) : β = β' := by
  funext r
  apply GrBimod.hom_ext_apply
  intro y
  have key : ∀ (r : ℕ) (γ : P ⟶ P'),
      (endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ γ)).toLin
        (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) y) =
      tmul (M := CatSW.Bim k μ ν) (N := P') (KLLocal.zE hs r) (γ.toLin y) := by
    intro r γ
    rw [GrAlg.comp₂_toLin, LinearMap.comp_apply]
    refine (congrArg (Ep k i μ ν ◁ γ).toLin
      (endPow_whiskerRight_toLin_tmul (dotShift hs) P r _ _)).trans ?_
    change tmul (M := Ep k i μ ν) (N := P')
      ((KLLocal.dotE (k := k) hs).toLin^[r] (KLLocal.zE hs 0)) (γ.toLin y) = _
    rw [dotE_iterate_zE_zero]
    rfl
  have e := congrArg (fun f => f.toLin (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) y)) h
  simp only [sum₂_toLin, LinearMap.sum_apply, key] at e
  have e' := KLLocal.E_tensor_unique hs P' (fun r => (β r).toLin y) (fun r => (β' r).toLin y) e
  exact congrFun e' r

omit [IsDomain k] in
lemma E_piece_sum' {M M' : AA k n m ⟶ RR k m} (β : Fin (μ.1 i.succ) → (M ⟶ M')) :
    pieceMap (∑ r : Fin (μ.1 i.succ), endPow (xGlobal i ▷ M) r ≫ (Ebimod k m i ◁ β r)) ν ≫
        (EpieceIso hs M').hom =
      (EpieceIso hs M).hom ≫ ∑ r : Fin (μ.1 i.succ),
        endPow (dotShift hs ▷ piece M μ) r ≫ (Ep k i μ ν ◁ pieceMap (β r) μ) := by
  rw [pieceMap_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pieceMap_comp, Category.assoc]
  erw [EpieceIso_naturality hs (β r)]
  rw [← Category.assoc, E_piece_pow, Category.assoc]
  rfl

include hs in
lemma E_global_indep' {N N' : AA k n m ⟶ RR k m} (hN : wtZ k m (ofComp μ) N)
    (β β' : Fin (μ.1 i.succ) → (N ⟶ N'))
    (h : ∑ r : Fin (μ.1 i.succ), endPow (xGlobal i ▷ N) r ≫ (Ebimod k m i ◁ β r) =
      ∑ r : Fin (μ.1 i.succ), endPow (xGlobal i ▷ N) r ≫ (Ebimod k m i ◁ β' r)) : β = β' := by
  have hloc := E_local_indep' hs (fun r => pieceMap (β r) μ)
    (fun r => pieceMap (β' r) μ) (by
      rw [← cancel_epi (EpieceIso hs N).hom, ← E_piece_sum', ← E_piece_sum', h])
  funext r
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = μ
  · subst hν; exact congrFun hloc r
  · exact (hN ν' fun he => hν (ofComp_injective he)).eq_of_src _ _

end Eindep

/-! ### `E_i`: existence of the coefficients at `R_μ` -/

section Eexist

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

omit [IsDomain k] in
lemma dotE_iterate_zE (s t : ℕ) :
    (KLLocal.dotE (k := k) hs).toLin^[s] (KLLocal.zE hs t) = KLLocal.zE hs (t + s) := by
  apply ringBimod.ext
  rw [val_dotE_iterate]
  simp [KLLocal.zE, pow_add, mul_comm]

/-- **Local existence**: an endomorphism `g` of `E_i(μ){t} ⊗ P` commuting with the dot is
`∑_t x^t ∘ (E ◁ ρ_{c_t})` (right multiplications), provided `P` is cyclic as a right module. -/
lemma exists_expansion_local {C : GrAlg k} (P : Rinv k m (L μ) ⟶ C) (e : P)
    (he : ∀ y : P, ∃ c : C, y = P.ract c e) (g : Ep k i μ ν ≫ P ⟶ Ep k i μ ν ≫ P)
    (hg : g ≫ dotShift hs ▷ P = dotShift hs ▷ P ≫ g) :
    ∃ c : Fin (μ.1 i.succ) → C,
      g = ∑ t : Fin (μ.1 i.succ), endPow (dotShift hs ▷ P) t ≫ (Ep k i μ ν ◁ rmul P (c t)) := by
  have hex : ∀ w : (Ep k i μ ν ≫ P).carrier, ∃ y : Fin (μ.1 i.succ) → P,
      w = ∑ r : Fin (μ.1 i.succ), tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs r) (y r) :=
    fun w => KLLocal.E_tensor_exists hs P w
  obtain ⟨y, hy⟩ := hex (g.toLin (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) e))
  choose c hc using fun t => he (y t)
  refine ⟨c, ?_⟩
  -- powers of the dot on `ξ^0 ⊗ y`
  have hpow : ∀ (s : ℕ) (t : ℕ) (y : P), (endPow (dotShift hs ▷ P) s).toLin
      (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs t) y) =
      tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs (t + s)) y := by
    intro s t y
    refine (endPow_whiskerRight_toLin_tmul (dotShift hs) P s _ _).trans ?_
    change tmul (M := Ep k i μ ν) (N := P)
      ((KLLocal.dotE (k := k) hs).toLin^[s] (KLLocal.zE hs t)) y = _
    rw [dotE_iterate_zE]
  have hgpow : ∀ s : ℕ, g ≫ endPow (dotShift hs ▷ P) s = endPow (dotShift hs ▷ P) s ≫ g :=
    fun s => endPow_comm hg s
  apply GrBimod.hom_ext_apply
  intro w
  obtain ⟨y', rfl⟩ := hex w
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨c', hc'⟩ := he (y' s)
  rw [hc']
  have hw : tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs s) (P.ract c' e) =
      (Ep k i μ ν ≫ P).ract c' ((endPow (dotShift hs ▷ P) s).toLin
        (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) e)) := by
    rw [hpow, zero_add]; rfl
  conv_lhs => rw [hw, g.map_ract]
  have := congrArg (fun f => f.toLin (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) e))
    (hgpow s)
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply] at this
  rw [← this, hy, map_sum, map_sum, sum₂_toLin, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hpow, GrAlg.comp₂_toLin, LinearMap.comp_apply, hpow, hc t]
  change tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs (t + s)) (P.ract c' (P.ract (c t) e)) =
    tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs (s + t)) (P.ract (c t) (P.ract c' e))
  rw [← ract_mul_apply, ← ract_mul_apply, mul_comm, add_comm]

omit [IsDomain k] in
lemma pieceMap_rmul {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → GrAlg k} {B : GrAlg k}
    (M : GrBimod (GrAlg.pi P) B) (j : ι) (b : B) :
    pieceMap (rmul M b) j = rmul (piece M j) b := by
  ext x
  rw [pieceVal_pieceMap]
  rfl

include hs in
/-- **Existence at `R_μ`**: an endomorphism of `E_i R_μ` commuting with the dot is
`∑_t x^t ∘ E_i(ρ_{r_t})` (right multiplications of `R_μ`). -/
lemma exists_expansion_Rmu (g : Ebimod k m i ≫ Rmu k μ ⟶ Ebimod k m i ≫ Rmu k μ)
    (hg : g ≫ xGlobal i ▷ Rmu k μ = xGlobal i ▷ Rmu k μ ≫ g) :
    ∃ r : Fin (μ.1 i.succ) → RR k m,
      g = ∑ t : Fin (μ.1 i.succ), endPow (xGlobal i ▷ Rmu k μ) t ≫
        (Ebimod k m i ◁ rmul (Rmu k μ) (r t)) := by
  have hx := xGlobal_piece hs (Rmu k μ)
  let P := piece (Rmu k μ) μ
  let g' := (EpieceIso hs (Rmu k μ)).inv ≫ pieceMap g ν ≫ (EpieceIso hs (Rmu k μ)).hom
  have hg' : g' ≫ GrBimod.whiskerRight P (dotShift hs) =
      GrBimod.whiskerRight P (dotShift hs) ≫ g' := by
    have h1 : (EpieceIso hs (Rmu k μ)).inv ≫ pieceMap (xGlobal i ▷ Rmu k μ) ν =
        GrBimod.whiskerRight P (dotShift hs) ≫ (EpieceIso hs (Rmu k μ)).inv := by
      rw [← cancel_mono (EpieceIso hs (Rmu k μ)).hom, Category.assoc, hx, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    have h2 : pieceMap g ν ≫ pieceMap (xGlobal i ▷ Rmu k μ) ν =
        pieceMap (xGlobal i ▷ Rmu k μ) ν ≫ pieceMap g ν := by
      rw [← pieceMap_comp, hg, pieceMap_comp]
    simp only [g', Category.assoc]
    rw [← hx, ← Category.assoc (pieceMap g ν), h2, Category.assoc,
      ← Category.assoc (EpieceIso hs (Rmu k μ)).inv, h1, Category.assoc]
  -- `P` is cyclic, generated by `1`
  let e : P := pieceProj (Rmu k μ) μ (1 : Rinv k m (L μ ∩ ∅))
  have he : ∀ y : P, ∃ c : RR k m, y = P.ract c e := by
    intro y
    refine ⟨Rinv.mk (Rinv.toPoly (J := L μ ∩ ∅) (pieceVal y)) (by simp), ?_⟩
    refine (pieceProj_pieceVal y).symm.trans (Eq.trans ?_ (pieceProj_ract (M := Rmu k μ) (i := μ) _ _))
    congr 1
    apply Rinv.ext
    change Rinv.toPoly (J := L μ ∩ ∅) (pieceVal y) = Rinv.toPoly (J := L μ ∩ ∅) (pieceVal y) * 1
    rw [mul_one]
  obtain ⟨r, hr⟩ := exists_expansion_local hs P e he g' hg'
  refine ⟨r, ?_⟩
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = ν
  · subst hν
    rw [← cancel_mono (EpieceIso hs (Rmu k μ)).hom, E_piece_sum' hs]
    simp only [pieceMap_rmul]
    rw [← hr]
    change _ = (EpieceIso hs (Rmu k μ)).hom ≫ (EpieceIso hs (Rmu k μ)).inv ≫ pieceMap g ν' ≫
      (EpieceIso hs (Rmu k μ)).hom
    rw [Iso.hom_inv_id_assoc]
  · have hz : Limits.IsZero (piece (Ebimod k m i ≫ Rmu k μ) ν') := by
      refine wtZ.E (wtZ_Rmu μ) i ν' fun he => hν (ofComp_injective ?_)
      rw [he, (stepRel_iff_ofComp (i := i)).1 hs]
    exact hz.eq_of_src _ _

end Eexist

/-- `E_i M` vanishes for `M` of weight `lam` unless `lam = μ` and `μ + α_i = ν` for weak
compositions `μ`, `ν`. -/
lemma isZero_E_of_not (i : Fin n) (lam : Wt n)
    (hno : ¬ ∃ μ ν : WeakComp n m, ofComp μ = lam ∧ StepRel i μ ν) (M : Vcat k n m)
    (h : (D τ).wt lam M) : Limits.IsZero (((D τ).E i).obj M) := by
  by_cases hl : ∃ μ : WeakComp n m, ofComp μ = lam
  · obtain ⟨μ, rfl⟩ := hl
    refine D_hzero τ (ofComp μ + α i) ?_ _ (D_hE τ i _ M h)
    rintro ⟨ν, hν⟩
    exact hno ⟨μ, ν, rfl, (stepRel_iff_ofComp (i := i)).2 hν⟩
  · exact Functor.map_isZero _ (D_hzero τ lam (fun ⟨μ, hμ⟩ => hl ⟨μ, hμ⟩) M h)

/-- **`hEE` for `𝒱_{m,n}`**: every `𝓑`-linear family `E_i ⇒ E_i` is a diagram:
`ψ = ∑_{t < μ_{i+1}} x_i^t ∘ E_i(λ_{p_t})`. -/
theorem diag_of_linFamily_EE (i : Fin n) (lam : Wt n) :
    ∀ ψ ∈ LinFamily (Set.range (Φ τ).obj) lam (.E i) (.E i),
      Diag (D τ) pairing (Zsys τ) lam _ _ ψ := by
  intro ψ hψ
  by_cases hex : ∃ μ ν : WeakComp n m, ofComp μ = lam ∧ StepRel i μ ν
  · obtain ⟨μ, ν, rfl, hs⟩ := hex
    let X₀ : Vcat k n m := ⟨Rmu k μ, PV_Rmu μ⟩
    have hX₀ : (D τ).wt (ofComp μ) X₀ := wtZ_Rmu μ
    refine SecondAdjunction.diag_of_basis (U := .E i) (hbase τ _)
      (fun M _ => ((D τ).x i).app M)
      (Diag.dot _ i) (Diag.dot _ i) (μ.1 i.succ) ?_ X₀ hX₀ ?_ ψ hψ ?_
    · -- uniqueness of the coefficients
      intro M M' h γ γ' hγ
      have e := congrArg (fun f => f.hom) hγ
      simp only [Vcat_sum_hom, ObjectProperty.FullSubcategory.comp_hom] at e
      have := E_global_indep' hs h (fun t => (γ t).hom) (fun t => (γ' t).hom) (by
        refine Eq.trans ?_ (e.trans ?_) <;> refine Finset.sum_congr rfl fun t _ => ?_ <;>
          erw [Vcat_endPow_hom] <;> rfl)
      funext t
      exact ObjectProperty.hom_ext _ (congrFun this t)
    · -- every object of weight `μ` is a retract of some `R_μ ⊗ B`
      intro M h
      obtain ⟨B, hB, ι, π, -, -, hιπ⟩ := exists_isGradedSummand_Rmu_comp M.property h
      exact ⟨(Φ τ).obj ⟨B, hB⟩, ⟨_, rfl⟩, ObjectProperty.homMk ι, ObjectProperty.homMk π,
        ObjectProperty.hom_ext _ hιπ⟩
    · -- the expansion at `R_μ`
      obtain ⟨r, hr⟩ := exists_expansion_Rmu hs (ψ X₀ hX₀).hom
        (congrArg (fun f => f.hom) (comm_dot_E τ hs ψ hψ.1 X₀ hX₀))
      refine ⟨fun t => ObjectProperty.homMk (rmul (Rmu k μ) (r t)), ?_⟩
      apply ObjectProperty.hom_ext
      rw [Vcat_sum_hom]
      refine hr.trans (Finset.sum_congr rfl fun t _ => ?_)
      rw [ObjectProperty.FullSubcategory.comp_hom]
      erw [Vcat_endPow_hom]
      rfl
  · exact LocalFullness.diag_of_forall_zero ψ fun M h =>
      (isZero_E_of_not τ i lam hex M h).eq_of_src _ _

/-! ### `F_i`: the downward dot as a difference of central elements -/

section Flocal

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

/-- `e_1(Y')`, `Y' = Y \ {ξ}` the `(i+1)`-st block of `ν`, as an element of `R^{L(ν)}`. -/
noncomputable def eY' : Rinv k m (L ν) :=
  Rinv.mk (esymmOn (hs.Yb.erase hs.q) 1) (hs.esymmOn_Yb_erase_mem 1)

omit [IsDomain k] in
/-- On `F_i(ν)`, multiplication by `ξ = e_1(Y) - e_1(Y \ {ξ})`. -/
lemma dotFShift_add_rmul :
    dotFShift hs + rmul (Fp k i μ ν) (eY' hs) = lmul (Fp k i μ ν) (Rinv.esymm (L μ) hs.q 1) := by
  apply GrBimod.hom_ext_apply
  intro x
  apply ringBimod.ext (h₁ := (Set.inter_subset_left : L μ ∩ L ν ⊆ L μ))
    (h₂ := (Set.inter_subset_right : L μ ∩ L ν ⊆ L ν))
  have hpoly : (MvPolynomial.X hs.q : MvPolynomial (Fin m) k) + esymmOn (hs.Yb.erase hs.q) 1 =
      esymmOn hs.Yb 1 := by
    rw [← Finset.insert_erase hs.q_mem_Yb, show (1 : ℕ) = 0 + 1 from rfl,
      esymmOn_insert (Finset.notMem_erase hs.q hs.Yb), esymmOn_zero, Finset.insert_erase hs.q_mem_Yb]
    ring
  exact (add_mul _ _ _).symm.trans (congrArg (· * _) hpoly)

omit [IsDomain k] in
/-- The global form: on `F_i N`, `N` of weight `ν`, any `f` acting on the piece `μ` as the
multiplication by `ξ` satisfies `f + F_i(λ_{e_1(Y')}) = λ_{e_1(Y)}`. -/
lemma add_lamp_of_piece (N : AA k n m ⟶ RR k m) (hN : wtZ k m (ofComp ν) N)
    (f : Fbimod k m i ≫ N ⟶ Fbimod k m i ≫ N)
    (hf : pieceMap f μ ≫ (FpieceIso hs N).hom = (FpieceIso hs N).hom ≫ (dotFShift hs ▷ piece N ν)) :
    f + Fbimod k m i ◁ lamp (eY' hs) N = lamp (Rinv.esymm (L μ) hs.q 1) (Fbimod k m i ≫ N) := by
  apply hom_ext_piece
  intro μ'
  by_cases hμ : μ' = μ
  · subst hμ
    rw [← cancel_mono (FpieceIso hs N).hom, pieceMap_add, Preadditive.add_comp, hf]
    erw [FpieceIso_naturality hs (lamp (eY' hs) N)]
    rw [pieceMap_lamp, pieceMap_lamp, lmul_naturality, ← Preadditive.comp_add]
    congr 1
    change dotFShift hs ▷ piece N ν + Fp k i μ' ν ◁ lmul (piece N ν) (eY' hs) =
      lmul (Fp k i μ' ν ≫ piece N ν) (Rinv.esymm (L μ') hs.q 1)
    rw [GrAlg.whiskerLeft_lmul, GrAlg.lmul_comp, ← PreadditiveBicategory.add_whiskerRight,
      dotFShift_add_rmul]
  · have hz : Limits.IsZero (piece (Fbimod k m i ≫ N) μ') := by
      refine wtZ.F hN i μ' fun he => hμ (ofComp_injective ?_)
      rw [he, (stepRel_iff_ofComp (i := i)).1 hs, add_sub_cancel_right]
    exact hz.eq_of_src _ _

end Flocal

/-- Every natural endomorphism of `F_i` on weight `ν` commutes with the downward dot. -/
lemma comm_dot_F {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)
    (ψ : WtFamily (D τ) (ofComp ν) (.F i) (.F i)) (hψ : ψ.IsNatural) (M : Vcat k n m)
    (h : (D τ).wt (ofComp ν) M) :
    ψ M h ≫ downDot τ i M = downDot τ i M ≫ ψ M h := by
  have e : downDot τ i M = ObjectProperty.homMk (lamp (Rinv.esymm (L μ) hs.q 1)
      (Fbimod k m i ≫ M.obj)) - ((D τ).F i).map (lampV (eY' hs) M) := by
    apply ObjectProperty.hom_ext
    rw [Vcat_sub_hom]
    exact eq_sub_of_add_eq (add_lamp_of_piece hs M.obj h _ (downDot_piece τ hs M))
  rw [e]
  refine comm_sub _ _ _ ?_ (hψ M M h h (lampV (eY' hs) M))
  apply ObjectProperty.hom_ext
  exact (lamp_naturality _ (ψ M h).hom).symm

/-- The downward dot is a diagram (for any central system). -/
theorem diag_downDot' (Z : CentralSystem (D τ)) (i : Fin n) (lam : Wt n) :
    Diag (D τ) pairing Z lam (.F i) (.F i) (fun M _ => downDot τ i M) := by
  have hU : ∀ M, (D τ).wt lam M → (D τ).wt (lam - α i) (((Word.F i).functor (D τ)).obj M) :=
    fun M h => D_hF τ i lam M h
  have d1 := (Diag.leftUnit_inv (pairing := pairing) (Z := Z) lam (.F i)).comp
    ((Diag.cup (lam - α i) i).whiskerRight (.F i) hU)
  have d2 := (d1.comp (Diag.assoc_hom lam (.F i) (.E i) (.F i))).comp
    (((Diag.dot (lam - α i) i).whiskerRight (.F i) hU).whiskerLeft (.F i))
  have d := (d2.comp ((Diag.cap lam i).whiskerLeft (.F i))).comp (Diag.rightUnit_hom lam (.F i))
  exact LocalFullness.diag_of_eq d (fun M hM => by simp [downDot])

/-! ### `F_i`: uniqueness of the coefficients -/

section Findep

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

/-- Uniqueness of the coefficients of `1, ξ, …, ξ^{b-1}` on `F_i(ν){t} ⊗ P → F_i(ν){t} ⊗ P'`. -/
lemma F_local_indep' {C : GrAlg k} {P P' : Rinv k m (L ν) ⟶ C}
    (β β' : Fin (μ.1 i.castSucc + 1) → (P ⟶ P'))
    (h : ∑ r : Fin (μ.1 i.castSucc + 1), endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ β r) =
      ∑ r : Fin (μ.1 i.castSucc + 1), endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ β' r)) :
    β = β' := by
  funext r
  apply GrBimod.hom_ext_apply
  intro y
  have key : ∀ (r : ℕ) (γ : P ⟶ P'),
      (endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ γ)).toLin
        (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) y) =
      tmul (M := CatSW.Bim k ν μ) (N := P') (KLLocal.zF hs r) (γ.toLin y) := by
    intro r γ
    rw [GrAlg.comp₂_toLin, LinearMap.comp_apply]
    refine (congrArg (Fp k i μ ν ◁ γ).toLin
      (endPow_whiskerRight_toLin_tmul (dotFShift hs) P r _ _)).trans ?_
    change tmul (M := Fp k i μ ν) (N := P')
      ((KLLocal.dotF (k := k) hs).toLin^[r] (KLLocal.zF hs 0)) (γ.toLin y) = _
    rw [dotF_iterate_zF_zero]
    rfl
  have e := congrArg (fun f => f.toLin (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) y)) h
  simp only [sum₂_toLin, LinearMap.sum_apply, key] at e
  have e' := KLLocal.F_tensor_unique hs P' (fun r => (β r).toLin y) (fun r => (β' r).toLin y) e
  exact congrFun e' r

lemma F_piece_sum' {M M' : Vcat k n m} (β : Fin (μ.1 i.castSucc + 1) → (M ⟶ M')) :
    pieceMap (∑ r : Fin (μ.1 i.castSucc + 1),
        endPow (downDot τ i M) r ≫ ((D τ).F i).map (β r)).hom μ ≫ (FpieceIso hs M'.obj).hom =
      (FpieceIso hs M.obj).hom ≫ ∑ r : Fin (μ.1 i.castSucc + 1),
        endPow (dotFShift hs ▷ piece M.obj ν) r ≫ (Fp k i μ ν ◁ pieceMap (β r).hom ν) := by
  rw [Vcat_sum_hom, pieceMap_sum]
  refine (Preadditive.sum_comp _ _ _).trans ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, pieceMap_comp]
  refine (Category.assoc _ _ _).trans ?_
  erw [FpieceIso_naturality hs (β r).hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (F_piece_pow τ hs M r)).trans ?_
  exact Category.assoc _ _ _

include hs in
lemma F_global_indep' {N N' : Vcat k n m} (hN : wtZ k m (ofComp ν) N.obj)
    (β β' : Fin (μ.1 i.castSucc + 1) → (N ⟶ N'))
    (h : ∑ r : Fin (μ.1 i.castSucc + 1), endPow (downDot τ i N) r ≫ ((D τ).F i).map (β r) =
      ∑ r : Fin (μ.1 i.castSucc + 1), endPow (downDot τ i N) r ≫ ((D τ).F i).map (β' r)) :
    β = β' := by
  have hloc := F_local_indep' hs (fun r => pieceMap (β r).hom ν)
    (fun r => pieceMap (β' r).hom ν) (by
      rw [← cancel_epi (FpieceIso hs N.obj).hom, ← F_piece_sum' τ hs, ← F_piece_sum' τ hs, h])
  funext r
  apply ObjectProperty.hom_ext
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = ν
  · subst hν; exact congrFun hloc r
  · exact (hN ν' fun he => hν (ofComp_injective he)).eq_of_src _ _

end Findep

/-! ### `F_i`: existence of the coefficients at `R_ν` -/

section Fexist

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

omit [IsDomain k] in
lemma dotF_iterate_zF (s t : ℕ) :
    (KLLocal.dotF (k := k) hs).toLin^[s] (KLLocal.zF hs t) = KLLocal.zF hs (t + s) := by
  apply ringBimod.ext
  rw [val_dotF_iterate]
  simp [KLLocal.zF, pow_add, mul_comm]

/-- **Local existence** for `F_i(ν){t} ⊗ P`, `P` cyclic as a right module. -/
lemma exists_expansionF_local {C : GrAlg k} (P : Rinv k m (L ν) ⟶ C) (e : P)
    (he : ∀ y : P, ∃ c : C, y = P.ract c e) (g : Fp k i μ ν ≫ P ⟶ Fp k i μ ν ≫ P)
    (hg : g ≫ dotFShift hs ▷ P = dotFShift hs ▷ P ≫ g) :
    ∃ c : Fin (μ.1 i.castSucc + 1) → C, g = ∑ t : Fin (μ.1 i.castSucc + 1),
      endPow (dotFShift hs ▷ P) t ≫ (Fp k i μ ν ◁ rmul P (c t)) := by
  have hex : ∀ w : (Fp k i μ ν ≫ P).carrier, ∃ y : Fin (μ.1 i.castSucc + 1) → P,
      w = ∑ r : Fin (μ.1 i.castSucc + 1), tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs r) (y r) :=
    fun w => KLLocal.F_tensor_exists hs P w
  obtain ⟨y, hy⟩ := hex (g.toLin (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) e))
  choose c hc using fun t => he (y t)
  refine ⟨c, ?_⟩
  have hpow : ∀ (s : ℕ) (t : ℕ) (y : P), (endPow (dotFShift hs ▷ P) s).toLin
      (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs t) y) =
      tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs (t + s)) y := by
    intro s t y
    refine (endPow_whiskerRight_toLin_tmul (dotFShift hs) P s _ _).trans ?_
    change tmul (M := Fp k i μ ν) (N := P)
      ((KLLocal.dotF (k := k) hs).toLin^[s] (KLLocal.zF hs t)) y = _
    rw [dotF_iterate_zF]
  have hgpow : ∀ s : ℕ, g ≫ endPow (dotFShift hs ▷ P) s = endPow (dotFShift hs ▷ P) s ≫ g :=
    fun s => endPow_comm hg s
  apply GrBimod.hom_ext_apply
  intro w
  obtain ⟨y', rfl⟩ := hex w
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨c', hc'⟩ := he (y' s)
  rw [hc']
  have hw : tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs s) (P.ract c' e) =
      (Fp k i μ ν ≫ P).ract c' ((endPow (dotFShift hs ▷ P) s).toLin
        (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) e)) := by
    rw [hpow, zero_add]; rfl
  conv_lhs => rw [hw, g.map_ract]
  have := congrArg (fun f => f.toLin (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) e))
    (hgpow s)
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply] at this
  rw [← this, hy, map_sum, map_sum, sum₂_toLin, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hpow, GrAlg.comp₂_toLin, LinearMap.comp_apply, hpow, hc t]
  change tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs (t + s)) (P.ract c' (P.ract (c t) e)) =
    tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs (s + t)) (P.ract (c t) (P.ract c' e))
  rw [← ract_mul_apply, ← ract_mul_apply, mul_comm, add_comm]

omit [IsDomain k] in
lemma pieceMap_rmul' (M : AA k n m ⟶ RR k m) (j : WeakComp n m) (b : RR k m) :
    pieceMap (rmul M b) j = rmul (piece M j) b :=
  pieceMap_rmul M j b

include hs in
/-- **Existence at `R_ν`** for `F_i`. -/
lemma exists_expansionF_Rmu (g : ((D τ).F i).obj ⟨Rmu k ν, PV_Rmu ν⟩ ⟶
      ((D τ).F i).obj ⟨Rmu k ν, PV_Rmu ν⟩)
    (hg : g ≫ downDot τ i ⟨Rmu k ν, PV_Rmu ν⟩ = downDot τ i ⟨Rmu k ν, PV_Rmu ν⟩ ≫ g) :
    ∃ r : Fin (μ.1 i.castSucc + 1) → RR k m,
      g = ∑ t : Fin (μ.1 i.castSucc + 1), endPow (downDot τ i ⟨Rmu k ν, PV_Rmu ν⟩) t ≫
        ((D τ).F i).map (ObjectProperty.homMk (rmul (Rmu k ν) (r t))) := by
  let X₀ : Vcat k n m := ⟨Rmu k ν, PV_Rmu ν⟩
  have hx := downDot_piece τ hs X₀
  let P := piece (Rmu k ν) ν
  let g' := (FpieceIso hs (Rmu k ν)).inv ≫ pieceMap g.hom μ ≫ (FpieceIso hs (Rmu k ν)).hom
  have h2 : pieceMap g.hom μ ≫ pieceMap (downDot τ i X₀).hom μ =
      pieceMap (downDot τ i X₀).hom μ ≫ pieceMap g.hom μ := by
    rw [← pieceMap_comp, ← pieceMap_comp, ← ObjectProperty.FullSubcategory.comp_hom,
      ← ObjectProperty.FullSubcategory.comp_hom, hg]
  have hg' : g' ≫ GrBimod.whiskerRight P (dotFShift hs) =
      GrBimod.whiskerRight P (dotFShift hs) ≫ g' :=
    conj_comm (FpieceIso hs (Rmu k ν)) _ _ _ hx h2
  let e : P := pieceProj (Rmu k ν) ν (1 : Rinv k m (L ν ∩ ∅))
  have he : ∀ y : P, ∃ c : RR k m, y = P.ract c e := by
    intro y
    refine ⟨Rinv.mk (Rinv.toPoly (J := L ν ∩ ∅) (pieceVal y)) (by simp), ?_⟩
    refine (pieceProj_pieceVal y).symm.trans
      (Eq.trans ?_ (pieceProj_ract (M := Rmu k ν) (i := ν) _ _))
    congr 1
    apply Rinv.ext
    change Rinv.toPoly (J := L ν ∩ ∅) (pieceVal y) = Rinv.toPoly (J := L ν ∩ ∅) (pieceVal y) * 1
    rw [mul_one]
  obtain ⟨r, hr⟩ := exists_expansionF_local hs P e he
    ((FpieceIso hs (Rmu k ν)).inv ≫ pieceMap g.hom μ ≫ (FpieceIso hs (Rmu k ν)).hom) hg'
  refine ⟨r, ?_⟩
  apply ObjectProperty.hom_ext
  apply hom_ext_piece
  intro μ'
  by_cases hμ : μ' = μ
  · subst hμ
    have hsum := F_piece_sum' τ hs (M := X₀) (M' := X₀)
      (fun t => ObjectProperty.homMk (rmul (Rmu k ν) (r t)))
    refine conj_eq (FpieceIso hs (Rmu k ν)) _ _ _ hr
      (hsum.trans (congrArg _ (Finset.sum_congr rfl fun t _ => ?_)))
    exact congrArg (fun f => endPow (dotFShift hs ▷ P) t ≫ Fp k i μ' ν ◁ f)
      (pieceMap_rmul' (Rmu k ν) ν (r t))
  · have hz : Limits.IsZero (piece (Fbimod k m i ≫ Rmu k ν) μ') := by
      refine wtZ.F (wtZ_Rmu ν) i μ' fun he => hμ (ofComp_injective ?_)
      rw [he, (stepRel_iff_ofComp (i := i)).1 hs, add_sub_cancel_right]
    exact hz.eq_of_src _ _

end Fexist

/-- `F_i M` vanishes for `M` of weight `lam` unless `lam = ν` and `ν = μ + α_i` for weak
compositions `μ`, `ν`. -/
lemma isZero_F_of_not (i : Fin n) (lam : Wt n)
    (hno : ¬ ∃ μ ν : WeakComp n m, ofComp ν = lam ∧ StepRel i μ ν) (M : Vcat k n m)
    (h : (D τ).wt lam M) : Limits.IsZero (((D τ).F i).obj M) := by
  by_cases hl : ∃ ν : WeakComp n m, ofComp ν = lam
  · obtain ⟨ν, rfl⟩ := hl
    refine D_hzero τ (ofComp ν - α i) ?_ _ (D_hF τ i _ M h)
    rintro ⟨μ, hμ⟩
    exact hno ⟨μ, ν, rfl, (stepRel_iff_ofComp (i := i)).2 (by rw [hμ, sub_add_cancel])⟩
  · exact Functor.map_isZero _ (D_hzero τ lam (fun ⟨μ, hμ⟩ => hl ⟨μ, hμ⟩) M h)

/-- **`hFF` for `𝒱_{m,n}`**: every `𝓑`-linear family `F_i ⇒ F_i` is a diagram:
`ψ = ∑_{t < ν_i} x_F^t ∘ F_i(λ_{p_t})`, `x_F` the downward dot. -/
theorem diag_of_linFamily_FF (i : Fin n) (lam : Wt n) :
    ∀ ψ ∈ LinFamily (Set.range (Φ τ).obj) lam (.F i) (.F i),
      Diag (D τ) pairing (Zsys τ) lam _ _ ψ := by
  intro ψ hψ
  by_cases hex : ∃ μ ν : WeakComp n m, ofComp ν = lam ∧ StepRel i μ ν
  · obtain ⟨μ, ν, rfl, hs⟩ := hex
    let X₀ : Vcat k n m := ⟨Rmu k ν, PV_Rmu ν⟩
    have hX₀ : (D τ).wt (ofComp ν) X₀ := wtZ_Rmu ν
    refine SecondAdjunction.diag_of_basis (U := .F i) (hbase τ _)
      (fun M _ => downDot τ i M) (diag_downDot' τ _ i _) (diag_downDot' τ _ i _)
      (μ.1 i.castSucc + 1) ?_ X₀ hX₀ ?_ ψ hψ ?_
    · intro M M' h γ γ' hγ
      exact F_global_indep' τ hs h γ γ' hγ
    · intro M h
      obtain ⟨B, hB, ι, π, -, -, hιπ⟩ := exists_isGradedSummand_Rmu_comp M.property h
      exact ⟨(Φ τ).obj ⟨B, hB⟩, ⟨_, rfl⟩, ObjectProperty.homMk ι, ObjectProperty.homMk π,
        ObjectProperty.hom_ext _ hιπ⟩
    · obtain ⟨r, hr⟩ := exists_expansionF_Rmu τ hs (ψ X₀ hX₀) (comm_dot_F τ hs ψ hψ.1 X₀ hX₀)
      exact ⟨fun t => ObjectProperty.homMk (rmul (Rmu k ν) (r t)), hr⟩
  · exact LocalFullness.diag_of_forall_zero ψ fun M h =>
      (isZero_F_of_not τ i lam hex M h).eq_of_src _ _

end Vmn

end CatSW
