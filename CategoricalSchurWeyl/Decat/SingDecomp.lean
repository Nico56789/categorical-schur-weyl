/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingBase

/-!
# Decomposing `R^I` over a smaller invariant ring, and `[B_s] [ext_J M] = (v + v⁻¹) [ext_J M]`

If `R^I` is a free `R^H`-module with a homogeneous basis `(b_r)_r`, `deg b_r = 2 d_r` (paper's
grading, `deg x_i = 2`), then for `I ⊆ J`, `I ⊆ K` with `H = J ∩ K`,
`R^I ≅ ⨁_r R^{J ∩ K}{-2 d_r}` as graded `(R^J, R^K)`-bimodules (`homBasisIso`; the shift is
negative in the convention `(M{t})_j = M_{j+t}`: the generator `b_r` sits in degree `2 d_r`).
Combined with `R^{J∩I} ⊗_{R^I} R^{I∩K} ≅ R^I` (`stepCompInclIso`) this gives, on split
Grothendieck groups (`stepK_comp_eq_sum`):

  `[R^{J∩I} ⊗_{R^I} R^{I∩K} ⊗_{R^K} -] = (∑_r v^{-2 d_r}) [R^{J∩K} ⊗_{R^K} -]`.

The bases come from `Soergel/Freeness.lean` (`SinglesOut.exists_sum`, `SinglesOut.sum_eq_zero`:
`1, ξ, …, ξ^{b-1}`), which need `k` to be a domain.

**Lemma 7.4, item (4)** (`Bs_mul_extK`): for `s ∈ J`, `R ≅ R^s ⊕ R^s{-2}` as
`(R^s, R^J)`-bimodules (`RsDecompIso`), hence
`(R ⊗_{R^s} R){1} ⊗_R (R ⊗_{R^J} M) ≅ (R ⊗_{R^J} M){1} ⊕ (R ⊗_{R^J} M){-1}` and
`[B_s{1}] · [ext_J](x) = (v + v⁻¹) [ext_J](x)` in `[𝓑]`.  With `ch[B_s{1}] = H_s + v` this is
the paper's `H_s ch_J[M] = v⁻¹ ch_J[M]`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Bicategory MvPolynomial

namespace CatSW

namespace Vmn

universe u

open GrBimod HomGrading

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Homogeneous bases -/

variable (k) in
/-- `R^I` is a free `R^H`-module with a basis `(b_r)_{r ∈ ι}` of invariant polynomials,
`b_r` homogeneous of (polynomial) degree `d_r` (i.e. of degree `2 d_r` in the paper's grading). -/
def HasHomBasis (I H : Set (Fin (m - 1))) (ι : Type) [Fintype ι] (d : ι → ℕ) : Prop :=
  ∃ b : ι → MvPolynomial (Fin m) k, (∀ r, b r ∈ invariants k m I) ∧
    (∀ r, (b r).IsHomogeneous (d r)) ∧
    (∀ f ∈ invariants k m I, ∃ a : ι → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m H) ∧ f = ∑ r, a r * b r) ∧
    (∀ a : ι → MvPolynomial (Fin m) k, (∀ r, a r ∈ invariants k m H) →
      ∑ r, a r * b r = 0 → ∀ r, a r = 0)

/-- If `J'` singles out `q` from `J` and the `J`-block of `q` has `b` elements, then
`1, x_q, …, x_q^{b-1}` is a homogeneous basis of `R^{J'}` over `R^J` (`Soergel/Freeness.lean`). -/
lemma hasHomBasis_of_singlesOut [IsDomain k] {J J' : Set (Fin (m - 1))} {q : Fin m}
    (h : SinglesOut J J' q) {b : ℕ} (hb : (blockOf J q).card = b) :
    HasHomBasis k J' J (Fin b) (fun r => (r : ℕ)) :=
  ⟨fun r => X q ^ (r : ℕ), fun _ => pow_mem (h.X_mem k) _, fun _ => isHomogeneous_X_pow q _,
    h.exists_sum hb, h.sum_eq_zero hb⟩

/-! ### `R^{J∩I} ⊗_{R^I} R^{I∩K} ≅ R^I` -/

section Decomp

variable {I J K : Set (Fin (m - 1))}

/-- `R^{J∩I} ⊗_{R^I} R^{I∩K} ≅ R^I` as `(R^J, R^K)`-bimodules, for `I ⊆ J`, `I ⊆ K`
(degree `0`). -/
noncomputable def stepCompInclIso (hIJ : I ⊆ J) (hIK : I ⊆ K) :
    stepBimod k m J I ≫ stepBimod k m I K ≅
      GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (Rinv.incl hIK) :=
  GrBimod.tensorIso (inclBimodIso Set.inter_subset_left Set.inter_subset_right hIJ (subset_refl I)
      (Set.inter_eq_right.2 hIJ)) (Iso.refl (stepBimod k m I K)) ≪≫
    GrBimod.tensorOfAlgHomsLeftIso (Rinv.incl hIJ) (stepBimod k m I K) ≪≫
    inclBimodIso (Set.inter_subset_left.trans hIJ) Set.inter_subset_right hIJ hIK
      (Set.inter_eq_left.2 hIK)

lemma stepCompInclIso_hom_isHomogeneous (hIJ : I ⊆ J) (hIK : I ⊆ K) :
    (stepCompInclIso (k := k) hIJ hIK).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrBimod.tensorIso_hom_isHomogeneous (inclBimodIso_hom_isHomogeneous _ _ _ _ _)
      (GrBimod.Hom.isHomogeneous_id _))
    (GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.tensorOfAlgHomsLeftIso_hom_isHomogeneous _ _)
      (inclBimodIso_hom_isHomogeneous _ _ _ _ _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- The summands `R^{J∩K}{-2 d_r}`. -/
noncomputable abbrev basisSummands (J K : Set (Fin (m - 1))) (d : ι → ℕ) :
    ι → (Rinv k m J ⟶ Rinv k m K) :=
  fun r => (stepBimod k m J K).shift (-(2 * (d r : ℤ)))

omit [Fintype ι] [DecidableEq ι] in
lemma isSingSoergel_basisSummands (J K : Set (Fin (m - 1))) (d : ι → ℕ) (r : ι) :
    IsSingSoergel k m J K (basisSummands (k := k) J K d r) :=
  (isSingSoergel_stepBimod J K).shift _

/-- The map `⨁_r R^{J∩K}{-2 d_r} → R^I`, `(a_r)_r ↦ ∑_r a_r b_r`. -/
noncomputable def basisMap (hsub : I ⊆ J ∩ K) (hIJ : I ⊆ J) (hIK : I ⊆ K) (b : ι → Rinv k m I) :
    (directSum (basisSummands (k := k) J K d)) →ₗ[k]
      GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (Rinv.incl hIK) :=
  (∑ r, LinearMap.mulRight k (b r) ∘ₗ (Rinv.incl hsub).toAlgHom.toLinearMap ∘ₗ
    LinearMap.proj (R := k) (φ := fun _ : ι => Rinv k m (J ∩ K)) r :
      (∀ _ : ι, Rinv k m (J ∩ K)) →ₗ[k] Rinv k m I)

lemma basisMap_apply (hsub : I ⊆ J ∩ K) (hIJ : I ⊆ J) (hIK : I ⊆ K) (b : ι → Rinv k m I)
    (x : directSum (basisSummands (k := k) J K d)) :
    basisMap hsub hIJ hIK b x = ∑ r, Rinv.incl hsub (x r) * b r := by
  unfold basisMap
  exact (LinearMap.sum_apply (M₂ := Rinv k m I) Finset.univ _ (show ∀ _ : ι, Rinv k m (J ∩ K) from x)).trans rfl

section Iso

variable (hsub : I ⊆ J ∩ K) (hIJ : I ⊆ J) (hIK : I ⊆ K) (b : ι → Rinv k m I)

lemma basisMap_injective
    (hind : ∀ a : ι → MvPolynomial (Fin m) k, (∀ r, a r ∈ invariants k m (J ∩ K)) →
      ∑ r, a r * (b r : MvPolynomial (Fin m) k) = 0 → ∀ r, a r = 0) :
    Function.Injective (basisMap (d := d) hsub hIJ hIK b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [basisMap_apply] at hx
  let xs : ι → Rinv k m (J ∩ K) := fun r => x r
  have h := congrArg Rinv.toPoly hx
  simp only [Rinv.coe_sum, Rinv.coe_mul] at h
  have h0 := hind (fun r => (xs r : MvPolynomial (Fin m) k)) (fun r => Rinv.coe_mem (xs r)) h
  funext r
  exact Rinv.ext (h0 r)

lemma basisMap_surjective
    (hspan : ∀ f ∈ invariants k m I, ∃ a : ι → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (J ∩ K)) ∧ f = ∑ r, a r * (b r : MvPolynomial (Fin m) k)) :
    Function.Surjective (basisMap (d := d) hsub hIJ hIK b) := by
  intro y
  let y' : Rinv k m I := y
  obtain ⟨a, ha, hy⟩ := hspan (y' : MvPolynomial (Fin m) k) (Rinv.coe_mem y')
  let x : directSum (basisSummands (k := k) J K d) :=
    fun r => (Rinv.mk (a r) (ha r) : Rinv k m (J ∩ K))
  refine ⟨x, ?_⟩
  rw [basisMap_apply]
  apply Rinv.ext
  simp only [Rinv.coe_sum, Rinv.coe_mul]
  exact hy.symm

lemma coe_incl_directSum_ract (c : Rinv k m K) (x : directSum (basisSummands (k := k) J K d))
    (r : ι) :
    ((Rinv.incl hsub ((directSum (basisSummands (k := k) J K d)).ract c x r) : Rinv k m I) :
      MvPolynomial (Fin m) k) =
      ((Rinv.incl hsub (x r) : Rinv k m I) : MvPolynomial (Fin m) k) * c := by
  have h := congrArg (Rinv.toPoly (k := k) (m := m) (J := J ∩ K))
    (stepBimod_ract_apply J K c (x r))
  exact h.trans (Rinv.coe_mul (J := J ∩ K) _ _)

lemma basisMap_isBimodMap :
    IsBimodMap _ _ (basisMap (d := d) hsub hIJ hIK b) := by
  constructor
  · intro a x
    rw [basisMap_apply, basisMap_apply, ofAlgHoms_lact_apply]
    apply Rinv.ext
    simp only [Rinv.coe_sum, Rinv.coe_mul, Rinv.coe_incl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc]
    rfl
  · intro c x
    rw [basisMap_apply, basisMap_apply, ofAlgHoms_ract_apply]
    apply Rinv.ext
    simp only [Rinv.coe_sum, Rinv.coe_mul, Rinv.coe_incl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coe_incl_directSum_ract, mul_right_comm]

lemma basisMap_deg (hb : ∀ r, (b r : MvPolynomial (Fin m) k).IsHomogeneous (d r)) :
    IsHomogeneousOfDegree _ _ (basisMap (d := d) hsub hIJ hIK b) 0 := by
  intro i x hx
  rw [basisMap_apply, add_zero]
  refine Submodule.sum_mem _ fun r _ => ?_
  let xs : ι → Rinv k m (J ∩ K) := fun r => x r
  have h1 : (xs r : MvPolynomial (Fin m) k) ∈ polyDeg k m (i + -(2 * (d r : ℤ))) :=
    (mem_directSum_deg _).1 hx r
  have h2 : (b r : MvPolynomial (Fin m) k) ∈ polyDeg k m (2 * (d r : ℤ)) :=
    mem_polyDeg_two_mul.2 (hb r)
  have h3 := IsWeightedHomogeneous.mul h1 h2
  rw [neg_add_cancel_right] at h3
  show ((Rinv.incl hsub (xs r) * b r : Rinv k m I) : MvPolynomial (Fin m) k) ∈ polyDeg k m i
  rw [Rinv.coe_mul, Rinv.coe_incl]
  exact h3

/-- **`R^I ≅ ⨁_r R^{J∩K}{-2 d_r}`** as graded `(R^J, R^K)`-bimodules (degree `0`), given a
homogeneous basis `(b_r)` of `R^I` over `R^{J∩K}` with `b_r` of polynomial degree `d_r`. -/
noncomputable def homBasisIso (hb : ∀ r, (b r : MvPolynomial (Fin m) k).IsHomogeneous (d r))
    (hspan : ∀ f ∈ invariants k m I, ∃ a : ι → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (J ∩ K)) ∧ f = ∑ r, a r * (b r : MvPolynomial (Fin m) k))
    (hind : ∀ a : ι → MvPolynomial (Fin m) k, (∀ r, a r ∈ invariants k m (J ∩ K)) →
      ∑ r, a r * (b r : MvPolynomial (Fin m) k) = 0 → ∀ r, a r = 0) :
    GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (Rinv.incl hIK) ≅
      directSum (basisSummands (k := k) J K d) :=
  (GrBimod.isoOfLinearEquiv (LinearEquiv.ofBijective (basisMap (d := d) hsub hIJ hIK b)
    ⟨basisMap_injective hsub hIJ hIK b hind, basisMap_surjective hsub hIJ hIK b hspan⟩)
    (basisMap_isBimodMap hsub hIJ hIK b) 0 (basisMap_deg hsub hIJ hIK b hb)).symm

lemma homBasisIso_hom_isHomogeneous (hb) (hspan) (hind) :
    (homBasisIso (d := d) hsub hIJ hIK b hb hspan hind).hom.IsHomogeneous 0 := by
  have := GrBimod.isoOfLinearEquiv_inv_isHomogeneous (LinearEquiv.ofBijective
    (basisMap (d := d) hsub hIJ hIK b)
    ⟨basisMap_injective hsub hIJ hIK b hind, basisMap_surjective hsub hIJ hIK b hspan⟩)
    (basisMap_isBimodMap hsub hIJ hIK b) 0 (basisMap_deg hsub hIJ hIK b hb)
  rwa [neg_zero] at this

end Iso

/-- **Decomposition**: for `I ⊆ J`, `I ⊆ K` and a homogeneous basis of `R^I` over `R^{J∩K}`
(degrees `d_r`), `R^{J∩I} ⊗_{R^I} R^{I∩K} ≅ ⨁_r R^{J∩K}{-2 d_r}` as graded
`(R^J, R^K)`-bimodules, in degree `0`. -/
theorem exists_stepComp_iso (hIJ : I ⊆ J) (hIK : I ⊆ K) (hB : HasHomBasis k I (J ∩ K) ι d) :
    ∃ e : stepBimod k m J I ≫ stepBimod k m I K ≅ directSum (basisSummands (k := k) J K d),
      e.hom.IsHomogeneous 0 := by
  obtain ⟨b, hbI, hb, hspan, hind⟩ := hB
  let b' : ι → Rinv k m I := fun r => Rinv.mk (b r) (hbI r)
  have hsub : I ⊆ J ∩ K := Set.subset_inter hIJ hIK
  exact ⟨stepCompInclIso hIJ hIK ≪≫ homBasisIso (d := d) hsub hIJ hIK b' hb hspan hind,
    GrBimod.Iso.trans_hom_isHomogeneous₀ (stepCompInclIso_hom_isHomogeneous hIJ hIK)
      (homBasisIso_hom_isHomogeneous hsub hIJ hIK b' hb hspan hind)⟩

/-- **On split Grothendieck groups**: for `I ⊆ J`, `I ⊆ K` and a homogeneous basis of `R^I` over
`R^{J∩K}` with degrees `d_r`,
`[R^{J∩I} ⊗_{R^I} -] ∘ [R^{I∩K} ⊗_{R^K} -] = (∑_r v^{-2 d_r}) [R^{J∩K} ⊗_{R^K} -]`. -/
theorem stepK_comp_eq_sum (hIJ : I ⊆ J) (hIK : I ⊆ K) (hB : HasHomBasis k I (J ∩ K) ι d) :
    (stepK k m J I).comp (stepK k m I K) =
      (∑ r, (LaurentPolynomial.T (-(2 * (d r : ℤ))) : LaurentPolynomial ℤ)) • stepK k m J K := by
  obtain ⟨e, he⟩ := exists_stepComp_iso hIJ hIK hB
  rw [stepK, stepK, ← K0.leftK_comp, K0.leftK_congr _
    (IsSingSoergel.directSum (isSingSoergel_basisSummands J K d)) e he, K0.leftK_directSum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact K0.leftK_shift (isSingSoergel_stepBimod J K) _

end Decomp


/-! ### `R ≅ R^s ⊕ R^s{-2}` and `[B_s{1}] [ext_J M] = (v + v⁻¹) [ext_J M]` (Lemma 7.4) -/

section Bs

/-- The `{s}`-blocks: `[s, s+1]` (positions `s`, `s+1` of `Fin m`, i.e. the paper's
`x_{s+1}, x_{s+2}`). -/
lemma isBlock_singleton (s : Fin (m - 1)) :
    IsBlock ({s} : Set (Fin (m - 1))) ⟨s, by omega⟩ ⟨s + 1, by omega⟩ where
  le := by rw [Fin.le_iff_val_le_val]; simp
  inner j h1 h2 := by
    simp only at h1 h2
    exact Set.mem_singleton_iff.2 (Fin.ext (by omega))
  left j h := by
    simp only at h
    intro hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    omega
  right j h := by
    simp only at h
    intro hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    omega

variable [IsDomain k]

/-- `1, x` (with `x = x_{s+2}` in the paper's numbering) is a homogeneous basis of `R` over `R^s`,
written over `R^{{s} ∩ J} = R^s` for `s ∈ J`. -/
lemma hasHomBasis_Rs {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    HasHomBasis k ∅ ({s} ∩ J) (Fin 2) (fun r => (r : ℕ)) := by
  have hB := isBlock_singleton (m := m) s
  have h := hB.singlesOut_last
  have hcard : (blockOf ({s} : Set (Fin (m - 1))) ⟨s + 1, by omega⟩).card = 2 := by
    rw [hB.card_blockOf hB.le le_rfl]
    simp only
    omega
  have h2 := hasHomBasis_of_singlesOut (k := k) h hcard
  have e1 : ({s} : Set (Fin (m - 1))) \ {j | (j : ℕ) + 1 = s + 1} = ∅ := by
    ext j
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    rintro rfl
    rfl
  have e2 : ({s} : Set (Fin (m - 1))) ∩ J = {s} := Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hs)
  rw [e1] at h2
  rw [e2]
  exact h2

/-- **`R ≅ R^s ⊕ R^s{-2}` as `(R^s, R^J)`-bimodules** (`s ∈ J`), in the form
`R^{{s}∩∅} ⊗_R R^{∅∩J} ≅ R^{{s}∩J} ⊕ R^{{s}∩J}{-2}` (degree `0`).  The shift is `-2`: the second
summand is generated by `x` in degree `2`, and `(M{-2})_2 = M_0`. -/
theorem exists_Rs_iso {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    ∃ e : stepBimod k m {s} ∅ ≫ stepBimod k m ∅ J ≅
        directSum (basisSummands (k := k) {s} J (fun r : Fin 2 => (r : ℕ))),
      e.hom.IsHomogeneous 0 :=
  exists_stepComp_iso (Set.empty_subset _) (Set.empty_subset _) (hasHomBasis_Rs hs)

/-- `[R^s ⊗_R -] ∘ [R ⊗_{R^J} -] = (1 + v⁻²) [R^s ⊗_{R^J} -]` for `s ∈ J`. -/
lemma stepK_s_comp_extK {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    (stepK k m {s} ∅).comp (stepK k m ∅ J) =
      (1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) • stepK k m {s} J := by
  rw [stepK_comp_eq_sum (Set.empty_subset _) (Set.empty_subset _) (hasHomBasis_Rs hs),
    Fin.sum_univ_two]
  simp

/-- **Lemma 7.4, item (4)** (before shifting): for `s ∈ J` and `x ∈ [^J𝓑^∅]`,
`[R ⊗_{R^s} R] · [ext_J](x) = (1 + v⁻²) [ext_J](x)` in `[𝓑]`. -/
theorem Bs_mul_extK' {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) (x : KSing k m J) :
    K0.mkGr (Bs k m s) * extK k m J x =
      (1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) • extK k m J x := by
  rw [K0.mkGr_mul_eq_leftK]
  have hc : K0.leftK (J := ∅) (J' := ∅) (Bs k m s).obj (Bs k m s).property =
      (stepK k m ∅ {s}).comp (stepK k m {s} ∅) := K0.leftK_comp _ _
  rw [hc]
  have h1 := congrArg (fun f => stepK k m ∅ {s} (f x)) (stepK_s_comp_extK (k := k) hs)
  have h2 := congrArg (fun f => f x)
    (stepK_comp_right (k := k) (J := ∅) (Set.singleton_subset_iff.2 hs) (by simp))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2
  rw [LinearMapClass.map_smul, h2] at h1
  exact h1

/-- **Lemma 7.4, item (4)**: for `s ∈ J` and `x ∈ [^J𝓑^∅]`,
`[B_s{1}] · [ext_J](x) = (v + v⁻¹) [ext_J](x)` in `[𝓑]`, `B_s = R ⊗_{R^s} R`.
(Categorically: `B_s{1} ⊗_R (R ⊗_{R^J} M) ≅ (R ⊗_{R^J} M){1} ⊕ (R ⊗_{R^J} M){-1}`.)
Applying `ch` with `ch[B_s{1}] = H_s + v`, this is the paper's `H_s ch_J[M] = v⁻¹ ch_J[M]`. -/
theorem Bs_mul_extK {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) (x : KSing k m J) :
    K0.mkGr (HasShift.shift (Bs k m s) 1) * extK k m J x =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • extK k m J x := by
  rw [← K0.shiftHom_mkGr, K0.shiftHom_mul, Bs_mul_extK' hs, ← K0.T_smul, smul_smul, mul_add,
    mul_one, ← LaurentPolynomial.T_add]
  norm_num

end Bs

end Vmn

end CatSW
