/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLCrossing

/-!
# The local crossing `τ_{i,i-1}` of the Khovanov–Lauda 2-representation (paper, §5.2)

Case `j = i - 1` (Lean: `(i : ℕ) = j + 1`).  Write `w = ξ_j` (first variable of the block `j+1`
of `μ`, the paper's `i`-th block) and `u = ξ_i` (first variable of the next block).  The source
`S = E_i(μ+α_j) ⊗ E_j(μ)` maps isomorphically onto `R^C` by multiplication, while the target
`T = E_j(μ+α_i) ⊗ E_i(μ)` is bigger: multiplication `mult_T : T → R^C` is onto with nonzero
kernel.  The crossing is `Ψ s = Θ t` for any `t ∈ T` with `mult_T t = mult_S s`, where
`Θ = (u on the right factor) - (w on the left factor)`, i.e. "multiplication by
`θ = 1 ⊗ ξ_i - ξ_{i-1} ⊗ 1`".  Well-definedness is the statement that `Θ` kills `ker mult_T`
(`theta_ker`): the kernel is `{Φ y}` with `Φ y = ∏_{x ∈ Y}(w_L - x_R) (1 ⊗ y)` (`Y` the block of
`w` in `μ`), and `Θ Φ y = -∏_{x ∈ Y ∪ {u}} (w_L - x_R)(1 ⊗ y) = 0`, the coefficients of the last
product being symmetric in the block `Y ∪ {u}` of `μ + α_i`, hence movable across the tensor
sign.

* `CatSW.KLCross.crossDown` : the crossing, homogeneous of degree `2` (degree `1 = -a_{i,i-1}` with
  the paper's shifts), with the paper's formula `crossDown_tmul` (all exponents) and uniqueness
  `crossDown_unique`.
-/

@[expose] public section

open MvPolynomial CategoryTheory Bicategory

namespace CatSW

universe u

open WeakComp

namespace KLCross

open ringBimod GrBimod KLLocal

variable {k : Type u} [CommRing k] {n m : ℕ} {i j : Fin n} {μ μi μj μij : WeakComp n m}
  (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (s3 : StepRel i μ μi) (s4 : StepRel j μi μij)
  (hdown : (i : ℕ) = j + 1)

/-! ### Combinatorics -/

section Comb

include hdown

lemma down_ne : i ≠ j := fun h => by subst h; omega

lemma down_jsucc : j.succ = i.castSucc := Fin.ext (by simp; omega)

include s3 in
lemma down_card_mui : μi.1 j.succ = μ.1 j.succ + 1 := by
  rw [down_jsucc hdown]; exact s3.1

include s3 in
lemma down_psum : partialSumNat μi ((j : ℕ) + 1) = partialSumNat μ ((j : ℕ) + 1) := by
  rw [s3.psum, ite_eq_right (by omega), add_zero]

include s1 s3 in
lemma down_u : (s3.q : ℕ) = s1.q + μ.1 j.succ := by
  rw [s3.q_val, s1.q_val]
  have := partialSumNat_succ_of_lt μ j.succ
  simp only [Fin.val_succ] at this
  rw [show (i : ℕ) + 1 = (j : ℕ) + 1 + 1 by omega, this]

include s1 s3 s4 in
lemma down_sameBlock_mu (c : Fin m) : SameBlock (L μ) s1.q c → SameBlock (L μi) s1.q c := by
  have h1 := down_card_mui s3 hdown
  have h2 := down_psum s3 hdown
  have hp := s1.pos
  rw [sameBlock_succ_iff μ j s1.pos (by rw [s1.q_val]) (by rw [s1.q_val]; omega),
    sameBlock_succ_iff μi j s4.pos (by rw [s1.q_val, h2]) (by rw [s1.q_val, h2, h1]; omega),
    h1, h2]
  omega

include s1 s3 s4 in
lemma down_sameBlock_u : SameBlock (L μi) s1.q s3.q := by
  have h1 := down_card_mui s3 hdown
  have h2 := down_psum s3 hdown
  have hu := down_u s1 s3 hdown
  rw [sameBlock_succ_iff μi j s4.pos (by rw [s1.q_val, h2]) (by rw [s1.q_val, h2, h1]; omega),
    h1, h2]
  rw [s1.q_val] at hu
  omega

include s1 s3 in
lemma down_not_sameBlock_u : ¬ SameBlock (L μ) s1.q s3.q := by
  have hu := down_u s1 s3 hdown
  have hp := s1.pos
  rw [sameBlock_succ_iff μ j s1.pos (by rw [s1.q_val]) (by rw [s1.q_val]; omega)]
  rw [s1.q_val] at hu
  omega

include s1 s3 s4 in
/-- The block of `w` in `μ + α_i` is the block `Y` of `w` in `μ`, plus `u`. -/
lemma down_blockOf : blockOf (L μi) s1.q = insert s3.q (blockOf (L μ) s1.q) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rw [Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact mem_blockOf.2 (down_sameBlock_u s1 s3 s4 hdown)
    · exact mem_blockOf.2 (down_sameBlock_mu s1 s3 s4 hdown c (mem_blockOf.1 hc))
  · have hY : (blockOf (L μ) s1.q).card = μ.1 j.succ := s1.card_Yb
    have hZ : (blockOf (L μi) s1.q).card = μi.1 j.succ := by
      rw [← q4_eq_q1 s1 s3 s4 (down_ne hdown)]; exact s4.card_Yb
    rw [hZ, Finset.card_insert_of_notMem (fun h => down_not_sameBlock_u s1 s3 hdown
      (mem_blockOf.1 h)), hY, down_card_mui s3 hdown]

include s1 s3 s4 in
lemma down_card_inter : (blockOf (L μi ∩ L μ) s1.q).card = μ.1 j.succ := by
  rw [Set.inter_comm, blockOf_inter_of_imp (down_sameBlock_mu s1 s3 s4 hdown)]
  exact s1.card_Yb

end Comb

/-! ### The operator `Θ` on `T` -/

/-- `Θ = (ξ_i on the second factor) - (ξ_{i-1} on the first factor)` on
`T = E_j(μ+α_i) ⊗ E_i(μ)`, a bimodule endomorphism of degree `2`. -/
noncomputable def theta : Bim k μi μij ≫ Bim k μ μi ⟶ Bim k μi μij ≫ Bim k μ μi :=
  Bim k μi μij ◁ dotE s3 - dotE s4 ▷ Bim k μ μi

lemma theta_isHomogeneous : (theta (k := k) s3 s4).IsHomogeneous 2 :=
  (GrAlg.whiskerLeft_isHomogeneous _ (dotE_isHomogeneous s3)).sub
    (GrAlg.whiskerRight_isHomogeneous (dotE_isHomogeneous s4) _)

lemma theta_tmul (x : Bim k μi μij) (y : Bim k μ μi) :
    (theta s3 s4).toLin (tmul x y) = tmul x ((dotE s3).toLin y) - tmul ((dotE s4).toLin x) y :=
  rfl

omit [CommRing k] in
lemma dotE_zE [CommRing k] {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν) (r : ℕ) :
    (dotE (k := k) hs).toLin (zE hs r) = zE hs (r + 1) :=
  ringBimod.ext (by simp [zE, pow_succ, mul_comm])

omit [CommRing k] in
lemma comp_ract_tmul [CommRing k] {A B C : GrAlg k} (M : A ⟶ B) (N : B ⟶ C) (c : C)
    (x : M.carrier) (y : N.carrier) : (M ≫ N).ract c (tmul x y) = tmul x (N.ract c y) := rfl

/-! ### `Θ` kills the kernel of `mult_T` -/

section Ker

/-- `e_r(Y)`, `Y` the block of `w = ξ_j` in `μ`, as an element of `R^{L(μ)}`. -/
noncomputable abbrev eY (r : ℕ) : Rinv k m (L μ) := Rinv.esymm (L μ) s1.q r

/-- `e_r(Z)`, `Z = Y ∪ {u}` the block of `w` in `μ + α_i`, as an element of `R^{L(μ+α_i)}`. -/
noncomputable abbrev eZ (μi : WeakComp n m) (r : ℕ) : Rinv k m (L μi) :=
  Rinv.esymm (L μi) s1.q r

/-- `Φ y = ∑_{j ≤ |Y|} (-1)^j ξ^{|Y|-j} ⊗ y e_j(Y)`: the elements of `ker mult_T`. -/
noncomputable def Phi (y : Bim k μ μi) : (Bim k μi μij ≫ Bim k μ μi).carrier :=
  ∑ r ∈ Finset.range (μ.1 j.succ + 1), ((-1 : k) ^ r) •
    (Bim k μi μij ≫ Bim k μ μi).ract (eY s1 r) (tmul (zE s4 (μ.1 j.succ - r)) y)

lemma eY_card_succ : (eY (k := k) s1 (μ.1 j.succ + 1)) = 0 :=
  Rinv.ext (by
    have hY : (blockOf (L μ) s1.q).card = μ.1 j.succ := s1.card_Yb
    rw [Rinv.coe_esymm, Rinv.coe_zero]
    exact esymmOn_eq_zero_of_card_lt _ (by omega))

lemma eY_zero : eY (k := k) s1 0 = 1 := Rinv.ext (by simp)

lemma eZ_zero : eZ (k := k) s1 μi 0 = 1 := Rinv.ext (by simp)

include s3 s4 hdown in
/-- `e_{r+1}(Z) y = e_{r+1}(Y) y + u e_r(Y) y`. -/
lemma lact_eZ_succ (r : ℕ) (y : Bim k μ μi) :
    (Bim k μ μi).lact (eZ s1 μi (r + 1)) y =
      (Bim k μ μi).ract (eY s1 (r + 1)) y + (dotE s3).toLin ((Bim k μ μi).ract (eY s1 r) y) := by
  apply ringBimod.ext
  simp only [val_lact, val_add, val_ract, val_dotE, Rinv.coe_esymm]
  rw [down_blockOf s1 s3 s4 hdown, esymmOn_insert (fun h =>
    down_not_sameBlock_u s1 s3 hdown (mem_blockOf.1 h))]
  ring

include s1 s3 hdown in
lemma zE_s4_eq (r : ℕ) : (zE s4 r : Bim k μi μij) = ringBimod.mk _ _ (X s1.q ^ r)
    (by rw [← q4_eq_q1 s1 s3 s4 (down_ne hdown)]; exact pow_mem s4.X_mem_E r) := by
  apply ringBimod.ext
  simp [zE, q4_eq_q1 s1 s3 s4 (down_ne hdown)]

include s3 hdown in
/-- **The key identity**: `Θ (Φ y) = 0`. -/
theorem theta_Phi (y : Bim k μ μi) : (theta s3 s4).toLin (Phi s1 s4 y) = 0 := by
  set N' := μ.1 j.succ with hN'
  set T := Bim k μi μij ≫ Bim k μ μi with hT
  -- the sum `Q = ∑_{j ≤ |Z|} (-1)^j ξ^{|Z|-j} ⊗ e_j(Z) y` vanishes
  have hQ : ∑ r ∈ Finset.range (N' + 2), ((-1 : k) ^ r) •
      tmul (zE s4 (N' + 1 - r)) ((Bim k μ μi).lact (eZ s1 μi r) y) = 0 := by
    have e : ∀ r, tmul (zE s4 (N' + 1 - r)) ((Bim k μ μi).lact (eZ s1 μi r) y) =
        tmul ((Bim k μi μij).ract (eZ s1 μi r) (zE s4 (N' + 1 - r))) y :=
      fun r => (tmul_ract _ _ _).symm
    simp only [e, ← tmul_smul_left, ← tmul_sum_left]
    convert tmul_zero_left (M := Bim k μi μij) y
    apply ringBimod.ext
    simp only [val_sum, val_smul, val_ract, Rinv.coe_esymm, val_zero, zE_s4_eq s1 s3 s4 hdown,
      val_mk]
    have hZ : (blockOf (L μi) s1.q).card = N' + 1 := by
      rw [down_blockOf s1 s3 s4 hdown, Finset.card_insert_of_notMem (fun h =>
        down_not_sameBlock_u s1 s3 hdown (mem_blockOf.1 h))]
      exact congrArg (· + 1) s1.card_Yb
    have hv := prod_sub_X_eq_sum_esymmOn (k := k) (blockOf (L μi) s1.q) (X s1.q)
    rw [Finset.prod_eq_zero (mem_blockOf.2 (down_sameBlock_mu s1 s3 s4 hdown s1.q
      (SameBlock.refl _))) (sub_self _), hZ] at hv
    rw [hv]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_eq_C_mul, map_pow, map_neg, map_one]
    ring
  -- expand `Q` with `e_{r+1}(Z) = e_{r+1}(Y) + u e_r(Y)`
  rw [Finset.sum_range_succ'] at hQ
  simp only [lact_eZ_succ s1 s3 s4 hdown, tmul_add_right, smul_add, Finset.sum_add_distrib,
    eZ_zero, map_one, one_apply_eq_self, pow_zero, one_smul, Nat.sub_zero] at hQ
  -- `B r = (-1)^r ξ^{|Y|+1-r} ⊗ e_r(Y) y`
  set B : ℕ → T.carrier := fun r =>
    ((-1 : k) ^ r) • tmul (zE s4 (N' + 1 - r)) ((Bim k μ μi).ract (eY s1 r) y) with hBdef
  have hB0 : B 0 = tmul (zE s4 (N' + 1)) y := by
    simp only [B, pow_zero, one_smul, eY_zero, map_one, one_apply_eq_self, Nat.sub_zero]
  have e0 : eY (k := k) s1 (N' + 1) = 0 := eY_card_succ s1
  have hBlast : B (N' + 1) = 0 := by
    simp only [B, e0, map_zero, LinearMap.zero_apply, tmul_zero_right, smul_zero]
  have hsum := Finset.sum_range_succ' B (N' + 1)
  rw [Finset.sum_range_succ, hBlast, add_zero, hB0] at hsum
  have hsub : ∀ r, N' + 1 - (r + 1) = N' - r := fun r => by omega
  simp only [hsub] at hQ
  have hB' : ∀ r ∈ Finset.range (N' + 1), ((-1 : k) ^ (r + 1)) •
      tmul (zE s4 (N' - r)) ((Bim k μ μi).ract (eY s1 (r + 1)) y) = B (r + 1) :=
    fun r _ => by simp only [B, hsub]
  rw [Finset.sum_congr rfl hB'] at hQ
  have hneg : ∀ r : ℕ, ∀ x : T.carrier, ((-1 : k) ^ (r + 1)) • x = -(((-1 : k) ^ r) • x) :=
    fun r x => by rw [pow_succ, mul_neg_one, neg_smul]
  simp only [hneg, Finset.sum_neg_distrib] at hQ
  -- `Θ Φ y` in the same terms
  have hΘ : (theta s3 s4).toLin (Phi s1 s4 y) =
      ∑ r ∈ Finset.range (N' + 1), ((-1 : k) ^ r) •
        tmul (zE s4 (N' - r)) ((dotE s3).toLin ((Bim k μ μi).ract (eY s1 r) y)) -
      ∑ r ∈ Finset.range (N' + 1), B r := by
    rw [Phi, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [map_smul, GrBimod.Hom.map_ract, theta_tmul, dotE_zE, map_sub, comp_ract_tmul,
      comp_ract_tmul, show N' - r + 1 = N' + 1 - r by omega, smul_sub,
      ← GrBimod.Hom.map_ract (dotE s3)]
  rw [hΘ, hsum]
  calc _ = -(∑ r ∈ Finset.range (N' + 1), B (r + 1) + -∑ r ∈ Finset.range (N' + 1),
        ((-1 : k) ^ r) • tmul (zE s4 (N' - r)) ((dotE s3).toLin ((Bim k μ μi).ract (eY s1 r) y))
        + tmul (zE s4 (N' + 1)) y) := by abel
    _ = 0 := by rw [hQ, neg_zero]

include s3 hdown in
/-- `mult_T (Φ y) = 0`. -/
lemma multT_Phi (y : Bim k μ μi) : (multT μ μi μij).toLin (Phi s1 s4 y) = 0 := by
  apply ringBimod.ext
  simp only [Phi, map_sum, map_smul, GrBimod.Hom.map_ract, val_sum, val_smul, val_ract,
    val_multT_tmul, Rinv.coe_esymm, val_zero, zE, val_mk]
  have hv := prod_sub_X_eq_sum_esymmOn (k := k) (blockOf (L μ) s1.q) (X s1.q)
  rw [Finset.prod_eq_zero (self_mem_blockOf _ _) (sub_self _)] at hv
  have hc : (blockOf (L μ) s1.q).card = μ.1 j.succ := s1.card_Yb
  rw [hc] at hv
  rw [q4_eq_q1 s1 s3 s4 (down_ne hdown)]
  calc _ = val y * ∑ r ∈ Finset.range (μ.1 j.succ + 1),
        (-1) ^ r * esymmOn (blockOf (L μ) s1.q) r * X s1.q ^ (μ.1 j.succ - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_eq_C_mul, map_pow, map_neg, map_one]
        ring
    _ = 0 := by rw [← hv, mul_zero]

/-- `Φ y = ∑_{r<|Y|} (-1)^{|Y|-r} ξ^r ⊗ e_{|Y|-r}(Y) y + ξ^{|Y|} ⊗ y`. -/
lemma Phi_eq (y : Bim k μ μi) : Phi s1 s4 y =
    ∑ r ∈ Finset.range (μ.1 j.succ), ((-1 : k) ^ (μ.1 j.succ - r)) •
      tmul (zE s4 r) ((Bim k μ μi).ract (eY s1 (μ.1 j.succ - r)) y) +
    tmul (zE s4 (μ.1 j.succ)) y := by
  rw [Phi, ← Finset.sum_range_reflect, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [show μ.1 j.succ + 1 - 1 - r = μ.1 j.succ - r by omega,
      show μ.1 j.succ - (μ.1 j.succ - r) = r by omega]
    rfl
  · simp [eY_zero]

variable [IsDomain k]

include s1 s3 hdown in
/-- **`Θ` kills the kernel of `mult_T`.** -/
theorem theta_ker (t : (Bim k μi μij ≫ Bim k μ μi).carrier)
    (ht : (multT μ μi μij).toLin t = 0) : (theta s3 s4).toLin t = 0 := by
  have indep : ∀ z : ℕ → Bim k μ μi, (multT μ μi μij).toLin
      (∑ r ∈ Finset.range (μ.1 j.succ), tmul (zE s4 r) (z r)) = 0 →
      ∀ r < μ.1 j.succ, z r = 0 := by
    intro z hz r hr
    have h0 := congrArg val hz
    simp only [map_sum, val_sum, val_multT_tmul, val_zero, zE, val_mk] at h0
    rw [q4_eq_q1 s1 s3 s4 (down_ne hdown)] at h0
    have := sum_eq_zero_of_mem_invariants (down_card_inter s1 s3 s4 hdown)
      (fun r : Fin (μ.1 j.succ) => val (z r)) (fun r => val_mem _) (by
        rw [Fin.sum_univ_eq_sum_range (fun r => val (z r) * X s1.q ^ r), ← h0]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _) ⟨r, hr⟩
    exact ringBimod.ext (by simpa using this)
  obtain ⟨c, hc⟩ := ringBimod.tensor_exists s4.singlesOut_mu s4.card_Yb (Bim k μ μi) t
  have hb : μi.1 j.succ = μ.1 j.succ + 1 := down_card_mui s3 hdown
  let y : ℕ → Bim k μ μi := fun r => if h : r < μi.1 j.succ then c ⟨r, h⟩ else 0
  have ht' : t = ∑ r ∈ Finset.range (μ.1 j.succ + 1), tmul (zE s4 r) (y r) := by
    rw [hc, ← hb, ← Fin.sum_univ_eq_sum_range (fun r => tmul (zE s4 r) (y r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [y, dite_eq_left r.isLt]
    rfl
  have hD : t - Phi s1 s4 (y (μ.1 j.succ)) = ∑ r ∈ Finset.range (μ.1 j.succ), tmul (zE s4 r)
      (y r - ((-1 : k) ^ (μ.1 j.succ - r)) •
        (Bim k μ μi).ract (eY s1 (μ.1 j.succ - r)) (y (μ.1 j.succ))) := by
    rw [ht', Phi_eq s1 s4, Finset.sum_range_succ, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tmul_sub_right, tmul_smul_right]
  have hz := indep _ (by rw [← hD, map_sub, ht, multT_Phi s1 s3 s4 hdown, sub_zero])
  have h0 : t - Phi s1 s4 (y (μ.1 j.succ)) = 0 := by
    rw [hD]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [hz r (Finset.mem_range.1 hr), tmul_zero_right]
  rw [sub_eq_zero.1 h0]
  exact theta_Phi s1 s3 s4 hdown _

end Ker

/-! ### The crossing -/

section Cross

variable [IsDomain k]

/-- **The crossing for `j = i - 1`**: `𝕍(τ_{i,i-1} 1_μ) : E_i(μ+α_{i-1}) ⊗ E_{i-1}(μ) →
E_{i-1}(μ+α_i) ⊗ E_i(μ)`, `s ↦ Θ t` for any `t` with `mult_T t = mult_S s`.  It is homogeneous of
degree `2` for the unshifted bimodules (degree `1 = -a_{i,i-1}` with the paper's shifts: the
shift of the target exceeds that of the source by `1`). -/
noncomputable def crossDown : Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi :=
  factor (multS s1 s2 (down_ne hdown) μi) (multT μ μi μij) (theta s3 s4)
    (fun _ => multT_surjective s4 _) (theta_ker s1 s3 s4 hdown)
    (multS_isHomogeneous s1 s2 (down_ne hdown)) multT_isHomogeneous (theta_isHomogeneous s3 s4)

lemma crossDown_isHomogeneous : (crossDown (k := k) s1 s2 s3 s4 hdown).IsHomogeneous 2 := by
  rw [show (2 : ℤ) = 0 + 2 from rfl]
  exact factor_isHomogeneous _ _ _ _ _ _ _ _

/-- **The paper's formula for `j = i - 1`**:
`ξ_i^a ⊗ ξ_{i-1}^b ↦ ξ_{i-1}^b ⊗ ξ_i^{a+1} - ξ_{i-1}^{b+1} ⊗ ξ_i^a` (all `a, b`). -/
theorem crossDown_tmul (a b : ℕ) :
    (crossDown (k := k) s1 s2 s3 s4 hdown).toLin (tmul (zE s2 a) (zE s1 b)) =
      tmul (zE s4 b) (zE s3 (a + 1)) - tmul (zE s4 (b + 1)) (zE s3 a) := by
  rw [crossDown, factor_apply (t := tmul (zE s4 b) (zE s3 a)), theta_tmul, dotE_zE, dotE_zE]
  apply ringBimod.ext
  rw [val_multT_tmul, val_multS_tmul]
  simp only [zE, val_mk, q4_eq_q1 s1 s3 s4 (down_ne hdown), q_eq_of_ne s1 s2 s3 (down_ne hdown)]
  rw [mul_comm]

/-- `crossDown` is the unique 2-morphism with the paper's values on the basis. -/
theorem crossDown_unique (φ : Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi)
    (h : ∀ (a : Fin (μj.1 i.succ)) (b : Fin (μ.1 j.succ)),
      φ.toLin (tmul (zE s2 a) (zE s1 b)) =
        tmul (zE s4 b) (zE s3 (a + 1)) - tmul (zE s4 (b + 1)) (zE s3 a)) :
    φ = crossDown s1 s2 s3 s4 hdown :=
  hom_ext_basis s1 s2 _ _ fun a b => by rw [h, crossDown_tmul]

end Cross

end KLCross

end CatSW
