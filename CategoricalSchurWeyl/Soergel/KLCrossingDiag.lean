/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLCrossing

/-!
# The local crossing `τ_ii` of the Khovanov–Lauda 2-representation (paper, §5.2, case `i = j`)

For steps `s1 : StepRel i μ μi`, `s2 : StepRel i μi μij` (`μi = μ + α_i`, `μij = μ + 2α_i`), the
first application of `E_i` moves `u₁ = ξ_i(μ)` (first variable of the `(i+1)`-st block of `μ`), the
second one moves the next variable `u₂ = ξ_i(μ+α_i)`.  Multiplication
`E_i(μ+α_i) ⊗ E_i(μ) → R^C`, `ξ^a ⊗ ξ^b ↦ u₂^a u₁^b`, is an isomorphism, and the crossing
corresponds to the divided difference (Demazure operator)
`∂ f = (f - s f) / (u₂ - u₁)`, `s = (u₁ u₂)`.

* `CatSW.divDiff a b f` : the divided difference `(f - (a b)·f) / (X b - X a)`, with its
  linearity over `(a b)`-invariant polynomials, compatibility with permutations fixing `a, b`,
  and degree `-2`.
* `CatSW.KLCross.crossDiag` : the crossing `𝕍(τ_ii 1_μ)`, homogeneous of degree `-2`, with the
  paper's formula `crossDiag_tmul` (all exponents) and uniqueness `crossDiag_unique`.
-/

@[expose] public section

open MvPolynomial CategoryTheory Bicategory

namespace CatSW

universe u

open WeakComp

/-! ### Divided differences -/

section DivDiff

variable {k : Type u} [CommRing k] {m : ℕ} (a b : Fin m)

/-- `X b - X a` divides `f - (a b)·f`. -/
lemma dvd_sub_rename_swap (f : MvPolynomial (Fin m) k) :
    (X b - X a) ∣ f - rename (Equiv.swap a b) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p x hp =>
    rw [map_mul, rename_X,
      show p * X x - rename (Equiv.swap a b) p * X (Equiv.swap a b x) =
        (p - rename (Equiv.swap a b) p) * X x +
          rename (Equiv.swap a b) p * (X x - X (Equiv.swap a b x)) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact ⟨-1, by ring⟩
    · subst h2; exact dvd_refl _
    · simp

/-- The divided difference `∂_{ab} f = (f - (a b)·f) / (X b - X a)`. -/
noncomputable def divDiff (f : MvPolynomial (Fin m) k) : MvPolynomial (Fin m) k :=
  Classical.choose (dvd_sub_rename_swap a b f)

lemma divDiff_spec (f : MvPolynomial (Fin m) k) :
    (X b - X a) * divDiff a b f = f - rename (Equiv.swap a b) f :=
  (Classical.choose_spec (dvd_sub_rename_swap a b f)).symm

variable [IsDomain k] {a b}

lemma X_sub_X_ne_zero (hab : a ≠ b) : (X b - X a : MvPolynomial (Fin m) k) ≠ 0 :=
  sub_ne_zero.2 ((X_injective (σ := Fin m) (R := k)).ne (Ne.symm hab))

lemma divDiff_eq (hab : a ≠ b) {f g : MvPolynomial (Fin m) k}
    (h : (X b - X a) * g = f - rename (Equiv.swap a b) f) : divDiff a b f = g :=
  mul_left_cancel₀ (X_sub_X_ne_zero hab) (by rw [divDiff_spec, h])

lemma divDiff_add (hab : a ≠ b) (f g : MvPolynomial (Fin m) k) :
    divDiff a b (f + g) = divDiff a b f + divDiff a b g :=
  divDiff_eq hab (by rw [mul_add, divDiff_spec, divDiff_spec, map_add]; ring)

lemma divDiff_smul (hab : a ≠ b) (c : k) (f : MvPolynomial (Fin m) k) :
    divDiff a b (c • f) = c • divDiff a b f :=
  divDiff_eq hab (by rw [mul_smul_comm, divDiff_spec, map_smul, smul_sub])

/-- `∂_{ab}` is linear over `(a b)`-invariant polynomials. -/
lemma divDiff_mul_left (hab : a ≠ b) {p : MvPolynomial (Fin m) k}
    (hp : rename (Equiv.swap a b) p = p) (f : MvPolynomial (Fin m) k) :
    divDiff a b (p * f) = p * divDiff a b f :=
  divDiff_eq hab (by rw [mul_left_comm, divDiff_spec, map_mul, hp]; ring)

/-- `∂_{ab}` commutes with permutations fixing `a` and `b`. -/
lemma rename_divDiff (hab : a ≠ b) (σ : Equiv.Perm (Fin m)) (ha : σ a = a) (hb : σ b = b)
    (f : MvPolynomial (Fin m) k) :
    rename σ (divDiff a b f) = divDiff a b (rename σ f) := by
  refine (divDiff_eq hab ?_).symm
  have hcomm : (σ : Fin m → Fin m) ∘ Equiv.swap a b = Equiv.swap a b ∘ σ := by
    funext x
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> subst_vars <;> simp_all [σ.injective.eq_iff]
  have e := congrArg (rename σ) (divDiff_spec a b f)
  rw [map_mul, map_sub, rename_X, rename_X, ha, hb, map_sub, rename_rename] at e
  rw [rename_rename, ← hcomm]
  exact e

omit [IsDomain k] in
lemma homogeneousComponent_succ_X_sub_X_mul (g : MvPolynomial (Fin m) k) (d : ℕ) :
    homogeneousComponent (d + 1) ((X b - X a) * g) = (X b - X a) * homogeneousComponent d g := by
  have h1 := homogeneousComponent_mul_X_pow g b 1 (d + 1)
  have h2 := homogeneousComponent_mul_X_pow g a 1 (d + 1)
  simp only [pow_one, Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ite_true] at h1 h2
  rw [sub_mul, mul_comm (X b), mul_comm (X a), map_sub, h1, h2]
  ring

/-- If `(X b - X a) g` has degree `d` (doubled grading), then `g` has degree `d - 2`. -/
lemma mem_polyDeg_of_X_sub_X_mul (hab : a ≠ b) {g : MvPolynomial (Fin m) k} {d : ℤ}
    (h : (X b - X a) * g ∈ polyDeg k m d) : g ∈ polyDeg k m (d - 2) := by
  rw [mem_polyDeg] at h ⊢
  intro s hs
  have h1 : homogeneousComponent s.degree g ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin m) k => p.coeff s) h0
    rw [coeff_homogeneousComponent, ite_eq_left rfl] at this
    exact hs (by simpa using this)
  have h2 : homogeneousComponent (s.degree + 1) ((X b - X a) * g) ≠ 0 := by
    rw [homogeneousComponent_succ_X_sub_X_mul]
    exact mul_ne_zero (X_sub_X_ne_zero hab) h1
  obtain ⟨s', hs'⟩ := MvPolynomial.ne_zero_iff.1 h2
  rw [coeff_homogeneousComponent] at hs'
  split_ifs at hs' with hdeg
  · have := h s' hs'
    rw [hdeg] at this
    push_cast at this
    omega
  · exact absurd rfl hs'

lemma divDiff_mem_polyDeg (hab : a ≠ b) {f : MvPolynomial (Fin m) k} {d : ℤ}
    (hf : f ∈ polyDeg k m d) : divDiff a b f ∈ polyDeg k m (d - 2) := by
  apply mem_polyDeg_of_X_sub_X_mul hab
  rw [divDiff_spec]
  refine sub_mem hf ?_
  by_cases he : ∃ e : ℕ, d = 2 * e
  · obtain ⟨e, rfl⟩ := he
    exact mem_polyDeg_two_mul.2 ((mem_polyDeg_two_mul.1 hf).rename_isHomogeneous)
  · rw [eq_zero_of_mem_polyDeg he hf, map_zero]
    exact zero_mem _

end DivDiff

namespace KLCross

open ringBimod GrBimod KLLocal

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {μ μi μij : WeakComp n m}
  (s1 : StepRel i μ μi) (s2 : StepRel i μi μij)

/-! ### Combinatorics of `μ`, `μ + α_i`, `μ + 2α_i` -/

section Comb

omit [IsDomain k]

include s1 in
lemma diag_q_val : (s2.q : ℕ) = s1.q + 1 := by
  rw [s2.q_val, s1.q_val, s1.psum, ite_eq_left rfl]

include s1 s2 in
lemma diag_q_ne : s1.q ≠ s2.q := by
  intro h; have := congrArg Fin.val h; rw [diag_q_val s1 s2] at this; omega

include s1 s2 in
lemma diag_two_le : 2 ≤ μ.1 i.succ := by
  have := s1.2.1; have := s2.pos; omega

include s1 s2 in
/-- The `L(μ+α_i)`-block of `u₂` is not cut by `L(μ)`. -/
lemma diag_sameBlock (c : Fin m) : SameBlock (L μi) s2.q c → SameBlock (L μ) s2.q c := by
  have h1 := s1.2.1
  have h2 : partialSumNat μi ((i : ℕ) + 1) = partialSumNat μ ((i : ℕ) + 1) + 1 := by
    rw [s1.psum, ite_eq_left rfl]
  have h3 := diag_two_le s1 s2
  have hq := diag_q_val s1 s2
  rw [s1.q_val] at hq
  rw [sameBlock_succ_iff μi i s2.pos (by rw [s2.q_val]) (by rw [s2.q_val]; have := s2.pos; omega),
    sameBlock_succ_iff μ i s1.pos (by omega) (by omega), h2]
  omega

include s1 s2 in
lemma diag_sameBlock_mu : SameBlock (L μ) s1.q s2.q := by
  have h3 := diag_two_le s1 s2
  have hq := diag_q_val s1 s2
  rw [sameBlock_succ_iff μ i s1.pos (by rw [s1.q_val]) (by rw [s1.q_val]; omega)]
  rw [s1.q_val] at hq
  omega

include s1 s2 in
lemma diag_sameBlock_muij : SameBlock (L μij) s1.q s2.q := by
  have h1 : partialSumNat μi i = partialSumNat μ i := by
    rw [s1.psum, ite_eq_right (by omega), add_zero]
  have h2 : partialSumNat μi ((i : ℕ) + 1) = partialSumNat μ ((i : ℕ) + 1) + 1 := by
    rw [s1.psum, ite_eq_left rfl]
  have h3 := cut_eq μ i
  unfold cut at h3
  rw [s2.sameBlock_nu_iff (by rw [h1, s1.q_val]; omega) (by rw [h2, s1.q_val]; omega), h1, h2,
    s2.q_val, h2]
  omega

include s1 s2 in
/-- Both `u₁` and `u₂` are fixed by the simple reflections of `C`. -/
lemma diag_swap_fix {x : Fin (m - 1)} (hx : x ∈ Cset μ μi μij) :
    simpleSwap m x s1.q = s1.q ∧ simpleSwap m x s2.q = s2.q := by
  have hq2 := s2.singlesOut_mu.inter_right (L μ)
  rw [Cset_eq] at hq2
  have hq1 := s1.singlesOut_mu
  have hx' : x ∈ L μi ∩ L μ := hx.2
  exact ⟨Equiv.swap_apply_of_ne_of_ne (hq1.swapLo_ne hx').symm (hq1.swapHi_ne hx').symm,
    Equiv.swap_apply_of_ne_of_ne (hq2.swapLo_ne hx).symm (hq2.swapHi_ne hx).symm⟩

end Comb

/-! ### The divided difference on `R^C` -/

section Demazure

lemma divDiff_mem {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (Cset μ μi μij)) :
    divDiff s1.q s2.q f ∈ invariants k m (Cset μ μi μij) := by
  rw [mem_invariants] at hf ⊢
  intro x hx
  obtain ⟨h1, h2⟩ := diag_swap_fix s1 s2 hx
  rw [rename_divDiff (diag_q_ne s1 s2) _ h1 h2, hf x hx]

/-- `∂` as a `k`-linear endomorphism of `R^C`. -/
noncomputable def demLin : CBim k μ μi μij →ₗ[k] CBim k μ μi μij where
  toFun x := ringBimod.mk _ _ (divDiff s1.q s2.q (val x)) (divDiff_mem s1 s2 (val_mem x))
  map_add' x y := ringBimod.ext (by simp [divDiff_add (diag_q_ne s1 s2)])
  map_smul' c x := ringBimod.ext (by simp [divDiff_smul (diag_q_ne s1 s2)])

@[simp] lemma val_demLin (x : CBim k μ μi μij) :
    val (demLin s1 s2 x) = divDiff s1.q s2.q (val x) := rfl

lemma demLin_isBimodMap : IsBimodMap (CBim k μ μi μij) (CBim k μ μi μij) (demLin s1 s2) := by
  constructor
  · intro a x
    apply ringBimod.ext
    simp only [val_demLin, val_lact]
    exact divDiff_mul_left (diag_q_ne s1 s2)
      (mem_invariants_iff_swap.1 (Rinv.coe_mem a) _ _ (diag_sameBlock_muij s1 s2)) _
  · intro b x
    apply ringBimod.ext
    simp only [val_demLin, val_ract]
    rw [mul_comm, divDiff_mul_left (diag_q_ne s1 s2)
      (mem_invariants_iff_swap.1 (Rinv.coe_mem b) _ _ (diag_sameBlock_mu s1 s2)), mul_comm]

lemma demLin_isHomogeneous :
    IsHomogeneousOfDegree (CBim k μ μi μij) (CBim k μ μi μij) (demLin s1 s2) (-2) := by
  intro d x hx
  rw [ringBimod.mem_deg, val_demLin, ← sub_eq_add_neg]
  exact divDiff_mem_polyDeg (diag_q_ne s1 s2) (ringBimod.mem_deg.1 hx)

/-- **The Demazure operator** `∂ f = (f - s f)/(u₂ - u₁)` on `R^C`, a bimodule endomorphism of
degree `-2`. -/
noncomputable def dem : CBim k μ μi μij ⟶ CBim k μ μi μij :=
  GrBimod.Hom.ofHomogeneous (demLin s1 s2) (-2) (demLin_isBimodMap s1 s2) (demLin_isHomogeneous s1 s2)

lemma dem_isHomogeneous : (dem (k := k) s1 s2).IsHomogeneous (-2) := demLin_isHomogeneous s1 s2

end Demazure

/-! ### The crossing -/

/-- **The crossing for `i = j`**: `𝕍(τ_ii 1_μ) : E_i(μ+α_i) ⊗ E_i(μ) → E_i(μ+α_i) ⊗ E_i(μ)`,
`(mult)⁻¹ ∘ ∂ ∘ mult`, homogeneous of degree `-2 = -a_ii` (the grading shifts of source and
target agree). -/
noncomputable def crossDiag : Bim k μi μij ≫ Bim k μ μi ⟶ Bim k μi μij ≫ Bim k μ μi :=
  factor (multT μ μi μij ≫ dem s1 s2) (multT μ μi μij) (𝟙 _)
    (fun _ => multT_surjective s2 _)
    (fun t ht => by
      rw [(multT_injective s2 (diag_sameBlock s1 s2)) (ht.trans (map_zero _).symm)]
      exact map_zero _)
    (multT_isHomogeneous.comp (dem_isHomogeneous s1 s2)) multT_isHomogeneous
    (GrBimod.Hom.isHomogeneous_id _)

lemma crossDiag_isHomogeneous : (crossDiag (k := k) s1 s2).IsHomogeneous (-2) := by
  rw [show (-2 : ℤ) = (0 + -2) + 0 from rfl]
  exact factor_isHomogeneous _ _ _ _ _ _ _ _

/-- **The paper's formula for `i = j`**:
`ξ^a ⊗ ξ^b ↦ ∑_{f<a} ξ^{a+b-1-f} ⊗ ξ^f - ∑_{g<b} ξ^{a+b-1-g} ⊗ ξ^g` (all `a, b`). -/
theorem crossDiag_tmul (a b : ℕ) :
    (crossDiag (k := k) s1 s2).toLin (tmul (zE s2 a) (zE s1 b)) =
      ∑ f ∈ Finset.range a, tmul (zE s2 (a + b - 1 - f)) (zE s1 f) -
        ∑ g ∈ Finset.range b, tmul (zE s2 (a + b - 1 - g)) (zE s1 g) := by
  rw [crossDiag, factor_apply (t := ∑ f ∈ Finset.range a, tmul (zE s2 (a + b - 1 - f)) (zE s1 f) -
        ∑ g ∈ Finset.range b, tmul (zE s2 (a + b - 1 - g)) (zE s1 g))]
  · rfl
  apply ringBimod.ext
  rw [GrAlg.comp₂_toLin_apply]
  simp only [map_sub, map_sum, val_sub, val_sum, val_multT_tmul, zE, val_mk]
  symm
  apply divDiff_eq (diag_q_ne s1 s2)
  simp only [val_multT_tmul, val_mk]
  rw [map_mul, map_pow, map_pow, rename_X, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  generalize hu₁ : (X s1.q : MvPolynomial (Fin m) k) = u₁
  generalize hu₂ : (X s2.q : MvPolynomial (Fin m) k) = u₂
  have e1 : ∑ f ∈ Finset.range a, u₂ ^ (a + b - 1 - f) * u₁ ^ f =
      u₂ ^ b * ∑ f ∈ Finset.range a, u₁ ^ f * u₂ ^ (a - 1 - f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [show a + b - 1 - f = b + (a - 1 - f) by omega, pow_add]; ring
  have e2 : ∑ g ∈ Finset.range b, u₂ ^ (a + b - 1 - g) * u₁ ^ g =
      u₂ ^ a * ∑ g ∈ Finset.range b, u₁ ^ g * u₂ ^ (b - 1 - g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hg
    rw [show a + b - 1 - g = a + (b - 1 - g) by omega, pow_add]; ring
  have g1 := geom_sum₂_mul u₁ u₂ a
  have g2 := geom_sum₂_mul u₁ u₂ b
  rw [e1, e2]
  linear_combination (-(u₂ ^ b)) * g1 + u₂ ^ a * g2

/-- `crossDiag` is the unique 2-morphism with the paper's values on the basis. -/
theorem crossDiag_unique (φ : Bim k μi μij ≫ Bim k μ μi ⟶ Bim k μi μij ≫ Bim k μ μi)
    (h : ∀ (a : Fin (μi.1 i.succ)) (b : Fin (μ.1 i.succ)),
      φ.toLin (tmul (zE s2 a) (zE s1 b)) =
        ∑ f ∈ Finset.range a, tmul (zE s2 (a + b - 1 - f)) (zE s1 f) -
          ∑ g ∈ Finset.range b, tmul (zE s2 (a + b - 1 - g)) (zE s1 g)) :
    φ = crossDiag s1 s2 :=
  hom_ext_basis s1 s2 _ _ fun a b => by rw [h, crossDiag_tmul]

end KLCross

end CatSW
