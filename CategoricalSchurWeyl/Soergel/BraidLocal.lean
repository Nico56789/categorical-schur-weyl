/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLDatum
public import CategoricalSchurWeyl.Soergel.BraidPoly

/-!
# The local crossings on triple tensor products (towards (R3)(3))

For three composable steps `t1 : μ → μ1` (colour `c`), `t2 : μ1 → μ2` (colour `b`),
`t3 : μ2 → μ3` (colour `a`) and any 1-morphism `P` out of `R^{L(μ)}`, the elements
`ξ^x ⊗ ξ^y ⊗ ξ^z ⊗ q` of `E_a(μ2){…} ⊗ E_b(μ1){…} ⊗ E_c(μ){…} ⊗ P` are recorded by the linear map
`evP3 t1 t2 t3 q : k[X₀, X₁, X₂] → …`, `X₀^x X₁^y X₂^z ↦ ξ^x ⊗ ξ^y ⊗ ξ^z ⊗ q`.

* `hom_ext_evP3` : these elements span (right bases of the local bimodules, three times);
* `crossL` : the (shifted) local crossing acting on the first two tensor factors of
  `E ⊗ E ⊗ Z`;
* `crossL_evP3`, `whiskerLeft_crossL_evP3` : the crossings act on `evP3` through the formal
  crossing operators `opC` of `BraidPoly.lean`, on the positions `(0, 1)` and `(1, 2)`
  respectively (from the paper's formulas, valid for all exponents).
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod KLLocal ringBimod Braid

section Ev

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {a b c : Fin n}
  {μ μ1 μ2 μ3 : WeakComp n m}
  {B : GrAlg k}

/-- `ξ^r` as an element of the shifted local bimodule `E_a(μ){μ_{a+1} - 1}`. -/
noncomputable def zEp {ν : WeakComp n m} (t : CatSW.StepRel a μ ν) (r : ℕ) : (Ep k a μ ν).carrier :=
  zE t r

omit [IsDomain k] in
lemma zEp_def {ν : WeakComp n m} (t : CatSW.StepRel a μ ν) (r : ℕ) :
    zEp (k := k) t r = zE t r := rfl

/-- `ξ^x ⊗ ξ^y ⊗ ξ^z ⊗ q`, linearly in the monomial `X₀^x X₁^y X₂^z`. -/
noncomputable def evP3 (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 μ3)
    {P : Rinv k m (L μ) ⟶ B} (q : P.carrier) :
    MvPolynomial (Fin 3) k →ₗ[k] (Ep k a μ2 μ3 ≫ (Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P))).carrier :=
  (MvPolynomial.basisMonomials (Fin 3) k).constr k fun d =>
    tmul (M := Ep k a μ2 μ3) (N := Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)) (zEp t3 (d 0))
      (tmul (M := Ep k b μ1 μ2) (N := Ep k c μ μ1 ≫ P) (zEp t2 (d 1))
        (tmul (M := Ep k c μ μ1) (N := P) (zEp t1 (d 2)) q))

omit [IsDomain k] in
lemma evP3_monomial (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 μ3)
    {P : Rinv k m (L μ) ⟶ B} (q : P.carrier) (d : Fin 3 →₀ ℕ) :
    evP3 t1 t2 t3 q (monomial d 1) =
      tmul (M := Ep k a μ2 μ3) (N := Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)) (zEp t3 (d 0))
        (tmul (M := Ep k b μ1 μ2) (N := Ep k c μ μ1 ≫ P) (zEp t2 (d 1))
          (tmul (M := Ep k c μ μ1) (N := P) (zEp t1 (d 2)) q)) := by
  have := (MvPolynomial.basisMonomials (Fin 3) k).constr_basis k
    (fun d : Fin 3 →₀ ℕ => tmul (M := Ep k a μ2 μ3) (N := Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P))
      (zEp t3 (d 0)) (tmul (M := Ep k b μ1 μ2) (N := Ep k c μ μ1 ≫ P) (zEp t2 (d 1))
        (tmul (M := Ep k c μ μ1) (N := P) (zEp t1 (d 2)) q))) d
  rw [coe_basisMonomials] at this
  exact this

omit [IsDomain k] in
lemma monomial_eq_X3 (d : Fin 3 →₀ ℕ) :
    (monomial d 1 : MvPolynomial (Fin 3) k) = X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]

omit [IsDomain k] in
@[simp] lemma evP3_X (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 μ3)
    {P : Rinv k m (L μ) ⟶ B} (q : P.carrier) (x y z : ℕ) :
    evP3 t1 t2 t3 q (X 0 ^ x * X 1 ^ y * X 2 ^ z) =
      tmul (M := Ep k a μ2 μ3) (N := Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)) (zEp t3 x)
        (tmul (M := Ep k b μ1 μ2) (N := Ep k c μ μ1 ≫ P) (zEp t2 y)
          (tmul (M := Ep k c μ μ1) (N := P) (zEp t1 z) q)) := by
  have h := evP3_monomial t1 t2 t3 q (Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 z)
  rw [monomial_eq_X3] at h
  simpa using h

/-- Every element of `E_a(μ2) ⊗ E_b(μ1) ⊗ E_c(μ) ⊗ P` is a sum of elements `ξ^x ⊗ ξ^y ⊗ ξ^z ⊗ q`:
two 2-morphisms out of it agreeing on these are equal. -/
theorem hom_ext_evP3 (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 μ3)
    {P : Rinv k m (L μ) ⟶ B} {Y : Rinv k m (L μ3) ⟶ B}
    {φ ψ : Ep k a μ2 μ3 ≫ (Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)) ⟶ Y}
    (h : ∀ (x y z : ℕ) (q : P.carrier),
      φ.toLin (tmul (zEp t3 x) (tmul (zEp t2 y) (tmul (zEp t1 z) q))) =
        ψ.toLin (tmul (zEp t3 x) (tmul (zEp t2 y) (tmul (zEp t1 z) q)))) : φ = ψ := by
  have h3 : ∀ (x y : ℕ) (w : (Ep k c μ μ1 ≫ P).carrier),
      φ.toLin (tmul (zEp t3 x) (tmul (zEp t2 y) w)) =
        ψ.toLin (tmul (zEp t3 x) (tmul (zEp t2 y) w)) := by
    intro x y w
    obtain ⟨w', hw'⟩ := E_tensor_exists t1 P w
    rw [show w = ∑ r : Fin (μ.1 c.succ), tmul (M := Ep k c μ μ1) (N := P) (zEp t1 (r : ℕ)) (w' r)
      from hw']
    simp only [tmul_sum_right, map_sum, h]
  have h2 : ∀ (x : ℕ) (w : (Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)).carrier),
      φ.toLin (tmul (zEp t3 x) w) = ψ.toLin (tmul (zEp t3 x) w) := by
    intro x w
    obtain ⟨w', hw'⟩ := E_tensor_exists t2 (Ep k c μ μ1 ≫ P) w
    rw [show w = ∑ r : Fin (μ1.1 b.succ), tmul (M := Ep k b μ1 μ2) (N := Ep k c μ μ1 ≫ P)
      (zEp t2 (r : ℕ)) (w' r) from hw']
    simp only [tmul_sum_right, map_sum, h3]
  apply GrBimod.hom_ext
  apply LinearMap.ext
  intro w
  obtain ⟨w', hw'⟩ := E_tensor_exists t3 (Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)) w
  rw [show w = ∑ r : Fin (μ2.1 a.succ), tmul (M := Ep k a μ2 μ3)
    (N := Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ P)) (zEp t3 (r : ℕ)) (w' r) from hw']
  simp only [map_sum, h2]

end Ev


/-! ### The shifted crossings on the basis -/

section Cross

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j : Fin n}
  {μ μi μj μij : WeakComp n m} {B : GrAlg k}
  (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
  (s4 : CatSW.StepRel j μi μij)

/-- The shifted local crossing acting on the first two factors of `E_i ⊗ E_j ⊗ Z`. -/
noncomputable def crossL (Z : Rinv k m (L μ) ⟶ B) :
    Ep k i μj μij ≫ (Ep k j μ μj ≫ Z) ⟶ Ep k j μi μij ≫ (Ep k i μ μi ≫ Z) :=
  (α_ (Ep k i μj μij) (Ep k j μ μj) Z).inv ≫ crossShift s1 s2 s3 s4 ▷ Z ≫
    (α_ (Ep k j μi μij) (Ep k i μ μi) Z).hom

lemma crossL_tmul (Z : Rinv k m (L μ) ⟶ B) (x y : ℕ) (z : Z.carrier) :
    (crossL s1 s2 s3 s4 Z).toLin (tmul (zEp s2 x) (tmul (zEp s1 y) z)) =
      (α_ (Ep k j μi μij) (Ep k i μ μi) Z).hom.toLin
        (tmul ((crossShift s1 s2 s3 s4).toLin (tmul (zEp s2 x) (zEp s1 y))) z) := rfl

lemma crossShift_far (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (x y : ℕ) :
    (crossShift (k := k) s1 s2 s3 s4).toLin (tmul (zEp s2 x) (zEp s1 y)) =
      tmul (zEp s4 y) (zEp s3 x) := by
  rw [crossShift_toLin, crossLocal_far _ _ _ _ hfar]
  exact KLCross.crossFar_tmul s1 s2 s3 s4 hfar x y

lemma crossShift_up (hup : (j : ℕ) = i + 1) (x y : ℕ) :
    (crossShift (k := k) s1 s2 s3 s4).toLin (tmul (zEp s2 x) (zEp s1 y)) =
      -tmul (zEp s4 y) (zEp s3 x) := by
  rw [crossShift_toLin, crossLocal_up _ _ _ _ hup]
  exact KLCross.crossUp_tmul s1 s2 s3 s4 hup x y

lemma crossShift_down (hdown : (i : ℕ) = j + 1) (x y : ℕ) :
    (crossShift (k := k) s1 s2 s3 s4).toLin (tmul (zEp s2 x) (zEp s1 y)) =
      tmul (zEp s4 y) (zEp s3 (x + 1)) - tmul (zEp s4 (y + 1)) (zEp s3 x) := by
  rw [crossShift_toLin, crossLocal_down _ _ _ _ hdown]
  exact KLCross.crossDown_tmul s1 s2 s3 s4 hdown x y

omit s1 s2 s3 s4 in
lemma crossShift_diag (t1 : CatSW.StepRel i μ μi) (t2 : CatSW.StepRel i μi μij) (x y : ℕ) :
    (crossShift (k := k) t1 t2 t1 t2).toLin (tmul (zEp t2 x) (zEp t1 y)) =
      ∑ f ∈ Finset.range x, tmul (zEp t2 (x + y - 1 - f)) (zEp t1 f) -
        ∑ g ∈ Finset.range y, tmul (zEp t2 (x + y - 1 - g)) (zEp t1 g) := by
  rw [crossShift_toLin, crossLocal_diag]
  exact KLCross.crossDiag_tmul t1 t2 x y

end Cross


/-! ### The crossings act through the formal operators `opC` -/

section Intertwine

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j c : Fin n}
  {μ μi μj μij : WeakComp n m} {B : GrAlg k}
  (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
  (s4 : CatSW.StepRel j μi μij)

/-- The colour cases of a crossing. -/
lemma colour_cases' (i j : Fin n) :
    ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨ i = j := by
  by_cases h : i = j
  · exact Or.inr (Or.inr (Or.inr h))
  · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    omega

/-- **The crossing on the tensor positions `(0, 1)`** acts on `ξ^x ⊗ ξ^y ⊗ ξ^z ⊗ q` through the
formal crossing operator `opC i j 0 1`. -/
theorem crossL_evP3 {ν0 : WeakComp n m} (t : CatSW.StepRel c ν0 μ) {P : Rinv k m (L ν0) ⟶ B}
    (q : P.carrier) (p : MvPolynomial (Fin 3) k) :
    (crossL s1 s2 s3 s4 (Ep k c ν0 μ ≫ P)).toLin (evP3 t s1 s2 q p) =
      evP3 t s3 s4 q (opC i j 0 1 p) := by
  have key : (crossL s1 s2 s3 s4 (Ep k c ν0 μ ≫ P)).toLin ∘ₗ evP3 t s1 s2 q =
      evP3 t s3 s4 q ∘ₗ opCLin i j 0 1 (by decide) := by
    refine (MvPolynomial.basisMonomials (Fin 3) k).ext fun d => ?_
    rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply, opCLin_apply]
    beta_reduce
    rw [monomial_eq_X3, evP3_X, crossL_tmul]
    rcases colour_cases' i j with hfar | hup | hdown | rfl
    · rw [crossShift_far s1 s2 s3 s4 hfar, opC_far01 _ _ _ hfar, evP3_X]
      rfl
    · rw [crossShift_up s1 s2 s3 s4 hup, opC_up01 _ _ _ hup, map_neg, evP3_X, tmul_neg_left,
        map_neg]
      rfl
    · rw [crossShift_down s1 s2 s3 s4 hdown, opC_down01 _ _ _ hdown, map_sub, evP3_X, evP3_X,
        tmul_sub_left, map_sub]
      rfl
    · obtain rfl : μj = μi := Vmn.StepRel.right_unique (i := i) (μ := μ) s1 s3
      rw [show crossShift (k := k) s1 s2 s3 s4 = crossShift s1 s2 s1 s2 from rfl,
        crossShift_diag, opC_diag01, map_sub, map_sum, map_sum, tmul_sub_left,
        GrBimod.tmul_sum_left, GrBimod.tmul_sum_left, map_sub, map_sum, map_sum]
      simp only [evP3_X]
      rfl
  exact LinearMap.congr_fun key p

/-- **The crossing on the tensor positions `(1, 2)`** acts on `ξ^x ⊗ ξ^y ⊗ ξ^z ⊗ q` through the
formal crossing operator `opC i j 1 2`. -/
theorem whiskerLeft_crossL_evP3 {ν3 : WeakComp n m} (t : CatSW.StepRel c μij ν3)
    {P : Rinv k m (L μ) ⟶ B} (q : P.carrier) (p : MvPolynomial (Fin 3) k) :
    (Ep k c μij ν3 ◁ crossL s1 s2 s3 s4 P).toLin (evP3 s1 s2 t q p) =
      evP3 s3 s4 t q (opC i j 1 2 p) := by
  have key : (Ep k c μij ν3 ◁ crossL s1 s2 s3 s4 P).toLin ∘ₗ evP3 s1 s2 t q =
      evP3 s3 s4 t q ∘ₗ opCLin i j 1 2 (by decide) := by
    refine (MvPolynomial.basisMonomials (Fin 3) k).ext fun d => ?_
    rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply, opCLin_apply]
    beta_reduce
    rw [monomial_eq_X3, evP3_X, GrAlg.whiskerLeft_toLin_tmul, crossL_tmul]
    rcases colour_cases' i j with hfar | hup | hdown | rfl
    · rw [crossShift_far s1 s2 s3 s4 hfar, opC_far12 _ _ _ hfar, evP3_X]
      rfl
    · rw [crossShift_up s1 s2 s3 s4 hup, opC_up12 _ _ _ hup, map_neg, evP3_X, tmul_neg_left,
        map_neg, tmul_neg_right]
      rfl
    · rw [crossShift_down s1 s2 s3 s4 hdown, opC_down12 _ _ _ hdown, map_sub, evP3_X, evP3_X,
        tmul_sub_left, map_sub, tmul_sub_right]
      rfl
    · obtain rfl : μj = μi := Vmn.StepRel.right_unique (i := i) (μ := μ) s1 s3
      rw [show crossShift (k := k) s1 s2 s3 s4 = crossShift s1 s2 s1 s2 from rfl,
        crossShift_diag, opC_diag12, map_sub, map_sum, map_sum, tmul_sub_left,
        GrBimod.tmul_sum_left, GrBimod.tmul_sum_left, map_sub, map_sum, map_sum, tmul_sub_right,
        GrBimod.tmul_sum_right, GrBimod.tmul_sum_right]
      simp only [evP3_X]
      rfl
  exact LinearMap.congr_fun key p

end Intertwine


/-! ### Moving a variable across the tensor sign -/

section Move

variable {k : Type u} [CommRing k] {n m : ℕ} {a b c : Fin n} {μ μ1 μ2 μ3 : WeakComp n m}
  {B : GrAlg k}

/-- If the block of the distinguished variable of a step `w → w'` in `L(w)` has one element,
this variable is `L(w)`-invariant. -/
lemma X_q_mem_of_card_one {w w' : WeakComp n m} (t : CatSW.StepRel a w w') (h : w.1 a.succ = 1) :
    (X t.q : MvPolynomial (Fin m) k) ∈ invariants k m (L w) := by
  have hcard : (blockOf (L w) t.q).card = 1 := by
    have := t.card_Yb
    rw [StepRel.Yb, h] at this
    exact this
  have hb : blockOf (L w) t.q = {t.q} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
    have hq : t.q ∈ blockOf (L w) t.q := self_mem_blockOf _ _
    rw [hx, Finset.mem_singleton] at hq
    rw [hx, hq]
  have := esymmOn_blockOf_mem_invariants (k := k) (L w) t.q 1
  rwa [hb, esymmOn_singleton_one] at this

lemma zEp_succ_ract {w w' : WeakComp n m} (t : CatSW.StepRel a w w')
    (hJ : (X t.q : MvPolynomial (Fin m) k) ∈ invariants k m (L w)) (x : ℕ) :
    zEp (k := k) t (x + 1) = (Ep k a w w').ract (Rinv.mk _ hJ) (zEp t x) := by
  apply ringBimod.ext
  change val (zE t (x + 1)) = val ((CatSW.Bim k w w').ract (Rinv.mk _ hJ) (zE t x))
  rw [val_ract, Rinv.coe_mk]
  simp [zE, pow_succ]

lemma zEp_succ_lact {w w' : WeakComp n m} (t : CatSW.StepRel a w w')
    (hJ : (X t.q : MvPolynomial (Fin m) k) ∈ invariants k m (L w')) (x : ℕ) :
    zEp (k := k) t (x + 1) = (Ep k a w w').lact (Rinv.mk _ hJ) (zEp t x) := by
  apply ringBimod.ext
  change val (zE t (x + 1)) = val ((CatSW.Bim k w w').lact (Rinv.mk _ hJ) (zE t x))
  rw [val_lact, Rinv.coe_mk]
  simp [zE, pow_succ, mul_comm]

/-- If the distinguished variables of the first two positions coincide and are invariant for the
middle ring, `X₀` and `X₁` act in the same way on `evP3`. -/
lemma evP3_X0_eq_X1 (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 μ3) (hq : t3.q = t2.q)
    (hJ : (X t2.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μ2))
    {P : Rinv k m (L μ) ⟶ B} (q : P.carrier) (f : MvPolynomial (Fin 3) k) :
    evP3 t1 t2 t3 q (X 0 * f) = evP3 t1 t2 t3 q (X 1 * f) := by
  have hJ' : (X t3.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μ2) := hq ▸ hJ
  have key : evP3 t1 t2 t3 q ∘ₗ LinearMap.mulLeft k (X 0) =
      evP3 t1 t2 t3 q ∘ₗ LinearMap.mulLeft k (X 1) := by
    refine (MvPolynomial.basisMonomials (Fin 3) k).ext fun d => ?_
    rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply]
    beta_reduce
    rw [monomial_eq_X3,
      show (X 0 * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) : MvPolynomial (Fin 3) k) =
        X 0 ^ (d 0 + 1) * X 1 ^ d 1 * X 2 ^ d 2 by ring,
      show (X 1 * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) : MvPolynomial (Fin 3) k) =
        X 0 ^ d 0 * X 1 ^ (d 1 + 1) * X 2 ^ d 2 by ring, evP3_X, evP3_X,
      zEp_succ_ract t3 hJ', tmul_ract, zEp_succ_lact t2 hJ,
      show Rinv.mk _ hJ' = Rinv.mk _ hJ from Rinv.ext (by simp [hq])]
    rfl
  exact LinearMap.congr_fun key f

/-- If the distinguished variables of the last two positions coincide and are invariant for the
middle ring, `X₁` and `X₂` act in the same way on `evP3`. -/
lemma evP3_X1_eq_X2 (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 μ3) (hq : t2.q = t1.q)
    (hJ : (X t1.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μ1))
    {P : Rinv k m (L μ) ⟶ B} (q : P.carrier) (f : MvPolynomial (Fin 3) k) :
    evP3 t1 t2 t3 q (X 1 * f) = evP3 t1 t2 t3 q (X 2 * f) := by
  have hJ' : (X t2.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μ1) := hq ▸ hJ
  have key : evP3 t1 t2 t3 q ∘ₗ LinearMap.mulLeft k (X 1) =
      evP3 t1 t2 t3 q ∘ₗ LinearMap.mulLeft k (X 2) := by
    refine (MvPolynomial.basisMonomials (Fin 3) k).ext fun d => ?_
    rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply]
    beta_reduce
    rw [monomial_eq_X3,
      show (X 1 * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) : MvPolynomial (Fin 3) k) =
        X 0 ^ d 0 * X 1 ^ (d 1 + 1) * X 2 ^ d 2 by ring,
      show (X 2 * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) : MvPolynomial (Fin 3) k) =
        X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ (d 2 + 1) by ring, evP3_X, evP3_X,
      zEp_succ_ract t2 hJ', tmul_ract, zEp_succ_lact t1 hJ,
      show Rinv.mk _ hJ' = Rinv.mk _ hJ from Rinv.ext (by simp [hq])]
    rfl
  exact LinearMap.congr_fun key f

end Move


/-! ### The local braid relations -/

section LocalBraid

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j l : Fin n}
  {μ μl μi μj μjl μil μij ν : WeakComp n m} {B : GrAlg k}

/-- The local first composite `τ_jl E_i ∘ E_j τ_il ∘ τ_ij E_l` of (R3)(3), on
`E_i(μjl) ⊗ E_j(μl) ⊗ E_l(μ) ⊗ P`, through the weights `μl = μ + α_l`, `μil = μ + α_i + α_l`. -/
noncomputable def braidLHS (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (b1 : CatSW.StepRel i μ μi) (b2 : CatSW.StepRel j μi μij)
    (b3 : CatSW.StepRel l μij ν) (c1 : CatSW.StepRel i μl μil) (c2 : CatSW.StepRel l μi μil)
    (c3 : CatSW.StepRel j μil ν) (P : Rinv k m (L μ) ⟶ B) :
    Ep k i μjl ν ≫ (Ep k j μl μjl ≫ (Ep k l μ μl ≫ P)) ⟶
      Ep k l μij ν ≫ (Ep k j μi μij ≫ (Ep k i μ μi ≫ P)) :=
  crossL a2 a3 c1 c3 (Ep k l μ μl ≫ P) ≫ Ep k j μil ν ◁ crossL a1 c1 b1 c2 P ≫
    crossL c2 c3 b2 b3 (Ep k i μ μi ≫ P)

/-- The local second composite `E_l τ_ij ∘ τ_il E_j ∘ E_i τ_jl` of (R3)(3), through the weight
`μj = μ + α_j`. -/
noncomputable def braidRHS (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (b1 : CatSW.StepRel i μ μi) (b2 : CatSW.StepRel j μi μij)
    (b3 : CatSW.StepRel l μij ν) (d1 : CatSW.StepRel j μ μj) (d2 : CatSW.StepRel l μj μjl)
    (d3 : CatSW.StepRel i μj μij) (P : Rinv k m (L μ) ⟶ B) :
    Ep k i μjl ν ≫ (Ep k j μl μjl ≫ (Ep k l μ μl ≫ P)) ⟶
      Ep k l μij ν ≫ (Ep k j μi μij ≫ (Ep k i μ μi ≫ P)) :=
  Ep k i μjl ν ◁ crossL a1 a2 d1 d2 P ≫ crossL d2 a3 d3 b3 (Ep k j μ μj ≫ P) ≫
    Ep k l μij ν ◁ crossL d1 d3 b1 b2 P

section Steps

variable (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (b1 : CatSW.StepRel i μ μi) (b2 : CatSW.StepRel j μi μij)
    (b3 : CatSW.StepRel l μij ν)

lemma braidLHS_evP3 (c1 : CatSW.StepRel i μl μil) (c2 : CatSW.StepRel l μi μil)
    (c3 : CatSW.StepRel j μil ν) {P : Rinv k m (L μ) ⟶ B} (q : P.carrier)
    (p : MvPolynomial (Fin 3) k) :
    (braidLHS a1 a2 a3 b1 b2 b3 c1 c2 c3 P).toLin (evP3 a1 a2 a3 q p) =
      evP3 b1 b2 b3 q (opC j l 0 1 (opC i l 1 2 (opC i j 0 1 p))) := by
  rw [braidLHS, GrAlg.comp₂_toLin_apply, GrAlg.comp₂_toLin_apply, crossL_evP3,
    whiskerLeft_crossL_evP3, crossL_evP3]

lemma braidRHS_evP3 (d1 : CatSW.StepRel j μ μj) (d2 : CatSW.StepRel l μj μjl)
    (d3 : CatSW.StepRel i μj μij) {P : Rinv k m (L μ) ⟶ B} (q : P.carrier)
    (p : MvPolynomial (Fin 3) k) :
    (braidRHS a1 a2 a3 b1 b2 b3 d1 d2 d3 P).toLin (evP3 a1 a2 a3 q p) =
      evP3 b1 b2 b3 q (opC i j 1 2 (opC i l 0 1 (opC j l 1 2 p))) := by
  rw [braidRHS, GrAlg.comp₂_toLin_apply, GrAlg.comp₂_toLin_apply, whiskerLeft_crossL_evP3,
    crossL_evP3, whiskerLeft_crossL_evP3]

/-- **Local braid relation, zero right-hand side** (all cases except `i = l`, `|i - j| = 1`). -/
theorem localBraid_zero (h : braidConst i j l = 0) (c1 : CatSW.StepRel i μl μil)
    (c2 : CatSW.StepRel l μi μil) (c3 : CatSW.StepRel j μil ν) (d1 : CatSW.StepRel j μ μj)
    (d2 : CatSW.StepRel l μj μjl) (d3 : CatSW.StepRel i μj μij) (P : Rinv k m (L μ) ⟶ B) :
    braidLHS a1 a2 a3 b1 b2 b3 c1 c2 c3 P = braidRHS a1 a2 a3 b1 b2 b3 d1 d2 d3 P := by
  apply hom_ext_evP3 a1 a2 a3
  intro x y z q
  rw [← evP3_X a1 a2 a3 q x y z, braidLHS_evP3, braidRHS_evP3]
  congr 1
  have := opC_braid (k := k) i j l (X 0 ^ x * X 1 ^ y * X 2 ^ z)
  rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at this
  exact this

end Steps

/-! #### The case `i = l` -/

section Self

variable (a1 : CatSW.StepRel i μ μi) (a2 : CatSW.StepRel j μi μij) (a3 : CatSW.StepRel i μij ν)
  (c1 : CatSW.StepRel i μi μil) (c3 : CatSW.StepRel j μil ν) (d1 : CatSW.StepRel j μ μj)
  (d2 : CatSW.StepRel i μj μij) (P : Rinv k m (L μ) ⟶ B)

lemma localBraid_self_evP3 {P : Rinv k m (L μ) ⟶ B} (q : P.carrier)
    (p : MvPolynomial (Fin 3) k) :
    (braidLHS a1 a2 a3 a1 a2 a3 c1 c1 c3 P - braidRHS a1 a2 a3 a1 a2 a3 d1 d2 d2 P).toLin
        (evP3 a1 a2 a3 q p) =
      evP3 a1 a2 a3 q ((braidConst i j i : MvPolynomial (Fin 3) k) * p) := by
  rw [sub₂_toLin, LinearMap.sub_apply, braidLHS_evP3, braidRHS_evP3, ← map_sub, opC_braid]

/-- **Local braid relation for `i = l`, `j = i + 1`**: the difference is the identity. -/
theorem localBraid_succ (hup : (j : ℕ) = i + 1) :
    braidLHS a1 a2 a3 a1 a2 a3 c1 c1 c3 P - braidRHS a1 a2 a3 a1 a2 a3 d1 d2 d2 P = 𝟙 _ := by
  apply hom_ext_evP3 a1 a2 a3
  intro x y z q
  rw [← evP3_X a1 a2 a3 q x y z, localBraid_self_evP3,
    braidConst, ite_eq_left ⟨rfl, hup⟩, Int.cast_one, one_mul]
  rfl

/-- **Local braid relation for `i = l`, `j = i - 1`**: the difference is minus the identity. -/
theorem localBraid_pred (hdown : (i : ℕ) = j + 1) :
    braidLHS a1 a2 a3 a1 a2 a3 c1 c1 c3 P - braidRHS a1 a2 a3 a1 a2 a3 d1 d2 d2 P = -𝟙 _ := by
  apply hom_ext_evP3 a1 a2 a3
  intro x y z q
  rw [← evP3_X a1 a2 a3 q x y z, localBraid_self_evP3,
    braidConst, ite_eq_right (by omega), ite_eq_left ⟨rfl, hdown⟩, Int.cast_neg, Int.cast_one,
    neg_one_mul, map_neg]
  rfl

omit c1 c3 d1 d2 P in
include a1 in
/-- Weights for `j = i + 1`, `μ_{i+1} = 1`: the distinguished variables of the first two tensor
positions coincide. -/
lemma succ_q_eq (hup : (j : ℕ) = i + 1) (h1 : μ.1 i.succ = 1) : a3.q = a2.q := by
  apply Fin.ext
  rw [CatSW.StepRel.q_val, CatSW.StepRel.q_val, a2.psum, ite_eq_right (by omega), hup]
  have e := partialSumNat_succ_of_lt μi i.succ
  simp only [Fin.val_succ] at e
  have := a1.2.1
  omega

omit [IsDomain k] c1 c3 d1 d2 P in
include a1 a3 in
lemma succ_mem (hup : (j : ℕ) = i + 1) (h1 : μ.1 i.succ = 1) :
    (X a2.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μij) := by
  rw [← succ_q_eq a1 a2 a3 hup h1]
  apply X_q_mem_of_card_one
  have hij : i.succ = j.castSucc := Fin.ext (by simp; omega)
  rw [hij, a2.1, ← hij]
  have := a1.2.1
  omega

/-- **Boundary case** `j = i + 1`, `μ_{i+1} = 1` (so that `μ + 2α_i` is not a weak composition and
the first composite vanishes): the second composite is minus the identity. -/
theorem localBraid_succ_bdry (hup : (j : ℕ) = i + 1) (h1 : μ.1 i.succ = 1) :
    braidRHS a1 a2 a3 a1 a2 a3 d1 d2 d2 P = -𝟙 _ := by
  apply hom_ext_evP3 a1 a2 a3
  intro x y z q
  rw [← evP3_X a1 a2 a3 q x y z, braidRHS_evP3]
  set f : MvPolynomial (Fin 3) k := X 0 ^ x * X 1 ^ y * X 2 ^ z
  have hb := opC_braid (k := k) i j i f
  rw [braidConst, ite_eq_left ⟨rfl, hup⟩, Int.cast_one, one_mul] at hb
  have hL : opC j i 0 1 (opC i i 1 2 (opC i j 0 1 f)) =
      X 1 * rename (Equiv.swap 0 1) (opC i i 1 2 (opC i j 0 1 f)) -
        X 0 * rename (Equiv.swap 0 1) (opC i i 1 2 (opC i j 0 1 f)) := by
    rw [opC_ne (by rintro rfl; omega), kappa_down hup]
    ring
  rw [show opC i j 1 2 (opC i i 0 1 (opC j i 1 2 f)) =
      opC j i 0 1 (opC i i 1 2 (opC i j 0 1 f)) - f by linear_combination -hb, map_sub, hL, map_sub,
    evP3_X0_eq_X1 a1 a2 a3 (succ_q_eq a1 a2 a3 hup h1) (succ_mem a1 a2 a3 hup h1), sub_self,
    zero_sub]
  rfl

omit c1 c3 d1 d2 P in
/-- Weights for `i = j + 1`, `μ_i = 0`: the distinguished variables of the last two tensor
positions coincide. -/
lemma pred_q_eq (hdown : (i : ℕ) = j + 1) (h0 : μ.1 i.castSucc = 0) : a2.q = a1.q := by
  apply Fin.ext
  rw [CatSW.StepRel.q_val, CatSW.StepRel.q_val, ← hdown, a1.psum, ite_eq_right (by omega),
    show (i : ℕ) + 1 = (i.castSucc : ℕ) + 1 by simp, partialSumNat_succ_of_lt, h0]
  simp

omit [IsDomain k] c1 c3 d1 d2 P in
include a2 in
lemma pred_mem (hdown : (i : ℕ) = j + 1) (h0 : μ.1 i.castSucc = 0) :
    (X a1.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μi) := by
  rw [← pred_q_eq a1 a2 hdown h0]
  apply X_q_mem_of_card_one
  have hij : j.succ = i.castSucc := Fin.ext (by simp; omega)
  rw [hij, a1.1, h0]

/-- **Boundary case** `i = j + 1`, `μ_i = 0` (so that `μ + α_j` is not a weak composition and the
second composite vanishes): the first composite is minus the identity. -/
theorem localBraid_pred_bdry (hdown : (i : ℕ) = j + 1) (h0 : μ.1 i.castSucc = 0) :
    braidLHS a1 a2 a3 a1 a2 a3 c1 c1 c3 P = -𝟙 _ := by
  apply hom_ext_evP3 a1 a2 a3
  intro x y z q
  rw [← evP3_X a1 a2 a3 q x y z, braidLHS_evP3]
  set f : MvPolynomial (Fin 3) k := X 0 ^ x * X 1 ^ y * X 2 ^ z
  have hb := opC_braid (k := k) i j i f
  rw [braidConst, ite_eq_right (by omega), ite_eq_left ⟨rfl, hdown⟩, Int.cast_neg, Int.cast_one,
    neg_one_mul] at hb
  have hR : opC i j 1 2 (opC i i 0 1 (opC j i 1 2 f)) =
      X 2 * rename (Equiv.swap 1 2) (opC i i 0 1 (opC j i 1 2 f)) -
        X 1 * rename (Equiv.swap 1 2) (opC i i 0 1 (opC j i 1 2 f)) := by
    rw [opC_ne (by rintro rfl; omega), kappa_down hdown]
    ring
  rw [show opC j i 0 1 (opC i i 1 2 (opC i j 0 1 f)) =
      opC i j 1 2 (opC i i 0 1 (opC j i 1 2 f)) - f by linear_combination hb,
    map_sub, hR, map_sub,
    ← evP3_X1_eq_X2 a1 a2 a3 (pred_q_eq a1 a2 hdown h0) (pred_mem a1 a2 hdown h0), sub_self,
    zero_sub]
  rfl

end Self

end LocalBraid

end Vmn

end CatSW
