/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Rings
public import CategoricalSchurWeyl.Graded.Bicategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The local Khovanov–Lauda 2-morphisms (paper, Sections 5.1–5.2)

Fix `i : Fin n` and weak compositions `μ ν` with `ν = μ + α_i` (`CatSW.StepRel i μ ν`).
Write `a = μ_i`, `b = μ_{i+1} > 0`, `z = X (xi μ i _)` (the paper's distinguished variable
`ξ_i = x_{k_i(μ)+1}`, which is also the variable `ξ'_i` of `F_i(ν)`), `Y` the `(i+1)`-st block of
`μ` (size `b`, first variable `z`), `Z` the `i`-th block of `ν` (size `a + 1`, last variable `z`)
and `X = Z \ {z}` the `i`-th block of `μ` (size `a`).

* `CatSW.Bim k μ ν : Rinv k m (L ν) ⟶ Rinv k m (L μ)` : the ring `C = R^{L(ν) ∩ L(μ)}` as an
  `(R^{L(ν)}, R^{L(μ)})`-bimodule.  For a step, `E_i(μ) = Bim k μ ν` and `F_i(ν) = Bim k ν μ`.
  No grading shifts are included; degrees of all maps are recorded instead.
* `CatSW.KLLocal.dotE`, `dotF` : multiplication by `z` (degree `2`).
* `CatSW.KLLocal.trP`, `tr` : the trace `C → R^{L(ν)}`, `∑_{r ≤ a} c_r z^r ↦ c_a`
  (degree `-2a`), with `tr (z^r) = h_{r-a}(Z)` (`trP_X_pow`).
* `CatSW.KLLocal.capLocal : Bim k μ ν ≫ Bim k ν μ ⟶ 𝟙 _` : `c ⊗ c' ↦ tr (c c')`, the image of
  the counit `ε_i 1_ν`, of degree `-2a`, with `capLocal (z^p ⊗ z^q) = h_{p+q-a}(Z)`.
* `CatSW.KLLocal.cupLocal : 𝟙 _ ⟶ Bim k ν μ ≫ Bim k μ ν` : `1 ↦ ∑_f (-1)^{a-f} z^f ⊗ e_{a-f}(X)`,
  the image of the unit `η_i 1_μ`, of degree `2a`.
* The zigzag identities `zigzagE`, `zigzagF` and the adjunction `adjunction : Bim k ν μ ⊣ Bim k μ ν`.
* Tensoring with `Bim`: right bases (`E_tensor_exists`, `E_tensor_unique`, …), faithfulness of
  `Bim k μ ν ◁ -`, and the relation (6.1) of the paper (`E_tmul_pow_card`, `F_tmul_pow_card`).
-/

@[expose] public section

open MvPolynomial CategoryTheory Bicategory

namespace CatSW

universe u

open WeakComp

/-! ### Steps `ν = μ + α_i` -/

section StepRel

variable {n m : ℕ}

/-- `ν = μ + α_i`: `ν_i = μ_i + 1`, `μ_{i+1} = ν_{i+1} + 1` and the other parts agree. -/
def StepRel (i : Fin n) (μ ν : WeakComp n m) : Prop :=
  ν.1 i.castSucc = μ.1 i.castSucc + 1 ∧ μ.1 i.succ = ν.1 i.succ + 1 ∧
    ∀ l, l ≠ i.castSucc → l ≠ i.succ → ν.1 l = μ.1 l

namespace StepRel

variable {i : Fin n} {μ ν : WeakComp n m}

lemma pos (hs : StepRel i μ ν) : 0 < μ.1 i.succ := by
  rw [hs.2.1]; exact Nat.succ_pos _

lemma pos' (hs : StepRel i μ ν) : 0 < ν.1 i.castSucc := by
  rw [hs.1]; exact Nat.succ_pos _

lemma eq_addAlpha (hs : StepRel i μ ν) : ν = addAlpha μ i hs.pos := by
  apply Subtype.ext; funext l
  rw [addAlpha_apply]
  split_ifs with h1 h2
  · have : l = i.castSucc := Fin.ext (by simpa using h1)
    subst this; exact hs.1
  · have : l = i.succ := Fin.ext (by simpa using h2)
    subst this; have := hs.2.1; omega
  · exact hs.2.2 l (fun h => h1 (by subst h; simp)) (fun h => h2 (by subst h; simp))

lemma eq_subAlpha (hs : StepRel i μ ν) : μ = subAlpha ν i hs.pos' := by
  apply Subtype.ext; funext l
  rw [subAlpha_apply]
  split_ifs with h1 h2
  · have : l = i.succ := Fin.ext (by simpa using h1)
    subst this; exact hs.2.1
  · have : l = i.castSucc := Fin.ext (by simpa using h2)
    subst this; have := hs.1; omega
  · exact (hs.2.2 l (fun h => h2 (by subst h; simp)) (fun h => h1 (by subst h; simp))).symm

lemma of_addAlpha (h : 0 < μ.1 i.succ) : StepRel i μ (addAlpha μ i h) := by
  refine ⟨?_, ?_, fun l h1 h2 => ?_⟩
  · rw [addAlpha_apply]; simp
  · rw [addAlpha_apply]; simp; omega
  · have h1' : (l : ℕ) ≠ i := fun h => h1 (Fin.ext (by simpa using h))
    have h2' : (l : ℕ) ≠ i + 1 := fun h => h2 (Fin.ext (by simpa using h))
    rw [addAlpha_apply]; simp [h1', h2']

end StepRel

theorem stepRel_iff_addAlpha {i : Fin n} {μ ν : WeakComp n m} :
    StepRel i μ ν ↔ ∃ h, ν = addAlpha μ i h :=
  ⟨fun hs => ⟨hs.pos, hs.eq_addAlpha⟩, by rintro ⟨h, rfl⟩; exact StepRel.of_addAlpha h⟩

theorem stepRel_iff_subAlpha {i : Fin n} {μ ν : WeakComp n m} :
    StepRel i μ ν ↔ ∃ h, μ = subAlpha ν i h := by
  refine ⟨fun hs => ⟨hs.pos', hs.eq_subAlpha⟩, ?_⟩
  rintro ⟨h, rfl⟩
  have h' : 0 < (subAlpha ν i h).1 i.succ := by simp
  have := StepRel.of_addAlpha h'
  rwa [addAlpha_subAlpha] at this

end StepRel

/-! ### Coefficients with respect to the basis `1, ξ, …, ξ^{b-1}` -/

section Coeffs

variable {k : Type u} [CommRing k] {m : ℕ}

/-- `h_n (p * X q ^ r)`. -/
lemma homogeneousComponent_mul_X_pow (p : MvPolynomial (Fin m) k) (q : Fin m) (r d : ℕ) :
    homogeneousComponent d (p * X q ^ r) =
      if r ≤ d then homogeneousComponent (d - r) p * X q ^ r else 0 := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Fin m) (R := k)
  have := DirectSum.coe_decompose_mul_of_right_mem (𝒜 := homogeneousSubmodule (Fin m) k) d
    (a := p) (isHomogeneous_X_pow q r : X q ^ r ∈ homogeneousSubmodule (Fin m) k r)
  have h1 : ∀ (φ : MvPolynomial (Fin m) k) (i : ℕ),
      (DirectSum.decompose (homogeneousSubmodule (Fin m) k) φ i : MvPolynomial (Fin m) k) =
        homogeneousComponent i φ := fun φ i => decomposition.decompose'_apply φ i
  rw [← h1, ← h1]
  exact this

variable [IsDomain k] {J Jc : Set (Fin (m - 1))} {q : Fin m} {b : ℕ}

variable (J Jc q b) in
open Classical in
/-- The coefficients of `f ∈ R^{Jc}` in the basis `1, X q, …, X q ^ (b-1)` over `R^J` (when `Jc`
singles out `q` from `J` and the `J`-block of `q` has `b` elements; junk value `0` otherwise). -/
noncomputable def coeffs (f : MvPolynomial (Fin m) k) : Fin b → MvPolynomial (Fin m) k :=
  if h : SinglesOut J Jc q ∧ (blockOf J q).card = b ∧ f ∈ invariants k m Jc then
    Classical.choose (h.1.exists_sum h.2.1 f h.2.2) else 0

lemma coeffs_mem (f : MvPolynomial (Fin m) k) (r : Fin b) : coeffs J Jc q b f r ∈ invariants k m J := by
  unfold coeffs
  split_ifs with h
  · exact (Classical.choose_spec (h.1.exists_sum h.2.1 f h.2.2)).1 r
  · exact zero_mem _

lemma sum_coeffs (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc) :
    f = ∑ r, coeffs J Jc q b f r * X q ^ (r : ℕ) := by
  have h : SinglesOut J Jc q ∧ (blockOf J q).card = b ∧ f ∈ invariants k m Jc := ⟨hq, hb, hf⟩
  unfold coeffs
  split_ifs
  exact (Classical.choose_spec (h.1.exists_sum h.2.1 f h.2.2)).2

lemma coeffs_eq (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc) (a : Fin b → MvPolynomial (Fin m) k)
    (ha : ∀ r, a r ∈ invariants k m J) (hfa : f = ∑ r, a r * X q ^ (r : ℕ)) :
    coeffs J Jc q b f = a := by
  funext r
  have := hq.sum_eq_zero hb (fun r => coeffs J Jc q b f r - a r)
    (fun r => sub_mem (coeffs_mem f r) (ha r)) (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← sum_coeffs hq hb hf, ← hfa, sub_self]) r
  exact sub_eq_zero.1 this

lemma coeffs_add (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    {f g : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc) (hg : g ∈ invariants k m Jc) :
    coeffs J Jc q b (f + g) = coeffs J Jc q b f + coeffs J Jc q b g := by
  refine coeffs_eq hq hb (add_mem hf hg) _ (fun r => add_mem (coeffs_mem f r) (coeffs_mem g r)) ?_
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← sum_coeffs hq hb hf, ← sum_coeffs hq hb hg]

lemma coeffs_mul_left (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    {s f : MvPolynomial (Fin m) k} (hs : s ∈ invariants k m J) (hf : f ∈ invariants k m Jc) :
    coeffs J Jc q b (s * f) = s • coeffs J Jc q b f := by
  refine coeffs_eq hq hb (mul_mem (hq.invariants_le k hs) hf) _
    (fun r => mul_mem hs (coeffs_mem f r)) ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, ← sum_coeffs hq hb hf]

lemma coeffs_smul (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    (c : k) {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc) :
    coeffs J Jc q b (c • f) = c • coeffs J Jc q b f := by
  have h := coeffs_mul_left hq hb (s := C c) (Subalgebra.algebraMap_mem _ c) hf
  rw [← smul_eq_C_mul] at h
  rw [h]; funext r; simp [smul_eq_C_mul]

lemma coeffs_zero (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b) :
    coeffs J Jc q b (0 : MvPolynomial (Fin m) k) = 0 :=
  coeffs_eq hq hb (zero_mem _) 0 (fun _ => zero_mem _) (by simp)

lemma coeffs_sum (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b) {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) k) (hf : ∀ i ∈ s, f i ∈ invariants k m Jc) :
    coeffs J Jc q b (∑ i ∈ s, f i) = ∑ i ∈ s, coeffs J Jc q b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffs_zero hq hb
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      coeffs_add hq hb (hf j (Finset.mem_insert_self _ _))
        (Subalgebra.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma coeffs_X_pow (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b) (t : Fin b) :
    coeffs J Jc q b (X q ^ (t : ℕ) : MvPolynomial (Fin m) k) = fun r => if r = t then 1 else 0 := by
  refine coeffs_eq hq hb (pow_mem (hq.X_mem k) _) _ (fun r => by split_ifs <;> simp [one_mem, zero_mem]) ?_
  simp

lemma coeffs_one (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b) (hb0 : 0 < b) :
    coeffs J Jc q b (1 : MvPolynomial (Fin m) k) = fun r => if r = ⟨0, hb0⟩ then 1 else 0 := by
  have := coeffs_X_pow (k := k) hq hb ⟨0, hb0⟩
  simpa using this

/-- Coefficients of a homogeneous element are homogeneous. -/
lemma coeffs_isHomogeneous (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc) {d : ℕ} (hd : f.IsHomogeneous d)
    (r : Fin b) :
    coeffs J Jc q b f r = if (r : ℕ) ≤ d then homogeneousComponent (d - r) (coeffs J Jc q b f r)
      else 0 := by
  have := coeffs_eq hq hb hf
    (fun r => if (r : ℕ) ≤ d then homogeneousComponent (d - r) (coeffs J Jc q b f r) else 0)
    (fun r => by
      split_ifs
      · exact homogeneousComponent_mem_invariants (coeffs_mem f r) _
      · exact zero_mem _) (by
      conv_lhs => rw [← homogeneousComponent_eq_self hd, sum_coeffs hq hb hf]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [homogeneousComponent_mul_X_pow]
      split_ifs <;> simp)
  exact congrFun this r

/-- Coefficients of an element of degree `d` (for `deg x = 2`) have degree `d - 2r`. -/
lemma coeffs_mem_polyDeg (hq : SinglesOut J Jc q) (hb : (blockOf J q).card = b)
    {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc) {d : ℤ} (hd : f ∈ polyDeg k m d)
    (r : Fin b) : coeffs J Jc q b f r ∈ polyDeg k m (d - 2 * (r : ℕ)) := by
  by_cases he : ∃ e : ℕ, d = 2 * e
  · obtain ⟨e, rfl⟩ := he
    have hh := mem_polyDeg_two_mul.1 hd
    rw [coeffs_isHomogeneous hq hb hf hh r]
    split_ifs with hr
    · have : (2 * (e : ℤ) - 2 * ((r : ℕ) : ℤ)) = 2 * ((e - r : ℕ) : ℤ) := by push_cast [hr]; ring
      rw [this]
      exact mem_polyDeg_two_mul.2 (homogeneousComponent_isHomogeneous _ _)
    · exact zero_mem _
  · rw [eq_zero_of_mem_polyDeg he hd, coeffs_zero hq hb]
    exact zero_mem _

end Coeffs

/-! ### The local bimodules -/

section RingBimod

variable (k : Type u) [CommRing k] {m : ℕ}

/-- The ring `R^{Jc}` as an `(R^{J₁}, R^{J₂})`-bimodule, for `Jc ⊆ J₁` and `Jc ⊆ J₂`. -/
noncomputable def ringBimod {J₁ J₂ Jc : Set (Fin (m - 1))} (h₁ : Jc ⊆ J₁) (h₂ : Jc ⊆ J₂) :
    Rinv k m J₁ ⟶ Rinv k m J₂ :=
  GrBimod.ofAlgHoms (Rinv.incl h₁) (Rinv.incl h₂)

/-- The local bimodule `R^{L(ν) ∩ L(μ)}` as an `(R^{L(ν)}, R^{L(μ)})`-bimodule.  For a step
`ν = μ + α_i` this is the paper's `E_i(μ)`, and `Bim k ν μ` is the paper's `F_i(ν)` (same ring,
actions interchanged).  No grading shift is included. -/
noncomputable abbrev Bim {n : ℕ} (μ ν : WeakComp n m) : Rinv k m (L ν) ⟶ Rinv k m (L μ) :=
  ringBimod k (Set.inter_subset_left : L ν ∩ L μ ⊆ L ν) Set.inter_subset_right

namespace ringBimod

variable {k} {J₁ J₂ Jc : Set (Fin (m - 1))} {h₁ : Jc ⊆ J₁} {h₂ : Jc ⊆ J₂}

/-- The underlying polynomial of an element of `ringBimod`. -/
noncomputable def val (x : ringBimod k h₁ h₂) : MvPolynomial (Fin m) k :=
  Rinv.toPoly (k := k) (m := m) (J := Jc) x

variable (h₁ h₂) in
/-- An element of `ringBimod` from a `Jc`-invariant polynomial. -/
noncomputable def mk (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m Jc) :
    ringBimod k h₁ h₂ :=
  (Rinv.mk f hf : Rinv k m Jc)

@[simp] lemma val_mk (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m Jc) :
    val (mk h₁ h₂ f hf) = f := rfl

lemma val_mem (x : ringBimod k h₁ h₂) : val x ∈ invariants k m Jc :=
  Rinv.coe_mem (k := k) (m := m) (J := Jc) x

@[simp] lemma mk_val (x : ringBimod k h₁ h₂) : mk h₁ h₂ (val x) (val_mem x) = x := rfl

lemma ext {x y : ringBimod k h₁ h₂} (h : val x = val y) : x = y :=
  Rinv.coe_injective (k := k) (m := m) (J := Jc) h

lemma mk_eq_mk {f g : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m Jc)
    (hg : g ∈ invariants k m Jc) (h : f = g) : mk h₁ h₂ f hf = mk h₁ h₂ g hg := by
  subst h; rfl

@[simp] lemma val_add (x y : ringBimod k h₁ h₂) : val (x + y) = val x + val y := rfl
@[simp] lemma val_zero : val (0 : ringBimod k h₁ h₂) = 0 := rfl
@[simp] lemma val_neg (x : ringBimod k h₁ h₂) : val (-x) = -val x := rfl
@[simp] lemma val_sub (x y : ringBimod k h₁ h₂) : val (x - y) = val x - val y := rfl
@[simp] lemma val_smul (c : k) (x : ringBimod k h₁ h₂) : val (c • x) = c • val x := rfl
@[simp] lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → ringBimod k h₁ h₂) :
    val (∑ i ∈ s, f i) = ∑ i ∈ s, val (f i) :=
  map_sum (Rinv.val k m Jc) (fun i => (f i : Rinv k m Jc)) s

@[simp] lemma val_lact (a : Rinv k m J₁) (x : ringBimod k h₁ h₂) :
    val ((ringBimod k h₁ h₂).lact a x) = Rinv.toPoly a * val x := rfl

@[simp] lemma val_ract (b : Rinv k m J₂) (x : ringBimod k h₁ h₂) :
    val ((ringBimod k h₁ h₂).ract b x) = val x * Rinv.toPoly b :=
  mul_comm _ _

lemma mem_deg {d : ℤ} {x : ringBimod k h₁ h₂} :
    x ∈ (ringBimod k h₁ h₂).deg d ↔ val x ∈ polyDeg k m d := Iff.rfl

lemma mk_add (f g : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m Jc)
    (hg : g ∈ invariants k m Jc) :
    mk h₁ h₂ (f + g) (add_mem hf hg) = mk h₁ h₂ f hf + mk h₁ h₂ g hg := rfl

lemma mk_smul (c : k) (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m Jc) :
    mk h₁ h₂ (c • f) (Subalgebra.smul_mem _ hf c) = c • mk h₁ h₂ f hf := rfl

lemma mk_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) k)
    (hf : ∀ i, f i ∈ invariants k m Jc) :
    mk h₁ h₂ (∑ i ∈ s, f i) (Subalgebra.sum_mem _ fun i _ => hf i) =
      ∑ i ∈ s, mk h₁ h₂ (f i) (hf i) :=
  ext (by simp)

/-- `ract` in terms of `mk`. -/
lemma ract_mk (b : Rinv k m J₂) (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m Jc) :
    (ringBimod k h₁ h₂).ract b (mk h₁ h₂ f hf) =
      mk h₁ h₂ (f * Rinv.toPoly b) (mul_mem hf (invariants_antitone h₂ (Rinv.coe_mem b))) :=
  ext (by simp)

lemma lact_mk (a : Rinv k m J₁) (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m Jc) :
    (ringBimod k h₁ h₂).lact a (mk h₁ h₂ f hf) =
      mk h₁ h₂ (Rinv.toPoly a * f) (mul_mem (invariants_antitone h₁ (Rinv.coe_mem a)) hf) :=
  ext (by simp)

/-- Multiplication by `c ∈ R^{Jc}` on `ringBimod`, as a `k`-linear map. -/
noncomputable def mulLin (c : MvPolynomial (Fin m) k) (hc : c ∈ invariants k m Jc) :
    ringBimod k h₁ h₂ →ₗ[k] ringBimod k h₁ h₂ where
  toFun x := mk h₁ h₂ (c * val x) (mul_mem hc (val_mem x))
  map_add' x y := ext (by simp [mul_add])
  map_smul' r x := ext (by simp)

@[simp] lemma val_mulLin (c : MvPolynomial (Fin m) k) (hc : c ∈ invariants k m Jc)
    (x : ringBimod k h₁ h₂) : val (mulLin c hc x) = c * val x := rfl

lemma mulLin_ract (c : MvPolynomial (Fin m) k) (hc : c ∈ invariants k m Jc) (b : Rinv k m J₂)
    (x : ringBimod k h₁ h₂) :
    mulLin c hc ((ringBimod k h₁ h₂).ract b x) = (ringBimod k h₁ h₂).ract b (mulLin c hc x) :=
  ext (by simp [mul_assoc])

lemma mulLin_lact (c : MvPolynomial (Fin m) k) (hc : c ∈ invariants k m Jc) (a : Rinv k m J₁)
    (x : ringBimod k h₁ h₂) :
    mulLin c hc ((ringBimod k h₁ h₂).lact a x) = (ringBimod k h₁ h₂).lact a (mulLin c hc x) :=
  ext (by simp [mul_left_comm])

end ringBimod

end RingBimod

/-! ### Tensoring with `ringBimod`: right bases -/

namespace GrBimod

variable {k : Type u} [CommRing k] {A B C : GrAlg k} {M : GrBimod A B} {N : GrBimod B C}

lemma tmul_sum_left {ι : Type*} (s : Finset ι) (f : ι → M) (y : N) :
    tmul (∑ i ∈ s, f i) y = ∑ i ∈ s, tmul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, tmul_add_left, ih]

lemma tmul_sum_right {ι : Type*} (s : Finset ι) (x : M) (f : ι → N) :
    tmul x (∑ i ∈ s, f i) = ∑ i ∈ s, tmul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, tmul_add_right, ih]

end GrBimod

namespace ringBimod

open GrBimod

variable {k : Type u} [CommRing k] [IsDomain k] {m : ℕ} {J₁ J₂ Jc : Set (Fin (m - 1))}
  {h₁ : Jc ⊆ J₁} {h₂ : Jc ⊆ J₂} {q : Fin m} {b : ℕ} {B : GrAlg k}

variable (h₁ h₂) in
/-- `ξ^r ∈ R^{Jc}`, for `Jc` singling out `q`. -/
noncomputable def zpow (hq : SinglesOut J₂ Jc q) (r : ℕ) : ringBimod k h₁ h₂ :=
  mk h₁ h₂ (X q ^ r) (pow_mem (hq.X_mem k) r)

omit [IsDomain k] in
@[simp] lemma val_zpow (hq : SinglesOut J₂ Jc q) (r : ℕ) :
    val (zpow h₁ h₂ hq r) = (X q ^ r : MvPolynomial (Fin m) k) := rfl

/-- The coefficient `x ↦ c_r(x) ∈ R^{J₂}` of `ξ^r` (right basis), as an element of `R^{J₂}`. -/
noncomputable def coeffR (b : ℕ) (q : Fin m) (x : ringBimod k h₁ h₂) (r : Fin b) : Rinv k m J₂ :=
  Rinv.mk (coeffs J₂ Jc q b (val x) r) (coeffs_mem _ _)

variable (hq : SinglesOut J₂ Jc q) (hb : (blockOf J₂ q).card = b)
include hq hb

lemma coeffR_add (x y : ringBimod k h₁ h₂) (r : Fin b) :
    coeffR b q (x + y) r = coeffR b q x r + coeffR b q y r :=
  Rinv.ext (by simp [coeffR, coeffs_add hq hb (val_mem x) (val_mem y)])

lemma coeffR_smul (c : k) (x : ringBimod k h₁ h₂) (r : Fin b) :
    coeffR b q (c • x) r = c • coeffR b q x r :=
  Rinv.ext (by simp [coeffR, coeffs_smul hq hb c (val_mem x)])

lemma coeffR_ract (s : Rinv k m J₂) (x : ringBimod k h₁ h₂) (r : Fin b) :
    coeffR b q ((ringBimod k h₁ h₂).ract s x) r = coeffR b q x r * s :=
  Rinv.ext (by
    simp only [coeffR, val_ract, Rinv.coe_mk, Rinv.coe_mul]
    rw [mul_comm, coeffs_mul_left hq hb (Rinv.coe_mem s) (val_mem x), Pi.smul_apply, smul_eq_mul,
      mul_comm])

lemma coeffR_zpow (t r : Fin b) :
    coeffR b q (zpow h₁ h₂ hq t) r = if r = t then (1 : Rinv k m J₂) else 0 :=
  Rinv.ext (by
    simp only [coeffR, val_zpow, coeffs_X_pow hq hb t, Rinv.coe_mk]
    split_ifs <;> rfl)

lemma eq_sum_coeffR (x : ringBimod k h₁ h₂) :
    x = ∑ r : Fin b, (ringBimod k h₁ h₂).ract (coeffR b q x r) (zpow h₁ h₂ hq r) :=
  ext (by
    simp only [val_sum, val_ract, val_zpow, coeffR, Rinv.coe_mk]
    conv_lhs => rw [sum_coeffs hq hb (val_mem x)]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _)

variable (N : Rinv k m J₂ ⟶ B)

/-- The bilinear map `(x, y) ↦ c_r(x) y`. -/
noncomputable def coeffBilin (r : Fin b) : ringBimod k h₁ h₂ →ₗ[k] N →ₗ[k] N :=
  LinearMap.mk₂ k (fun x y => N.lact (coeffR b q x r) y)
    (fun x x' y => by rw [coeffR_add hq hb, map_add, LinearMap.add_apply])
    (fun c x y => by rw [coeffR_smul hq hb, map_smul, LinearMap.smul_apply])
    (fun x y y' => map_add _ _ _)
    (fun c x y => map_smul _ _ _)

/-- The `r`-th coordinate `M ⊗ N → N` for the right basis `1, ξ, …, ξ^{b-1}` of `M`. -/
noncomputable def coeffLin (r : Fin b) : tensor (ringBimod k h₁ h₂) N →ₗ[k] N :=
  lift (coeffBilin hq hb N r) fun s x y => by
    simp only [coeffBilin, LinearMap.mk₂_apply, coeffR_ract hq hb, map_mul, mul_apply_eq_comp]

@[simp] lemma coeffLin_tmul (r : Fin b) (x : ringBimod k h₁ h₂) (y : N) :
    coeffLin hq hb N r (tmul x y) = N.lact (coeffR b q x r) y := rfl

/-- Every element of `M ⊗_{R^{J₂}} N` is `∑_{r<b} ξ^r ⊗ y_r`, with `y_r = coeffLin r t`. -/
theorem tensor_eq_sum (t : tensor (ringBimod k h₁ h₂) N) :
    t = ∑ r : Fin b, tmul (zpow h₁ h₂ hq r) (coeffLin hq hb N r t) := by
  induction t using tensor_induction with
  | tmul x y =>
    conv_lhs => rw [eq_sum_coeffR hq hb x]
    simp only [coeffLin_tmul, tmul_sum_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tmul_ract]
  | add t t' ht ht' =>
    conv_lhs => rw [ht, ht']
    simp only [map_add, tmul_add_right, Finset.sum_add_distrib]
  | zero => simp

theorem coeffLin_sum (y : Fin b → N) (r : Fin b) :
    coeffLin hq hb N r (∑ t : Fin b, tmul (zpow h₁ h₂ hq t) (y t)) = y r := by
  simp only [map_sum, coeffLin_tmul, coeffR_zpow hq hb]
  rw [Finset.sum_eq_single r (fun t _ ht => by rw [ite_eq_right (Ne.symm ht), map_zero,
    LinearMap.zero_apply]) (by simp)]
  rw [ite_eq_left rfl, map_one, one_apply_eq_self]

/-- **Existence** of the expansion `t = ∑_{r<b} ξ^r ⊗ y_r`. -/
theorem tensor_exists (t : tensor (ringBimod k h₁ h₂) N) :
    ∃ y : Fin b → N, t = ∑ r : Fin b, tmul (zpow h₁ h₂ hq r) (y r) :=
  ⟨_, tensor_eq_sum hq hb N t⟩

/-- **Uniqueness** of the expansion `t = ∑_{r<b} ξ^r ⊗ y_r`. -/
theorem tensor_unique (y y' : Fin b → N)
    (h : ∑ r : Fin b, tmul (zpow h₁ h₂ hq r) (y r) = ∑ r : Fin b, tmul (zpow h₁ h₂ hq r) (y' r)) : y = y' := by
  funext r
  rw [← coeffLin_sum hq hb N y r, h]
  exact coeffLin_sum hq hb N y' r

/-- `y ↦ 1 ⊗ y` is injective. -/
theorem tmul_one_injective (hb0 : 0 < b) :
    Function.Injective fun y : N => tmul (mk h₁ h₂ 1 (one_mem _)) y := by
  intro y y' h
  have e : ∀ y : N, coeffLin hq hb N ⟨0, hb0⟩ (tmul (mk h₁ h₂ 1 (one_mem _)) y) = y := by
    intro y
    have := coeffLin_sum (h₁ := h₁) (h₂ := h₂) hq hb N (fun t => if t = ⟨0, hb0⟩ then y else 0) ⟨0, hb0⟩
    rw [Finset.sum_eq_single ⟨0, hb0⟩ (fun t _ ht => by rw [ite_eq_right ht, tmul_zero_right])
      (by simp)] at this
    have hz : zpow h₁ h₂ hq 0 = mk h₁ h₂ (1 : MvPolynomial (Fin m) k) (one_mem _) := ext (by simp)
    simpa [hz] using this
  rw [← e y, ← e y']
  exact congrArg _ h

/-- Left whiskering with `M` is faithful. -/
theorem whiskerLeft_injective (hb0 : 0 < b) {N' : Rinv k m J₂ ⟶ B} {f g : N ⟶ N'}
    (h : ringBimod k h₁ h₂ ◁ f = ringBimod k h₁ h₂ ◁ g) : f = g := by
  apply GrBimod.hom_ext_apply
  intro y
  apply tmul_one_injective (h₁ := h₁) (h₂ := h₂) hq hb N' hb0
  have := congrArg (fun φ => φ.toLin (tmul (mk h₁ h₂ (1 : MvPolynomial (Fin m) k) (one_mem _)) y)) h
  simpa only [GrAlg.whiskerLeft_toLin_tmul] using this

theorem whiskerLeft_eq_zero (hb0 : 0 < b) {N' : Rinv k m J₂ ⟶ B} {f : N ⟶ N'}
    (h : ringBimod k h₁ h₂ ◁ f = 0) : f = 0 := by
  apply GrBimod.hom_ext_apply
  intro y
  apply tmul_one_injective (h₁ := h₁) (h₂ := h₂) hq hb N' hb0
  have := congrArg (fun φ => φ.toLin (tmul (mk h₁ h₂ (1 : MvPolynomial (Fin m) k) (one_mem _)) y)) h
  simp only [GrAlg.whiskerLeft_toLin_tmul] at this
  simp only [this, GrBimod.zero_toLin', LinearMap.zero_apply, tmul_zero_right]

omit [IsDomain k] in
/-- The relation (6.1): `ξ^b ⊗ y = ∑_{r<b} (-1)^{b-r+1} ξ^r ⊗ e_{b-r}(Y) y`, `Y` the
`J₂`-block of `q`. -/
theorem tmul_zpow_card (y : N) :
    tmul (zpow h₁ h₂ hq b) y = ∑ r : Fin b, ((-1 : k) ^ (b - r + 1)) •
      tmul (zpow h₁ h₂ hq r) (N.lact (Rinv.esymm J₂ q (b - r)) y) := by
  have e : zpow h₁ h₂ hq b = ∑ r : Fin b, ((-1 : k) ^ (b - r + 1)) •
      (ringBimod k h₁ h₂).ract (Rinv.esymm J₂ q (b - r)) (zpow h₁ h₂ hq r) := by
    apply ext
    simp only [val_sum, val_smul, val_ract, val_zpow, Rinv.coe_esymm]
    subst hb
    rw [distinguished_pow_eq (self_mem_blockOf J₂ q)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_eq_C_mul, map_pow, map_neg, map_one]
    ring
  rw [e]
  simp only [tmul_sum_left, tmul_smul_left, tmul_ract]

end ringBimod

/-! ### The data of a step -/

namespace StepRel

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : StepRel i μ ν)

/-- The position of the distinguished variable `ξ_i = x_{k_i(μ)+1}`. -/
def q : Fin m := xi μ i hs.pos

/-- `Y`: the `(i+1)`-st block of `μ` (first variable `ξ`, size `μ_{i+1}`). -/
noncomputable def Yb : Finset (Fin m) := blockOf (L μ) hs.q

/-- `Z`: the `i`-th block of `ν` (last variable `ξ`, size `μ_i + 1`). -/
noncomputable def Zb : Finset (Fin m) := blockOf (L ν) hs.q

/-- `X = Z \ {ξ}`: the `i`-th block of `μ` (size `μ_i`). -/
noncomputable def Xb : Finset (Fin m) := hs.Zb.erase hs.q

lemma singlesOut_mu : SinglesOut (L μ) (L ν ∩ L μ) hs.q := by
  have := singlesOut_right μ i hs.pos
  rw [Jplus, ← hs.eq_addAlpha, Set.inter_comm] at this
  exact this

lemma singlesOut_mu' : SinglesOut (L μ) (L μ ∩ L ν) hs.q := by
  rw [Set.inter_comm]; exact hs.singlesOut_mu

lemma singlesOut_nu : SinglesOut (L ν) (L μ ∩ L ν) hs.q := by
  have := singlesOut_left μ i hs.pos
  rw [Jplus, ← hs.eq_addAlpha] at this
  exact this

lemma singlesOut_nu' : SinglesOut (L ν) (L ν ∩ L μ) hs.q := by
  rw [Set.inter_comm]; exact hs.singlesOut_nu

lemma card_Yb : hs.Yb.card = μ.1 i.succ := card_right μ i hs.pos

lemma card_Zb : hs.Zb.card = μ.1 i.castSucc + 1 := by
  have := card_left μ i hs.pos
  rw [← hs.eq_addAlpha] at this
  exact this

lemma q_mem_Zb : hs.q ∈ hs.Zb := self_mem_blockOf _ _

lemma q_mem_Yb : hs.q ∈ hs.Yb := self_mem_blockOf _ _

lemma q_notMem_Xb : hs.q ∉ hs.Xb := Finset.notMem_erase _ _

lemma insert_Xb : insert hs.q hs.Xb = hs.Zb := Finset.insert_erase hs.q_mem_Zb

lemma card_Xb : hs.Xb.card = μ.1 i.castSucc := by
  rw [Xb, Finset.card_erase_of_mem hs.q_mem_Zb, card_Zb]; rfl

/-- Symmetric polynomials of `Y \ {ξ}` are invariant under the blocks of the other weight;
the general statement. -/
lemma esymmOn_erase_mem_aux {J J' : Set (Fin (m - 1))} {q : Fin m}
    (h : SinglesOut J (J ∩ J') q) (h' : SinglesOut J' (J ∩ J') q) (r : ℕ) :
    (esymmOn ((blockOf J q).erase q) r : MvPolynomial (Fin m) k) ∈ invariants k m J' := by
  -- elements of `blockOf J q \ {q}` stay there under `J'`-block-preserving permutations
  have key : ∀ x y, x ∈ (blockOf J q).erase q → SameBlock J' x y → y ∈ (blockOf J q).erase q := by
    intro x y hx hxy
    rw [Finset.mem_erase, mem_blockOf] at hx
    have hy : y ≠ q := by
      rintro rfl
      have h1 : SameBlock (J ∩ J') x y := SameBlock.inter_iff.2 ⟨hx.2.symm, hxy⟩
      exact hx.1 (((h x y).1 h1).2.2 rfl)
    have h1 : SameBlock (J ∩ J') x y := (h' x y).2 ⟨hxy, by simp [hx.1, hy]⟩
    rw [Finset.mem_erase, mem_blockOf]
    exact ⟨hy, hx.2.trans (h1.mono Set.inter_subset_left)⟩
  rw [mem_invariants_iff_perm]
  intro σ hσ
  rw [rename_esymmOn]
  congr 1
  ext y
  rw [Finset.mem_map_equiv]
  constructor
  · intro hy
    have := key _ _ hy (hσ (σ.symm y))
    simpa using this
  · intro hy
    have h2 := (hσ (σ.symm y)).symm
    rw [Equiv.apply_symm_apply] at h2
    exact key _ _ hy h2

lemma esymmOn_Xb_mem (r : ℕ) : (esymmOn hs.Xb r : MvPolynomial (Fin m) k) ∈ invariants k m (L μ) :=
  esymmOn_erase_mem_aux hs.singlesOut_nu' hs.singlesOut_mu r

lemma esymmOn_Yb_erase_mem (r : ℕ) :
    (esymmOn (hs.Yb.erase hs.q) r : MvPolynomial (Fin m) k) ∈ invariants k m (L ν) :=
  esymmOn_erase_mem_aux hs.singlesOut_mu' hs.singlesOut_nu r

lemma esymmOn_Zb_mem (r : ℕ) : (esymmOn hs.Zb r : MvPolynomial (Fin m) k) ∈ invariants k m (L ν) :=
  esymmOn_blockOf_mem_invariants _ _ r

lemma esymmOn_Yb_mem (r : ℕ) : (esymmOn hs.Yb r : MvPolynomial (Fin m) k) ∈ invariants k m (L μ) :=
  esymmOn_blockOf_mem_invariants _ _ r

lemma hsymmOn_Zb_mem (r : ℕ) : (hsymmOn hs.Zb r : MvPolynomial (Fin m) k) ∈ invariants k m (L ν) :=
  hsymmOn_blockOf_mem_invariants _ _ r

lemma X_mem_E : (X hs.q : MvPolynomial (Fin m) k) ∈ invariants k m (L ν ∩ L μ) :=
  hs.singlesOut_mu.X_mem k

lemma X_mem_F : (X hs.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μ ∩ L ν) :=
  hs.singlesOut_nu.X_mem k

lemma mem_E_of_mu {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L μ)) :
    f ∈ invariants k m (L ν ∩ L μ) := invariants_antitone Set.inter_subset_right hf

lemma mem_E_of_nu {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L ν)) :
    f ∈ invariants k m (L ν ∩ L μ) := invariants_antitone Set.inter_subset_left hf

lemma mem_F_of_mu {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L μ)) :
    f ∈ invariants k m (L μ ∩ L ν) := invariants_antitone Set.inter_subset_left hf

lemma mem_F_of_nu {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L ν)) :
    f ∈ invariants k m (L μ ∩ L ν) := invariants_antitone Set.inter_subset_right hf

lemma mem_F_iff {f : MvPolynomial (Fin m) k} :
    f ∈ invariants k m (L μ ∩ L ν) ↔ f ∈ invariants k m (L ν ∩ L μ) := by
  rw [Set.inter_comm]

end StepRel

/-! ### Auxiliary identities on symmetric polynomials -/

section SymAux

variable {k : Type u} [CommRing k] {m : ℕ}

lemma esymmOn_eq_zero_of_card_lt (T : Finset (Fin m)) {r : ℕ} (hr : T.card < r) :
    (esymmOn T r : MvPolynomial (Fin m) k) = 0 := by
  simp [esymmOn, Finset.powersetCard_eq_empty.2 hr]

/-- Vieta, in the form `ξ^{c+|T|} = ∑_{j<|T|} (-1)^j e_{j+1}(T) ξ^{c+|T|-1-j}` for `ξ = X q`,
`q ∈ T`. -/
lemma X_pow_add_card {T : Finset (Fin m)} {q : Fin m} (hq : q ∈ T) (c : ℕ) :
    (X q : MvPolynomial (Fin m) k) ^ (c + T.card) =
      ∑ j ∈ Finset.range T.card, (-1) ^ j * esymmOn T (j + 1) * X q ^ (c + T.card - 1 - j) := by
  have h0 : ∏ y ∈ T, ((X q : MvPolynomial (Fin m) k) - X y) = 0 :=
    Finset.prod_eq_zero hq (sub_self _)
  rw [prod_sub_X_eq_sum_esymmOn, Finset.sum_range_succ'] at h0
  simp only [pow_zero, esymmOn_zero, one_mul, Nat.sub_zero] at h0
  have h1 : (X q : MvPolynomial (Fin m) k) ^ T.card =
      ∑ j ∈ Finset.range T.card, (-1) ^ j * esymmOn T (j + 1) * X q ^ (T.card - 1 - j) := by
    rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, ← h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show T.card - (j + 1) = T.card - 1 - j by omega, pow_succ]
    ring
  rw [pow_add, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show c + T.card - 1 - j = c + (T.card - 1 - j) by omega, pow_add]
  ring

/-- The recursion `h_{M+1} = ∑_{j ≤ M} (-1)^j e_{j+1} h_{M-j}`. -/
lemma hsymmOn_succ_eq (T : Finset (Fin m)) (M : ℕ) :
    (hsymmOn T (M + 1) : MvPolynomial (Fin m) k) =
      ∑ j ∈ Finset.range (M + 1), (-1) ^ j * esymmOn T (j + 1) * hsymmOn T (M - j) := by
  have h0 := sum_neg_one_pow_esymmOn_mul_hsymmOn (k := k) T (r := M + 1) (by omega)
  rw [Finset.sum_range_succ'] at h0
  simp only [pow_zero, esymmOn_zero, one_mul, Nat.sub_zero] at h0
  rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, ← h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show M + 1 - (j + 1) = M - j by omega, pow_succ]
  ring

/-- Extending a sum over `range n` by zero terms. -/
lemma sum_range_eq_of_eq_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n N : ℕ} (hn : n ≤ N)
    (h : ∀ j, n ≤ j → j < N → f j = 0) :
    ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range N, f j := by
  refine Finset.sum_subset (Finset.range_subset_range.2 hn) fun j hj hj' => ?_
  rw [Finset.mem_range] at hj hj'
  exact h j (by omega) hj

/-- `∑_{j ≤ r} (-1)^j e_j(X) h_{r-j}(X ∪ {ξ}) = ξ^r`. -/
lemma sum_esymmOn_mul_hsymmOn_insert {T : Finset (Fin m)} {q : Fin m} (hq : q ∉ T) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
      (-1) ^ j * (esymmOn T j : MvPolynomial (Fin m) k) * hsymmOn (insert q T) (r - j) =
      X q ^ r := by
  have h1 : (PowerSeries.mk fun j => (-1) ^ j * (esymmOn T j : MvPolynomial (Fin m) k)) *
      (PowerSeries.mk fun r => (hsymmOn (insert q T) r : MvPolynomial (Fin m) k)) =
      PowerSeries.mk fun n => (X q : MvPolynomial (Fin m) k) ^ n := by
    rw [mk_esymmOn, mk_hsymmOn, Finset.prod_insert hq, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm, geom_mul_one_sub], mul_one]
  have h2 := congrArg (PowerSeries.coeff r) h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simpa using h2

end SymAux

/-! ### Dots, trace and counit -/

namespace KLLocal

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : StepRel i μ ν)

open ringBimod

/-- The element `ξ^p` of `E_i(μ) = Bim k μ ν`. -/
noncomputable def zE (p : ℕ) : Bim k μ ν :=
  ringBimod.mk _ _ (X hs.q ^ p) (pow_mem hs.X_mem_E p)

/-- The element `ξ^p` of `F_i(ν) = Bim k ν μ`. -/
noncomputable def zF (p : ℕ) : Bim k ν μ :=
  ringBimod.mk _ _ (X hs.q ^ p) (pow_mem hs.X_mem_F p)

/-- The element `e_j(X)` of `E_i(μ) = Bim k μ ν`, `X` the `i`-th block of `μ`. -/
noncomputable def eXE (j : ℕ) : Bim k μ ν :=
  ringBimod.mk _ _ (esymmOn hs.Xb j) (StepRel.mem_E_of_mu (hs.esymmOn_Xb_mem j))

/-- The element `e_j(X)` of `F_i(ν) = Bim k ν μ`. -/
noncomputable def eXF (j : ℕ) : Bim k ν μ :=
  ringBimod.mk _ _ (esymmOn hs.Xb j) (StepRel.mem_F_of_mu (hs.esymmOn_Xb_mem j))

/-- The dot on `E_i(μ)`: multiplication by the distinguished variable `ξ_i` (degree `2`). -/
noncomputable def dotE : Bim k μ ν ⟶ Bim k μ ν :=
  GrBimod.mulHom _ _ (Rinv.X hs.q hs.X_mem_E) 2 (Rinv.X_mem_deg _ _)

/-- The dot on `F_i(ν)`: multiplication by `ξ'_i = ξ_i` (degree `2`). -/
noncomputable def dotF : Bim k ν μ ⟶ Bim k ν μ :=
  GrBimod.mulHom _ _ (Rinv.X hs.q hs.X_mem_F) 2 (Rinv.X_mem_deg _ _)

@[simp] lemma val_dotE (x : Bim k μ ν) : val ((dotE hs).toLin x) = X hs.q * val x := rfl

@[simp] lemma val_dotF (x : Bim k ν μ) : val ((dotF hs).toLin x) = X hs.q * val x := rfl

lemma dotE_isHomogeneous : (dotE (k := k) hs).IsHomogeneous 2 :=
  GrBimod.mulHom_isHomogeneous _ _ _ _ _

lemma dotF_isHomogeneous : (dotF (k := k) hs).IsHomogeneous 2 :=
  GrBimod.mulHom_isHomogeneous _ _ _ _ _

lemma val_mul_mem (x : Bim k μ ν) (y : Bim k ν μ) :
    val x * val y ∈ invariants k m (L ν ∩ L μ) :=
  mul_mem (val_mem x) (StepRel.mem_F_iff.1 (val_mem y))

variable [IsDomain k]

/-- The trace `tr : R^{L(ν) ∩ L(μ)} → R^{L(ν)}` on polynomials: the coefficient of `ξ^a` in the
expansion `f = ∑_{r ≤ a} c_r ξ^r`, `c_r ∈ R^{L(ν)}` (Prop. 5.1, left basis of `E_i(μ)`). -/
noncomputable def trP (f : MvPolynomial (Fin m) k) : MvPolynomial (Fin m) k :=
  coeffs (L ν) (L ν ∩ L μ) hs.q (μ.1 i.castSucc + 1) f ⟨μ.1 i.castSucc, Nat.lt_succ_self _⟩

lemma trP_mem (f : MvPolynomial (Fin m) k) : trP hs f ∈ invariants k m (L ν) := coeffs_mem _ _

lemma trP_add {f g : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L ν ∩ L μ))
    (hg : g ∈ invariants k m (L ν ∩ L μ)) : trP hs (f + g) = trP hs f + trP hs g := by
  simp only [trP, coeffs_add hs.singlesOut_nu' hs.card_Zb hf hg, Pi.add_apply]

lemma trP_mul_left {s f : MvPolynomial (Fin m) k} (hsν : s ∈ invariants k m (L ν))
    (hf : f ∈ invariants k m (L ν ∩ L μ)) : trP hs (s * f) = s * trP hs f := by
  simp only [trP, coeffs_mul_left hs.singlesOut_nu' hs.card_Zb hsν hf, Pi.smul_apply, smul_eq_mul]

lemma trP_smul (c : k) {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L ν ∩ L μ)) :
    trP hs (c • f) = c • trP hs f := by
  simp only [trP, coeffs_smul hs.singlesOut_nu' hs.card_Zb c hf, Pi.smul_apply]

lemma trP_zero : trP hs (0 : MvPolynomial (Fin m) k) = 0 := by
  simp only [trP, coeffs_zero hs.singlesOut_nu' hs.card_Zb, Pi.zero_apply]

lemma trP_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) k)
    (hf : ∀ i ∈ s, f i ∈ invariants k m (L ν ∩ L μ)) :
    trP hs (∑ i ∈ s, f i) = ∑ i ∈ s, trP hs (f i) := by
  simp only [trP, coeffs_sum hs.singlesOut_nu' hs.card_Zb s f hf, Finset.sum_apply]

lemma trP_X_pow_of_le {r : ℕ} (hr : r ≤ μ.1 i.castSucc) :
    trP hs (X hs.q ^ r : MvPolynomial (Fin m) k) = if r = μ.1 i.castSucc then 1 else 0 := by
  have := coeffs_X_pow (k := k) hs.singlesOut_nu' hs.card_Zb ⟨r, by omega⟩
  simp only at this
  rw [trP, this]
  dsimp only
  by_cases h : r = μ.1 i.castSucc
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (congrArg Fin.val h').symm

/-- `tr` maps degree `d` to degree `d - 2a`. -/
lemma trP_mem_polyDeg {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L ν ∩ L μ)) {d : ℤ}
    (hd : f ∈ polyDeg k m d) : trP hs f ∈ polyDeg k m (d - 2 * (μ.1 i.castSucc : ℕ)) :=
  coeffs_mem_polyDeg hs.singlesOut_nu' hs.card_Zb hf hd _

/-- **The trace of the powers of `ξ`**: `tr (ξ^r) = h_{r-a}(Z)`, where `Z = X ∪ {ξ}` is the `i`-th
block of `ν` and `h_{<0} = 0`. -/
theorem trP_X_pow (r : ℕ) :
    trP hs (X hs.q ^ r : MvPolynomial (Fin m) k) =
      if μ.1 i.castSucc ≤ r then hsymmOn hs.Zb (r - μ.1 i.castSucc) else 0 := by
  set a := μ.1 i.castSucc with ha
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  by_cases hr : r ≤ a
  · rw [trP_X_pow_of_le hs hr]
    by_cases hra : r = a
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), hra, Nat.sub_self, hsymmOn_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨c, rfl⟩ : ∃ c, r = c + (a + 1) := ⟨r - (a + 1), by omega⟩
    have hZ := hs.card_Zb
    have hX := X_pow_add_card (k := k) hs.q_mem_Zb c
    rw [hZ] at hX
    rw [hX, trP_sum hs _ _ fun j _ => mul_mem (StepRel.mem_E_of_nu (mul_mem (pow_mem (neg_mem
      (one_mem _)) _) (hs.esymmOn_Zb_mem _))) (pow_mem hs.X_mem_E _)]
    rw [ite_eq_left (by omega), show c + (a + 1) - a = c + 1 by omega, hsymmOn_succ_eq]
    have e1 : ∀ j ∈ Finset.range (a + 1), trP hs ((-1 : MvPolynomial (Fin m) k) ^ j * esymmOn hs.Zb (j + 1) *
        X hs.q ^ (c + (a + 1) - 1 - j)) = (-1) ^ j * esymmOn hs.Zb (j + 1) *
          (if j ≤ c then hsymmOn hs.Zb (c - j) else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [trP_mul_left hs (mul_mem (pow_mem (neg_mem (one_mem _)) _) (hs.esymmOn_Zb_mem _))
        (pow_mem hs.X_mem_E _), ih _ (by omega)]
      congr 1
      by_cases hjc : j ≤ c
      · rw [ite_eq_left (by omega), ite_eq_left hjc, show c + (a + 1) - 1 - j - a = c - j by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hjc]
    rw [Finset.sum_congr rfl e1]
    have e2 : ∑ j ∈ Finset.range (c + 1), (-1) ^ j * esymmOn hs.Zb (j + 1) * hsymmOn hs.Zb (c - j)
        = ∑ j ∈ Finset.range (c + 1), (-1) ^ j * esymmOn hs.Zb (j + 1) *
          (if j ≤ c then hsymmOn hs.Zb (c - j) else (0 : MvPolynomial (Fin m) k)) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj; rw [ite_eq_left (by omega)]
    rw [e2, sum_range_eq_of_eq_zero _ (show a + 1 ≤ a + 1 + (c + 1) by omega) (fun j hj _ => by
        rw [esymmOn_eq_zero_of_card_lt _ (by omega), mul_zero, zero_mul]),
      sum_range_eq_of_eq_zero _ (show c + 1 ≤ a + 1 + (c + 1) by omega) (fun j hj _ => by
        rw [ite_eq_right (by omega), mul_zero])]

/-- The trace as a map `R^{L(ν) ∩ L(μ)} → R^{L(ν)}`. -/
noncomputable def tr (x : Bim k μ ν) : Rinv k m (L ν) := Rinv.mk (trP hs (val x)) (trP_mem hs _)

@[simp] lemma coe_tr (x : Bim k μ ν) : Rinv.toPoly (tr hs x) = trP hs (val x) := rfl

/-- The bilinear map `(c, c') ↦ tr (c c')`. -/
noncomputable def capBilin : Bim k μ ν →ₗ[k] Bim k ν μ →ₗ[k] Rinv k m (L ν) :=
  LinearMap.mk₂ k (fun x y => Rinv.mk (trP hs (val x * val y)) (trP_mem hs _))
    (fun x x' y => Rinv.ext (by
      simp only [val_add, add_mul, Rinv.coe_mk, Rinv.coe_add]
      exact trP_add hs (val_mul_mem x y) (val_mul_mem x' y)))
    (fun c x y => Rinv.ext (by
      simp only [val_smul, smul_mul_assoc, Rinv.coe_mk, Rinv.coe_smul]
      exact trP_smul hs c (val_mul_mem x y)))
    (fun x y y' => Rinv.ext (by
      simp only [val_add, mul_add, Rinv.coe_mk, Rinv.coe_add]
      exact trP_add hs (val_mul_mem x y) (val_mul_mem x y')))
    (fun c x y => Rinv.ext (by
      simp only [val_smul, mul_smul_comm, Rinv.coe_mk, Rinv.coe_smul]
      exact trP_smul hs c (val_mul_mem x y)))

@[simp] lemma coe_capBilin (x : Bim k μ ν) (y : Bim k ν μ) :
    Rinv.toPoly (capBilin hs x y) = trP hs (val x * val y) := rfl

/-- The counit as a `k`-linear map `E_i(μ) ⊗_{R^{L(μ)}} F_i(ν) → R^{L(ν)}`. -/
noncomputable def capLin : GrBimod.tensor (Bim k μ ν) (Bim k ν μ) →ₗ[k] Rinv k m (L ν) :=
  GrBimod.lift (capBilin hs) fun b x y => Rinv.ext (by
    simp only [coe_capBilin, val_ract, val_lact, mul_assoc])

@[simp] lemma capLin_tmul (x : Bim k μ ν) (y : Bim k ν μ) :
    capLin hs (GrBimod.tmul x y) = capBilin hs x y := rfl

lemma capLin_isBimodMap :
    GrBimod.IsBimodMap (GrBimod.tensor (Bim k μ ν) (Bim k ν μ)) (GrBimod.regular' _)
      (capLin hs) := by
  constructor
  · intro a t
    induction t using GrBimod.tensor_induction with
    | tmul x y =>
      rw [GrBimod.tensor_lact_tmul, capLin_tmul, capLin_tmul, GrBimod.regular'_lact]
      apply Rinv.ext
      simp only [coe_capBilin, val_lact, Rinv.coe_mul, mul_assoc]
      exact trP_mul_left hs (Rinv.coe_mem a) (val_mul_mem x y)
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', ← map_add, ← map_add]
    | zero => rw [map_zero, map_zero, map_zero]
  · intro b t
    induction t using GrBimod.tensor_induction with
    | tmul x y =>
      rw [GrBimod.tensor_ract_tmul, capLin_tmul, capLin_tmul, GrBimod.regular'_ract]
      apply Rinv.ext
      simp only [coe_capBilin, val_ract, Rinv.coe_mul]
      rw [← mul_assoc, mul_comm _ (Rinv.toPoly b)]
      exact trP_mul_left hs (Rinv.coe_mem b) (val_mul_mem x y)
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', ← map_add, ← map_add]
    | zero => rw [map_zero, map_zero, map_zero]

lemma capLin_isHomogeneous :
    GrBimod.IsHomogeneousOfDegree (GrBimod.tensor (Bim k μ ν) (Bim k ν μ)) (GrBimod.regular' _)
      (capLin hs) (-(2 * (μ.1 i.castSucc : ℤ))) := by
  refine GrBimod.isHomogeneousOfDegree_of_tmul _ _ fun d e x y hx hy => ?_
  rw [capLin_tmul]
  show Rinv.toPoly (capBilin hs x y) ∈ polyDeg k m _
  rw [coe_capBilin]
  have := trP_mem_polyDeg hs (val_mul_mem x y) (d := d + e)
    (IsWeightedHomogeneous.mul (ringBimod.mem_deg.1 hx) (ringBimod.mem_deg.1 hy))
  convert this using 2
  ring

/-- **The counit** `𝕍(ε_i 1_ν) : E_i(μ) ⊗_{R^{L(μ)}} F_i(ν) → R^{L(ν)}`, `c ⊗ c' ↦ tr (c c')`,
homogeneous of degree `-2 μ_i` (for the unshifted bimodules). -/
noncomputable def capLocal : Bim k μ ν ≫ Bim k ν μ ⟶ 𝟙 (Rinv k m (L ν)) :=
  GrBimod.Hom.ofHomogeneous (capLin hs) _ (capLin_isBimodMap hs) (capLin_isHomogeneous hs)

lemma capLocal_isHomogeneous :
    (capLocal (k := k) hs).IsHomogeneous (-(2 * (μ.1 i.castSucc : ℤ))) :=
  capLin_isHomogeneous hs

lemma coe_capLocal_tmul (x : Bim k μ ν) (y : Bim k ν μ) :
    Rinv.toPoly ((capLocal hs).toLin (GrBimod.tmul x y)) = trP hs (val x * val y) := rfl

/-- **The paper's formula for the counit**: `ξ^p ⊗ ξ'^q ↦ h_{p+q+1-ν_i}(Z) = h_{p+q-a}(Z)`. -/
theorem capLocal_zE_zF (p p' : ℕ) :
    Rinv.toPoly ((capLocal (k := k) hs).toLin (GrBimod.tmul (zE hs p) (zF hs p'))) =
      if μ.1 i.castSucc ≤ p + p' then hsymmOn hs.Zb (p + p' - μ.1 i.castSucc) else 0 := by
  rw [coe_capLocal_tmul, zE, zF, val_mk, val_mk, ← pow_add, trP_X_pow]

/-! ### Tensoring with `E_i(μ)` and `F_i(ν)` -/

section TensorBases

open GrBimod

variable {B : GrAlg k}

omit [IsDomain k] in
lemma zE_zero : zE (k := k) hs 0 = ringBimod.mk _ _ 1 (one_mem _) := ringBimod.ext (by simp [zE])

omit [IsDomain k] in
lemma zF_zero : zF (k := k) hs 0 = ringBimod.mk _ _ 1 (one_mem _) := ringBimod.ext (by simp [zF])

/-- **Right basis of `E_i(μ) ⊗ N`** (existence): every element of `E_i(μ) ⊗_{R^{L(μ)}} N` is
`∑_{r < μ_{i+1}} ξ^r ⊗ y_r`. -/
theorem E_tensor_exists (N : Rinv k m (L μ) ⟶ B) (t : (Bim k μ ν ≫ N).carrier) :
    ∃ y : Fin (μ.1 i.succ) → N, t = ∑ r : Fin (μ.1 i.succ), tmul (zE hs r) (y r) :=
  ringBimod.tensor_exists hs.singlesOut_mu hs.card_Yb N t

/-- **Right basis of `E_i(μ) ⊗ N`** (uniqueness). -/
theorem E_tensor_unique (N : Rinv k m (L μ) ⟶ B) (y y' : Fin (μ.1 i.succ) → N)
    (h : ∑ r : Fin (μ.1 i.succ), tmul (zE hs r) (y r) =
      ∑ r : Fin (μ.1 i.succ), tmul (zE hs r) (y' r)) : y = y' :=
  ringBimod.tensor_unique hs.singlesOut_mu hs.card_Yb N y y' h

/-- `y ↦ 1 ⊗ y` is injective on `N → E_i(μ) ⊗ N`. -/
theorem E_tmul_one_injective (N : Rinv k m (L μ) ⟶ B) :
    Function.Injective fun y : N => tmul (zE hs 0) y := by
  rw [zE_zero]
  exact ringBimod.tmul_one_injective hs.singlesOut_mu hs.card_Yb N hs.pos

include hs in
/-- Left whiskering with `E_i(μ)` is faithful. -/
theorem E_whiskerLeft_injective {N N' : Rinv k m (L μ) ⟶ B} {f g : N ⟶ N'}
    (h : Bim k μ ν ◁ f = Bim k μ ν ◁ g) : f = g :=
  ringBimod.whiskerLeft_injective hs.singlesOut_mu hs.card_Yb N hs.pos h

include hs in
theorem E_whiskerLeft_eq_zero {N N' : Rinv k m (L μ) ⟶ B} {f : N ⟶ N'}
    (h : Bim k μ ν ◁ f = 0) : f = 0 :=
  ringBimod.whiskerLeft_eq_zero hs.singlesOut_mu hs.card_Yb N hs.pos h

omit [IsDomain k] in
/-- **Relation (6.1)** in `E_i(μ) ⊗ N`: `ξ^b ⊗ y = ∑_{r<b} (-1)^{b-r+1} ξ^r ⊗ e_{b-r}(Y) y`, with
`b = μ_{i+1}` and `Y` the `(i+1)`-st block of `μ`. -/
theorem E_tmul_pow_card (N : Rinv k m (L μ) ⟶ B) (y : N) :
    tmul (zE hs (μ.1 i.succ)) y = ∑ r : Fin (μ.1 i.succ), ((-1 : k) ^ (μ.1 i.succ - r + 1)) •
      tmul (zE hs r) (N.lact (Rinv.esymm (L μ) hs.q (μ.1 i.succ - r)) y) :=
  ringBimod.tmul_zpow_card hs.singlesOut_mu hs.card_Yb N y

/-- **Right basis of `F_i(ν) ⊗ N`** (existence): basis `ξ^r`, `r < μ_i + 1 = ν_i`. -/
theorem F_tensor_exists (N : Rinv k m (L ν) ⟶ B) (t : (Bim k ν μ ≫ N).carrier) :
    ∃ y : Fin (μ.1 i.castSucc + 1) → N, t = ∑ r : Fin (μ.1 i.castSucc + 1), tmul (zF hs r) (y r) :=
  ringBimod.tensor_exists hs.singlesOut_nu hs.card_Zb N t

/-- **Right basis of `F_i(ν) ⊗ N`** (uniqueness). -/
theorem F_tensor_unique (N : Rinv k m (L ν) ⟶ B) (y y' : Fin (μ.1 i.castSucc + 1) → N)
    (h : ∑ r : Fin (μ.1 i.castSucc + 1), tmul (zF hs r) (y r) =
      ∑ r : Fin (μ.1 i.castSucc + 1), tmul (zF hs r) (y' r)) : y = y' :=
  ringBimod.tensor_unique hs.singlesOut_nu hs.card_Zb N y y' h

theorem F_tmul_one_injective (N : Rinv k m (L ν) ⟶ B) :
    Function.Injective fun y : N => tmul (zF hs 0) y := by
  rw [zF_zero]
  exact ringBimod.tmul_one_injective hs.singlesOut_nu hs.card_Zb N (Nat.succ_pos _)

include hs in
/-- Left whiskering with `F_i(ν)` is faithful. -/
theorem F_whiskerLeft_injective {N N' : Rinv k m (L ν) ⟶ B} {f g : N ⟶ N'}
    (h : Bim k ν μ ◁ f = Bim k ν μ ◁ g) : f = g :=
  ringBimod.whiskerLeft_injective hs.singlesOut_nu hs.card_Zb N (Nat.succ_pos _) h

include hs in
theorem F_whiskerLeft_eq_zero {N N' : Rinv k m (L ν) ⟶ B} {f : N ⟶ N'}
    (h : Bim k ν μ ◁ f = 0) : f = 0 :=
  ringBimod.whiskerLeft_eq_zero hs.singlesOut_nu hs.card_Zb N (Nat.succ_pos _) h

omit [IsDomain k] in
/-- **Relation (6.1)** in `F_i(ν) ⊗ N`, for the block `Z = X ∪ {ξ}` of size `a + 1`. -/
theorem F_tmul_pow_card (N : Rinv k m (L ν) ⟶ B) (y : N) :
    tmul (zF hs (μ.1 i.castSucc + 1)) y = ∑ r : Fin (μ.1 i.castSucc + 1),
      ((-1 : k) ^ (μ.1 i.castSucc + 1 - r + 1)) •
      tmul (zF hs r) (N.lact (Rinv.esymm (L ν) hs.q (μ.1 i.castSucc + 1 - r)) y) :=
  ringBimod.tmul_zpow_card hs.singlesOut_nu hs.card_Zb N y

end TensorBases

end KLLocal

end CatSW
