/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Data.Finsupp.Basic

/-!
# Freeness over `ℤ[v, v⁻¹]` from a `ℤ`-basis permuted freely by `v`

Let `M` be a module over `𝒜 = ℤ[v, v⁻¹]` (`LaurentPolynomial ℤ`, with `v = T 1`) and let
`b : Basis ι ℤ M` be a `ℤ`-basis such that every `v ^ t` permutes the basis:
`T t • b i = b (σ t i)`.  If the induced action of `ℤ` on `ι` is free (`σ t i = i → t = 0`), then
`M` is a free `𝒜`-module, with basis indexed by the `ℤ`-orbits in `ι` (a basis vector is any
chosen representative of the orbit).

This is the algebraic step "`K_0` is free over `𝒜` since no indecomposable object is isomorphic
to a nontrivial shift of itself" of the paper (Section 7.2, proof of Lemma 7.4).

## Main declarations

* `shiftSetoid b σ hσ`: the orbit relation `i ≈ j ↔ ∃ t, σ t i = j`;
* `basisOfShift b σ hσ hfree : Basis (Quotient (shiftSetoid b σ hσ)) (LaurentPolynomial ℤ) M`,
  with `basisOfShift_apply`;
* **`free_of_basis_shift`**: `Module.Free (LaurentPolynomial ℤ) M`.
-/

@[expose] public section

namespace CatSW.KrullSchmidt

open LaurentPolynomial Module

variable {M ι : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
  (b : Basis ι ℤ M) (σ : ℤ → ι → ι)
  (hσ : ∀ t i, (T t : LaurentPolynomial ℤ) • b i = b (σ t i))

section

include hσ

lemma shift_zero_apply (i : ι) : σ 0 i = i :=
  b.injective (by rw [← hσ, T_zero, one_smul])

lemma shift_shift_apply (s t : ℤ) (i : ι) : σ s (σ t i) = σ (s + t) i :=
  b.injective (by rw [← hσ, ← hσ, ← hσ, T_add, mul_smul])

lemma single_smul_basis (t c : ℤ) (i : ι) :
    (AddMonoidAlgebra.single t c : LaurentPolynomial ℤ) • b i = c • b (σ t i) := by
  rw [single_eq_C_mul_T, mul_smul, hσ, eq_intCast, Int.cast_smul_eq_zsmul]

/-- The orbit relation of the shift action: `i ≈ j ↔ ∃ t, σ t i = j`. -/
def shiftSetoid : Setoid ι where
  r i j := ∃ t, σ t i = j
  iseqv :=
    ⟨fun i => ⟨0, shift_zero_apply b σ hσ i⟩,
     fun {i j} ⟨t, h⟩ => ⟨-t, by
        rw [← h, shift_shift_apply b σ hσ, neg_add_cancel, shift_zero_apply b σ hσ]⟩,
     fun {i j l} ⟨s, h⟩ ⟨t, h'⟩ => ⟨t + s, by rw [← h', ← h, shift_shift_apply b σ hσ]⟩⟩

/-- Coefficients of `p • b i` off the orbit of `i` vanish. -/
lemma repr_smul_of_not_rel (p : LaurentPolynomial ℤ) {i j : ι} (h : ¬ ∃ t, σ t i = j) :
    b.repr (p • b i) j = 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_smul, map_add, Finsupp.add_apply, hp, hq, add_zero]
  | single t c =>
    classical
    rw [single_smul_basis b σ hσ, map_zsmul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    exact fun h' => absurd ⟨t, h'⟩ h

variable (hfree : ∀ t i, σ t i = i → t = 0)

include hfree in
lemma shift_injective (i : ι) {s t : ℤ} (h : σ s i = σ t i) : s = t := by
  have h1 := congrArg (σ (-t)) h
  rw [shift_shift_apply b σ hσ, shift_shift_apply b σ hσ, neg_add_cancel,
    shift_zero_apply b σ hσ] at h1
  have := hfree _ _ h1
  omega

include hfree in
/-- The coefficient of `b (σ t i)` in `p • b i` is the `t`-th coefficient of `p`. -/
lemma repr_smul_shift (p : LaurentPolynomial ℤ) (i : ι) (t : ℤ) :
    b.repr (p • b i) (σ t i) = p.coeff t := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_smul, map_add, Finsupp.add_apply, hp, hq]; rfl
  | single s c =>
    classical
    rw [single_smul_basis b σ hσ, map_zsmul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst; simp
    · have h1 : σ s i ≠ σ t i := fun h => hst (shift_injective b σ hσ hfree i h)
      simp [h1, hst]

include hfree in
/-- The `𝒜`-basis given by representatives of the shift orbits. -/
noncomputable def basisOfShift : Basis (Quotient (shiftSetoid b σ hσ)) (LaurentPolynomial ℤ) M :=
  Basis.mk (v := fun q => b q.out)
    (by
      classical
      rw [linearIndependent_iff']
      intro s g hg q₀ hq₀
      apply AddMonoidAlgebra.coeff_injective
      ext t
      have h := congrArg (fun x => b.repr x (σ t q₀.out)) hg
      simp only [map_sum, Finset.sum_apply', map_zero,
        Finsupp.zero_apply] at h
      rw [Finset.sum_eq_single q₀ ?_ (fun h => absurd hq₀ h), repr_smul_shift b σ hσ hfree] at h
      · exact h
      intro q _ hq
      apply repr_smul_of_not_rel b σ hσ
      rintro ⟨u, hu⟩
      apply hq
      rw [← Quotient.out_eq q, ← Quotient.out_eq q₀]
      apply Quotient.sound
      exact ⟨u, hu⟩ |> fun h => (shiftSetoid b σ hσ).trans h ((shiftSetoid b σ hσ).symm ⟨t, rfl⟩))
    (by
      have hb : ∀ i, b i ∈ Submodule.span (LaurentPolynomial ℤ)
          (Set.range fun q : Quotient (shiftSetoid b σ hσ) => b q.out) := by
        intro i
        obtain ⟨t, ht⟩ : (shiftSetoid b σ hσ) (Quotient.mk _ i).out i :=
          Quotient.exact (Quotient.out_eq _)
        rw [← ht, ← hσ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      intro x _
      have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
      have hle : Submodule.span ℤ (Set.range b) ≤ (Submodule.span (LaurentPolynomial ℤ)
          (Set.range fun q : Quotient (shiftSetoid b σ hσ) => b q.out)).restrictScalars ℤ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hb i
      exact hle hx)

include hfree in
lemma basisOfShift_apply (q : Quotient (shiftSetoid b σ hσ)) :
    basisOfShift b σ hσ hfree q = b q.out := by
  simp [basisOfShift]

include hfree in
/-- **Freeness over `𝒜`.** A `𝒜`-module with a `ℤ`-basis permuted freely by the powers of `v` is
a free `𝒜`-module. -/
theorem free_of_basis_shift : Module.Free (LaurentPolynomial ℤ) M :=
  Module.Free.of_basis (basisOfShift b σ hσ hfree)

end

end CatSW.KrullSchmidt
