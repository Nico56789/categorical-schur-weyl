/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# Finite-dimensional algebras without nontrivial idempotents are local

Let `A` be a (not necessarily commutative) finite-dimensional algebra over a field `k`.

* `exists_isIdempotentElem_of_finiteDimensional`: Fitting's lemma for left multiplications:
  for every `a : A` there is an idempotent `e` such that `e = 1` forces `a` nilpotent and
  `e = 0` forces `a` to be right invertible;
* `isUnit_of_mul_eq_one_of_finiteDimensional`: one-sided inverses are two-sided;
* `isUnit_or_isNilpotent_of_finiteDimensional`: if `A` has no idempotents other than `0` and
  `1`, every element is a unit or nilpotent;
* **`isLocalRing_of_finiteDimensional`**: a nonzero finite-dimensional algebra whose only
  idempotents are `0` and `1` is a local ring.

These are the algebraic inputs of the Krull–Schmidt theorem for `k`-linear categories with
finite-dimensional hom spaces (`KrullSchmidt/Existence.lean`).
-/

@[expose] public section

namespace CatSW.KrullSchmidt

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

include k in
/-- In a finite-dimensional algebra, a right inverse is a two-sided inverse. -/
lemma isUnit_of_mul_eq_one_of_finiteDimensional {a b : A} (hab : a * b = 1) : IsUnit a := by
  have hinj : Function.Injective (LinearMap.mulLeft k b) := by
    intro z z' h
    simp only [LinearMap.mulLeft_apply] at h
    calc z = a * b * z := by rw [hab, one_mul]
      _ = a * b * z' := by rw [mul_assoc, h, ← mul_assoc]
      _ = z' := by rw [hab, one_mul]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  simp only [LinearMap.mulLeft_apply] at hc
  have hac : a = c := by
    calc a = a * (b * c) := by rw [hc, mul_one]
      _ = c := by rw [← mul_assoc, hab, one_mul]
  subst hac
  exact ⟨⟨a, b, hab, hc⟩, rfl⟩

include k in
/-- **Fitting's lemma** for the left multiplication by `a` on `A`: there are `n ≥ 1` and an
idempotent `e` with `a ^ n * e = 0` and `1 - e ∈ a ^ n A`. -/
lemma exists_isIdempotentElem_of_finiteDimensional (a : A) :
    ∃ (n : ℕ) (e w : A), IsIdempotentElem e ∧ a ^ (n + 1) * e = 0 ∧
      a ^ (n + 1) * w = 1 - e := by
  obtain ⟨n, hn⟩ := ((LinearMap.mulLeft k a).eventually_isCompl_ker_pow_range_pow).exists_forall_of_atTop
  have hc := hn (n + 1) (by omega)
  rw [LinearMap.pow_mulLeft] at hc
  set f := LinearMap.mulLeft k (a ^ (n + 1))
  -- decompose `1 = x + y` with `x ∈ ker`, `y ∈ range`
  have h1 : (1 : A) ∈ LinearMap.ker f ⊔ LinearMap.range f := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨w, hw⟩ := hy
  simp only [LinearMap.mem_ker, f, LinearMap.mulLeft_apply] at hx hw
  -- `x - x * x = y * x` lies in `ker ⊓ range`
  have hker : x - x * x ∈ LinearMap.ker f := by
    simp only [LinearMap.mem_ker, f, LinearMap.mulLeft_apply, mul_sub, ← mul_assoc, hx,
      zero_mul, sub_zero]
  have hrange : x - x * x ∈ LinearMap.range f := by
    refine ⟨w * x, ?_⟩
    simp only [f, LinearMap.mulLeft_apply, ← mul_assoc, hw]
    have : y = 1 - x := by rw [← hxy]; abel
    rw [this, sub_mul, one_mul]
  have h0 : x - x * x = 0 := by
    have := hc.disjoint
    rw [Submodule.disjoint_def] at this
    exact this _ hker hrange
  refine ⟨n, x, w, (sub_eq_zero.1 h0).symm, hx, ?_⟩
  rw [hw, ← hxy]; abel

include k in
/-- In a finite-dimensional algebra whose only idempotents are `0` and `1`, every element is a
unit or nilpotent. -/
lemma isUnit_or_isNilpotent_of_finiteDimensional
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) (a : A) : IsUnit a ∨ IsNilpotent a := by
  obtain ⟨n, e, w, he, h0, hw⟩ := exists_isIdempotentElem_of_finiteDimensional k a
  rcases h e he with rfl | rfl
  · left
    rw [sub_zero, pow_succ', mul_assoc] at hw
    exact isUnit_of_mul_eq_one_of_finiteDimensional k hw
  · right
    exact ⟨n + 1, by simpa using h0⟩

include k in
/-- **A nonzero finite-dimensional algebra over a field whose only idempotents are `0` and `1` is
a local ring.** -/
theorem isLocalRing_of_finiteDimensional [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing A :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (isUnit_or_isNilpotent_of_finiteDimensional k h a).imp_right
      IsNilpotent.isUnit_one_sub

end CatSW.KrullSchmidt
