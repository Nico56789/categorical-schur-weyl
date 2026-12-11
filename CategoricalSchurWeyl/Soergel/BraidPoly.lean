/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLCrossingDiag

/-!
# Formal crossing operators and the braid relation (paper, Definition 4.2 (R3)(3))

The local crossings of the Khovanov–Lauda 2-representation (§5.2) act on the basis
`ξ^a ⊗ ξ^b` of a tensor product of two local bimodules by explicit formulas, valid for all
exponents.  Recording the exponents of a pure tensor `ξ^a ⊗ ξ^b ⊗ ξ^c` of three local bimodules as
the monomial `X₀^a X₁^b X₂^c` of the *formal* polynomial ring `k[X₀, X₁, X₂]` (one variable per
tensor position), a crossing acting on the positions `p < q` becomes the operator `opC i j p q`:

* `|i - j| > 1`: `f ↦ (p q)·f` (swap of the two positions);
* `j = i + 1`: `f ↦ -(p q)·f`;
* `j = i - 1`: `f ↦ (X_q - X_p) (p q)·f`;
* `i = j`: `f ↦ ∂ f = (f - (p q)·f) / (X_p - X_q)` (`divDiff q p`).

The main result `opC_braid` is the formal braid relation: for all colours `i, j, l`,
`opC j l 0 1 ∘ opC i l 1 2 ∘ opC i j 0 1 - opC i j 1 2 ∘ opC i l 0 1 ∘ opC j l 1 2 = c · id`
with `c = 1` if `i = l`, `j = i + 1`; `c = -1` if `i = l`, `j = i - 1`; `c = 0` otherwise.
This contains the nil-Hecke braid relation `∂₀₁ ∂₁₂ ∂₀₁ = ∂₁₂ ∂₀₁ ∂₁₂` (`divDiff_braid`).
-/

@[expose] public section

open MvPolynomial

namespace CatSW

universe u

namespace Braid

section Perm

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The transposition of the tensor positions `0, 1`. -/
abbrev s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The transposition of the tensor positions `1, 2`. -/
abbrev s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

@[simp] lemma s01_0 : s01 0 = 1 := rfl
@[simp] lemma s01_1 : s01 1 = 0 := rfl
@[simp] lemma s01_2 : s01 2 = 2 := rfl
@[simp] lemma s12_0 : s12 0 = 0 := rfl
@[simp] lemma s12_1 : s12 1 = 2 := rfl
@[simp] lemma s12_2 : s12 2 = 1 := rfl

@[simp] lemma swap10 : Equiv.swap (1 : Fin 3) 0 = s01 := Equiv.swap_comm _ _
@[simp] lemma swap21 : Equiv.swap (2 : Fin 3) 1 = s12 := Equiv.swap_comm _ _

lemma rename_rename_perm (σ τ : Equiv.Perm (Fin m)) (f : MvPolynomial (Fin m) k) :
    rename σ (rename τ f) = rename (σ * τ) f := by
  rw [rename_rename]; rfl

lemma rename_swap_swap (a b : Fin m) (f : MvPolynomial (Fin m) k) :
    rename (Equiv.swap a b) (rename (Equiv.swap a b) f) = f := by
  rw [rename_rename_perm, Equiv.swap_mul_self, Equiv.Perm.coe_one, rename_id_apply]

/-- The braid relation `s₀₁ s₁₂ s₀₁ = s₁₂ s₀₁ s₁₂` acting on polynomials. -/
lemma rename_braid (f : MvPolynomial (Fin 3) k) :
    rename s01 (rename s12 (rename s01 f)) = rename s12 (rename s01 (rename s12 f)) := by
  simp only [rename_rename_perm]
  congr 2
  ext x
  fin_cases x <;> rfl

end Perm

/-! ### Divided differences: conjugation and the nil-Hecke braid relation -/

section DivDiff

variable {k : Type u} [CommRing k] [IsDomain k] {m : ℕ}

/-- The result of a divided difference is symmetric. -/
lemma rename_swap_divDiff {a b : Fin m} (hab : a ≠ b) (f : MvPolynomial (Fin m) k) :
    rename (Equiv.swap a b) (divDiff a b f) = divDiff a b f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero (k := k) hab)
  have e := congrArg (rename (Equiv.swap a b)) (divDiff_spec a b f)
  rw [map_mul, map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    map_sub, rename_swap_swap] at e
  rw [divDiff_spec]
  linear_combination -e

/-- Conjugating a divided difference by a permutation: `σ ∂_{ab} σ⁻¹ = ∂_{σa σb}`. -/
lemma rename_divDiff_perm {a b : Fin m} (hab : a ≠ b) (σ : Equiv.Perm (Fin m))
    (f : MvPolynomial (Fin m) k) :
    rename σ (divDiff a b f) = divDiff (σ a) (σ b) (rename σ f) := by
  refine (divDiff_eq (fun h => hab (σ.injective h)) ?_).symm
  have e := congrArg (rename σ) (divDiff_spec a b f)
  rw [map_mul, map_sub, rename_X, rename_X, map_sub, rename_rename_perm] at e
  rw [e, rename_rename_perm, Equiv.swap_apply_apply]
  congr 2
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- `∂_{ab}(X_b f) = f + X_a ∂_{ab} f`. -/
lemma divDiff_X_mul_left' {a b : Fin m} (hab : a ≠ b) (f : MvPolynomial (Fin m) k) :
    divDiff a b (X b * f) = f + X a * divDiff a b f := by
  apply divDiff_eq hab
  rw [map_mul, rename_X, Equiv.swap_apply_right]
  linear_combination (X a) * divDiff_spec a b f

/-- `∂_{ab}(X_a f) = X_b ∂_{ab} f - f`. -/
lemma divDiff_X_mul_right' {a b : Fin m} (hab : a ≠ b) (f : MvPolynomial (Fin m) k) :
    divDiff a b (X a * f) = X b * divDiff a b f - f := by
  apply divDiff_eq hab
  rw [map_mul, rename_X, Equiv.swap_apply_left]
  linear_combination (X b) * divDiff_spec a b f

/-- `∂_{ab}` commutes with multiplication by a variable different from `a, b`. -/
lemma divDiff_X_mul_other {a b c : Fin m} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (f : MvPolynomial (Fin m) k) : divDiff a b (X c * f) = X c * divDiff a b f :=
  divDiff_mul_left hab (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hca hcb]) f

/-- **The nil-Hecke braid relation** `∂₀₁ ∂₁₂ ∂₀₁ = ∂₁₂ ∂₀₁ ∂₁₂` (with `∂_{pq} = divDiff q p`,
`(X_p - X_q) ∂_{pq} f = f - (p q)·f`).  Both sides, multiplied by the Vandermonde product
`(X₀ - X₁)(X₀ - X₂)(X₁ - X₂)`, equal the alternating sum of `w·f` over `w ∈ S₃`. -/
theorem divDiff_braid (f : MvPolynomial (Fin 3) k) :
    divDiff 1 0 (divDiff 2 1 (divDiff 1 0 f)) = divDiff 2 1 (divDiff 1 0 (divDiff 2 1 f)) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  set g := divDiff 1 0 f
  set h := divDiff 2 1 g
  set L := divDiff 1 0 h
  set g2 := divDiff 2 1 f
  set h2 := divDiff 1 0 g2
  set R := divDiff 2 1 h2
  have spec : ∀ (a b : Fin 3) (x : MvPolynomial (Fin 3) k),
      (X b - X a) * divDiff a b x = x - rename (Equiv.swap a b) x := divDiff_spec
  have e1 := spec 1 0 f
  have e2 := spec 2 1 g
  have e3 := spec 1 0 h
  have gsym : rename s01 g = g := by
    have := rename_swap_divDiff (k := k) h10 f; rwa [swap10] at this
  have e4 : (X 0 - X 2) * rename s01 h = g - rename s01 (rename s12 g) := by
    have := congrArg (rename s01) e2
    simp only [map_mul, map_sub, rename_X, swap21, s01_1, s01_2, gsym] at this
    linear_combination this
  have e5 : (X 0 - X 2) * rename s12 g = rename s12 f - rename s12 (rename s01 f) := by
    have := congrArg (rename s12) e1
    simp only [map_mul, map_sub, rename_X, swap10, s12_0, s12_1] at this
    exact this
  have e6 : (X 1 - X 2) * rename s01 (rename s12 g) =
      rename s01 (rename s12 f) - rename s01 (rename s12 (rename s01 f)) := by
    have := congrArg (rename s01) e5
    simp only [map_mul, map_sub, rename_X, s01_0, s01_2] at this
    exact this
  simp only [swap10, swap21] at e1 e2 e3
  have hL : ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) k) * L =
      f - rename s01 f - rename s12 f + rename s12 (rename s01 f) + rename s01 (rename s12 f) -
        rename s01 (rename s12 (rename s01 f)) := by
    linear_combination (X 0 - X 2) * (X 1 - X 2) * e3 + (X 0 - X 2) * e2 - (X 1 - X 2) * e4 +
      e1 - e5 + e6
  have r1 := spec 2 1 f
  have r2 := spec 1 0 g2
  have r3 := spec 2 1 h2
  have g2sym : rename s12 g2 = g2 := by
    have := rename_swap_divDiff (k := k) h21 f; rwa [swap21] at this
  have r4 : (X 0 - X 2) * rename s12 h2 = g2 - rename s12 (rename s01 g2) := by
    have := congrArg (rename s12) r2
    simp only [map_mul, map_sub, rename_X, swap10, s12_0, s12_1, g2sym] at this
    linear_combination this
  have r5 : (X 0 - X 2) * rename s01 g2 = rename s01 f - rename s01 (rename s12 f) := by
    have := congrArg (rename s01) r1
    simp only [map_mul, map_sub, rename_X, swap21, s01_1, s01_2] at this
    linear_combination this
  have r6 : (X 0 - X 1) * rename s12 (rename s01 g2) =
      rename s12 (rename s01 f) - rename s12 (rename s01 (rename s12 f)) := by
    have := congrArg (rename s12) r5
    simp only [map_mul, map_sub, rename_X, s12_0, s12_2] at this
    linear_combination this
  simp only [swap10, swap21] at r1 r2 r3
  have hR : ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) k) * R =
      f - rename s12 f - rename s01 f + rename s01 (rename s12 f) + rename s12 (rename s01 f) -
        rename s12 (rename s01 (rename s12 f)) := by
    linear_combination (X 0 - X 1) * (X 0 - X 2) * r3 + (X 0 - X 2) * r2 - (X 0 - X 1) * r4 +
      r1 - r5 + r6
  have hΔ : ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) k) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
      exact sub_ne_zero.2 ((X_injective (σ := Fin 3) (R := k)).ne (by decide))
  apply mul_left_cancel₀ hΔ
  rw [hL, hR, rename_braid]
  ring

end DivDiff

/-! ### Formal crossing operators -/

section Ops

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The polynomial factor of a crossing of distinct colours `i ≠ j`, in terms of the variables
`a = X_p`, `b = X_q` of the two positions: `1` (`|i - j| > 1`), `-1` (`j = i + 1`),
`b - a` (`j = i - 1`). -/
noncomputable def kappa (i j : Fin n) (a b : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k :=
  if (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i then 1 else if (j : ℕ) = i + 1 then -1 else b - a

lemma kappa_far {i j : Fin n} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (a b : MvPolynomial (Fin 3) k) : kappa i j a b = 1 := ite_eq_left h

lemma kappa_up {i j : Fin n} (h : (j : ℕ) = i + 1) (a b : MvPolynomial (Fin 3) k) :
    kappa i j a b = -1 := by
  have : ¬ ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  rw [kappa, ite_eq_right this, ite_eq_left h]

lemma kappa_down {i j : Fin n} (h : (i : ℕ) = j + 1) (a b : MvPolynomial (Fin 3) k) :
    kappa i j a b = b - a := by
  have h1 : ¬ ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  have h2 : ¬ ((j : ℕ) = i + 1) := by omega
  simp [kappa, h1, h2]

lemma rename_kappa (σ : Fin 3 → Fin 3) (i j : Fin n) (a b : MvPolynomial (Fin 3) k) :
    rename σ (kappa i j a b) = kappa i j (rename σ a) (rename σ b) := by
  unfold kappa; split_ifs <;> simp

/-- **The formal crossing** of colours `i` (left) and `j` (right) on the tensor positions
`p` (left) and `q` (right). -/
noncomputable def opC (i j : Fin n) (p q : Fin 3) (f : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k :=
  if i = j then divDiff q p f else kappa i j (X p) (X q) * rename (Equiv.swap p q) f

lemma opC_ne {i j : Fin n} (h : i ≠ j) (p q : Fin 3) (f : MvPolynomial (Fin 3) k) :
    opC i j p q f = kappa i j (X p) (X q) * rename (Equiv.swap p q) f := ite_eq_right h

lemma opC_self (i : Fin n) (p q : Fin 3) (f : MvPolynomial (Fin 3) k) :
    opC i i p q f = divDiff q p f := ite_eq_left rfl

/-- The right-hand side constant of the braid relation (R3)(3). -/
def braidConst (i j l : Fin n) : ℤ :=
  if i = l ∧ (j : ℕ) = i + 1 then 1 else if i = l ∧ (i : ℕ) = j + 1 then -1 else 0

variable [IsDomain k]

/-- **The formal braid relation** (R3)(3) for the crossing operators. -/
theorem opC_braid (i j l : Fin n) (f : MvPolynomial (Fin 3) k) :
    opC j l 0 1 (opC i l 1 2 (opC i j 0 1 f)) - opC i j 1 2 (opC i l 0 1 (opC j l 1 2 f)) =
      (braidConst i j l : MvPolynomial (Fin 3) k) * f := by
  by_cases hij : i = j
  · subst hij
    by_cases hil : i = l
    · subst hil
      simp [opC_self, braidConst, divDiff_braid]
    · rw [opC_self, opC_self, opC_ne hil, opC_ne hil, opC_ne hil, opC_ne hil]
      simp only [braidConst, hil, false_and, ite_false, Int.cast_zero, zero_mul]
      rw [sub_eq_zero]
      simp only [map_mul, rename_kappa, rename_X, s01_1, s01_2]
      rw [rename_divDiff_perm (by decide), rename_divDiff_perm (by decide)]
      simp only [s01_0, s01_2, s12_0, s12_1]
      rw [← mul_assoc, ← mul_assoc, divDiff_mul_left (a := (2 : Fin 3)) (b := 1) (by decide)
        (p := kappa i l (X 0) (X 1) * kappa i l (X 0) (X 2))
        (by simp only [map_mul, rename_kappa, rename_X, swap21, s12_0, s12_1, s12_2]
            exact mul_comm _ _)]
  · by_cases hjl : j = l
    · subst hjl
      rw [opC_self, opC_self, opC_ne hij, opC_ne hij, opC_ne hij, opC_ne hij]
      simp only [braidConst]
      rw [ite_eq_right (fun h => hij h.1), ite_eq_right (fun h => hij h.1), Int.cast_zero, zero_mul,
        sub_eq_zero]
      simp only [map_mul, rename_kappa, rename_X, s12_0, s12_1]
      rw [rename_divDiff_perm (by decide), rename_divDiff_perm (by decide)]
      simp only [s01_1, s01_2, s12_0, s12_2]
      rw [← mul_assoc, ← mul_assoc, divDiff_mul_left (a := (1 : Fin 3)) (b := 0) (by decide)
        (p := kappa i j (X 1) (X 2) * kappa i j (X 0) (X 2))
        (by simp only [map_mul, rename_kappa, rename_X, swap10, s01_0, s01_1, s01_2]
            exact mul_comm _ _)]
    · by_cases hil : i = l
      · subst hil
        rw [opC_self, opC_self, opC_ne hij, opC_ne hij, opC_ne (Ne.symm hij),
          opC_ne (Ne.symm hij)]
        rw [rename_divDiff_perm (by decide), rename_divDiff_perm (by decide)]
        simp only [map_mul, rename_kappa, rename_X, s01_0, s01_1, s01_2,
          s12_0, s12_1, s12_2, rename_swap_swap]
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have hi : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        rcases lt_trichotomy (j : ℕ) (i + 1) with hlt | heq | hgt
        · by_cases hd : (i : ℕ) = j + 1
          · -- `j = i - 1`
            rw [kappa_down hd, kappa_down hd, kappa_up hd, kappa_up hd, braidConst,
              ite_eq_right (by omega), ite_eq_left ⟨rfl, hd⟩]
            rw [show (X 0 - X 1 : MvPolynomial (Fin 3) k) * f = X 0 * f - X 1 * f by ring]
            rw [← sub_eq_zero]
            have e1 : divDiff 2 0 (X 0 * f - X 1 * f) =
                (f + X 2 * divDiff 2 0 f) - X 1 * divDiff 2 0 f := by
              rw [show X 0 * f - X 1 * f = X 0 * f + (-1 : k) • (X 1 * f) by
                  rw [neg_one_smul]; ring, divDiff_add h20, divDiff_smul h20,
                divDiff_X_mul_left' h20, divDiff_X_mul_other h20 (by decide) (by decide)]
              rw [neg_one_smul]; ring
            have e2 : divDiff 2 0 ((-1 : MvPolynomial (Fin 3) k) * f) = -divDiff 2 0 f := by
              rw [show (-1 : MvPolynomial (Fin 3) k) * f = (-1 : k) • f by
                  rw [neg_one_smul]; ring, divDiff_smul h20, neg_one_smul]
            rw [e1, e2]
            push_cast
            ring
          · -- `|i - j| > 1`
            have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
            have hfar' : (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j := hfar.symm
            simp only [kappa_far hfar, kappa_far hfar', one_mul, braidConst,
              sub_self, true_and]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), Int.cast_zero, zero_mul]
        · -- `j = i + 1`
          rw [kappa_up heq, kappa_up heq, kappa_down heq, kappa_down heq, braidConst,
            ite_eq_left ⟨rfl, heq⟩]
          have e1 : divDiff 2 0 ((X 1 - X 2) * f) = X 1 * divDiff 2 0 f -
              (X 0 * divDiff 2 0 f - f) := by
            rw [show (X 1 - X 2 : MvPolynomial (Fin 3) k) * f = X 1 * f + (-1 : k) • (X 2 * f) by
                rw [neg_one_smul]; ring, divDiff_add h20, divDiff_smul h20,
              divDiff_X_mul_right' h20, divDiff_X_mul_other h20 (by decide) (by decide)]
            rw [neg_one_smul]; ring
          have e2 : divDiff 2 0 ((-1 : MvPolynomial (Fin 3) k) * f) = -divDiff 2 0 f := by
            rw [show (-1 : MvPolynomial (Fin 3) k) * f = (-1 : k) • f by
                rw [neg_one_smul]; ring, divDiff_smul h20, neg_one_smul]
          rw [e2, e1]
          push_cast
          ring
        · have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
          have hfar' : (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j := hfar.symm
          simp only [kappa_far hfar, kappa_far hfar', one_mul, braidConst,
            sub_self, true_and]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), Int.cast_zero, zero_mul]
      · -- three distinct colours
        rw [opC_ne hij, opC_ne hij, opC_ne hil, opC_ne hil, opC_ne hjl, opC_ne hjl]
        simp only [braidConst, hil, false_and, ite_false, Int.cast_zero, zero_mul]
        simp only [map_mul, rename_kappa, rename_X, s01_0, s01_1, s01_2, s12_0, s12_1,
          s12_2]
        rw [rename_braid]
        ring

end Ops


/-! ### The crossing operators on monomials -/

section Monomials

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ}

omit [IsDomain k] in
lemma geom_aux (x y : MvPolynomial (Fin 3) k) (a b : ℕ) :
    (x - y) * ∑ f ∈ Finset.range a, x ^ (a + b - 1 - f) * y ^ f = x ^ (a + b) - x ^ b * y ^ a := by
  have h1 : ∑ f ∈ Finset.range a, x ^ (a + b - 1 - f) * y ^ f =
      x ^ b * ∑ f ∈ Finset.range a, y ^ f * x ^ (a - 1 - f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hf := Finset.mem_range.1 hf
    rw [show a + b - 1 - f = b + (a - 1 - f) by omega, pow_add]
    ring
  have h2 := geom_sum₂_mul y x a
  rw [h1, pow_add]
  linear_combination (-(x ^ b)) * h2

/-- The divided difference of a monomial in two variables (the paper's formula for `τ_ii`). -/
lemma divDiff_pow_mul_pow {p q : Fin 3} (hpq : p ≠ q) (a b : ℕ) :
    divDiff q p (X p ^ a * X q ^ b : MvPolynomial (Fin 3) k) =
      ∑ f ∈ Finset.range a, X p ^ (a + b - 1 - f) * X q ^ f -
        ∑ g ∈ Finset.range b, X p ^ (a + b - 1 - g) * X q ^ g := by
  apply divDiff_eq (Ne.symm hpq)
  rw [map_mul, map_pow, map_pow, rename_X, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, mul_sub, geom_aux, add_comm a b, geom_aux, add_comm b a]
  ring

variable {i j : Fin n} (a b c : ℕ)

omit [IsDomain k] in
lemma opC_far01 (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    opC i j 0 1 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      X 0 ^ b * X 1 ^ a * X 2 ^ c := by
  rw [opC_ne (by rintro rfl; omega), kappa_far h]
  simp only [map_mul, map_pow, rename_X, s01_0, s01_1, s01_2]
  ring

omit [IsDomain k] in
lemma opC_up01 (h : (j : ℕ) = i + 1) :
    opC i j 0 1 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      -(X 0 ^ b * X 1 ^ a * X 2 ^ c) := by
  rw [opC_ne (by rintro rfl; omega), kappa_up h]
  simp only [map_mul, map_pow, rename_X, s01_0, s01_1, s01_2]
  ring

omit [IsDomain k] in
lemma opC_down01 (h : (i : ℕ) = j + 1) :
    opC i j 0 1 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      X 0 ^ b * X 1 ^ (a + 1) * X 2 ^ c - X 0 ^ (b + 1) * X 1 ^ a * X 2 ^ c := by
  rw [opC_ne (by rintro rfl; omega), kappa_down h]
  simp only [map_mul, map_pow, rename_X, s01_0, s01_1, s01_2]
  ring

lemma opC_diag01 (i : Fin n) :
    opC i i 0 1 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      ∑ f ∈ Finset.range a, X 0 ^ (a + b - 1 - f) * X 1 ^ f * X 2 ^ c -
        ∑ g ∈ Finset.range b, X 0 ^ (a + b - 1 - g) * X 1 ^ g * X 2 ^ c := by
  rw [opC_self, mul_comm, divDiff_mul_left (by decide)
    (by rw [map_pow, rename_X, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]),
    divDiff_pow_mul_pow (by decide), mul_comm, sub_mul, Finset.sum_mul, Finset.sum_mul]

omit [IsDomain k] in
lemma opC_far12 (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    opC i j 1 2 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      X 0 ^ a * X 1 ^ c * X 2 ^ b := by
  rw [opC_ne (by rintro rfl; omega), kappa_far h]
  simp only [map_mul, map_pow, rename_X, s12_0, s12_1, s12_2]
  ring

omit [IsDomain k] in
lemma opC_up12 (h : (j : ℕ) = i + 1) :
    opC i j 1 2 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      -(X 0 ^ a * X 1 ^ c * X 2 ^ b) := by
  rw [opC_ne (by rintro rfl; omega), kappa_up h]
  simp only [map_mul, map_pow, rename_X, s12_0, s12_1, s12_2]
  ring

omit [IsDomain k] in
lemma opC_down12 (h : (i : ℕ) = j + 1) :
    opC i j 1 2 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      X 0 ^ a * X 1 ^ c * X 2 ^ (b + 1) - X 0 ^ a * X 1 ^ (c + 1) * X 2 ^ b := by
  rw [opC_ne (by rintro rfl; omega), kappa_down h]
  simp only [map_mul, map_pow, rename_X, s12_0, s12_1, s12_2]
  ring

lemma opC_diag12 (i : Fin n) :
    opC i i 1 2 (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) =
      ∑ f ∈ Finset.range b, X 0 ^ a * X 1 ^ (b + c - 1 - f) * X 2 ^ f -
        ∑ g ∈ Finset.range c, X 0 ^ a * X 1 ^ (b + c - 1 - g) * X 2 ^ g := by
  rw [opC_self, mul_assoc, divDiff_mul_left (by decide)
    (by rw [map_pow, rename_X, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]),
    divDiff_pow_mul_pow (by decide), mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_assoc]

/-- `opC` as a `k`-linear map. -/
noncomputable def opCLin (i j : Fin n) (p q : Fin 3) (hpq : p ≠ q) :
    MvPolynomial (Fin 3) k →ₗ[k] MvPolynomial (Fin 3) k where
  toFun := opC i j p q
  map_add' f g := by
    unfold opC
    split_ifs
    · exact divDiff_add (Ne.symm hpq) f g
    · rw [map_add, mul_add]
  map_smul' c f := by
    unfold opC
    split_ifs
    · exact divDiff_smul (Ne.symm hpq) c f
    · rw [map_smul, RingHom.id_apply, mul_smul_comm]

@[simp] lemma opCLin_apply (i j : Fin n) (p q : Fin 3) (hpq : p ≠ q) (f : MvPolynomial (Fin 3) k) :
    opCLin i j p q hpq f = opC i j p q f := rfl

end Monomials

end Braid

end CatSW
