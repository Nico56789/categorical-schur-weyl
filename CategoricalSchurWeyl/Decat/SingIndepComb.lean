/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingIndepBS
public import CategoricalSchurWeyl.SchurWeyl.ParabolicBasis

/-!
# Combinatorics for the lower bound on the rank of `[^J𝓑^∅]`

Auxiliary material for `Decat/SingIndep.lean`.

* `aPoly J = ∑_i x_i^{b(i)}` where `b(i) ≥ 1` is an index of the `J`-block of `i`
  (`blockIdx`): a `J`-invariant polynomial (`aJ J ∈ R^J`) whose `S_m`-translates separate the
  cosets `σ W_J`: `σ(a) = τ(a)` implies `τ⁻¹ σ ∈ W_J` (`mem_parabolic_of_rename_eq`).  This works
  over any field (no assumption on the size of `k`).
* `exists_reduced_word`: every `w ∈ S_m` is a product of `ℓ(w)` simple reflections.
* **Triangularity** (`eq_of_mem_subProds`): if `l` is a reduced word of a minimal coset
  representative `d`, `d'` is a minimal representative with `ℓ(d) ≤ ℓ(d')`, and the product
  `y` of a subword of `l` lies in `W_J d'`, then `d = d'`
  (`ℓ(d') ≤ ℓ(y) ≤ #subword ≤ ℓ(d) ≤ ℓ(d')`).
-/

@[expose] public section

namespace CatSW

open MvPolynomial

universe u

namespace Vmn

variable {m : ℕ}

/-! ### Separating the cosets `σ W_J` by a `J`-invariant polynomial -/

/-- An index `≥ 1` of the `J`-block of `i` (its smallest element plus one). -/
noncomputable def blockIdx (J : Set (Fin (m - 1))) (i : Fin m) : ℕ :=
  ((blockOf J i).min' ⟨i, self_mem_blockOf J i⟩ : ℕ) + 1

lemma blockIdx_ne_zero (J : Set (Fin (m - 1))) (i : Fin m) : blockIdx J i ≠ 0 := by
  simp [blockIdx]

lemma blockIdx_eq_of_sameBlock {J : Set (Fin (m - 1))} {i j : Fin m} (h : SameBlock J i j) :
    blockIdx J i = blockIdx J j := by
  have hb := blockOf_eq_of_sameBlock h
  unfold blockIdx
  have key : ∀ (s t : Finset (Fin m)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      s.min' hs = t.min' ht := by
    rintro s t hs ht rfl
    rfl
  exact congrArg (fun x : Fin m => (x : ℕ) + 1) (key _ _ _ _ hb)

lemma sameBlock_of_blockIdx_eq {J : Set (Fin (m - 1))} {i j : Fin m}
    (h : blockIdx J i = blockIdx J j) : SameBlock J i j := by
  unfold blockIdx at h
  have h' : (blockOf J i).min' ⟨i, self_mem_blockOf J i⟩ =
      (blockOf J j).min' ⟨j, self_mem_blockOf J j⟩ := Fin.ext (by omega)
  have hi := mem_blockOf.1 (Finset.min'_mem (blockOf J i) ⟨i, self_mem_blockOf J i⟩)
  have hj := mem_blockOf.1 (Finset.min'_mem (blockOf J j) ⟨j, self_mem_blockOf J j⟩)
  rw [h'] at hi
  exact hi.trans hj.symm

variable (k : Type u) [Field k]

/-- `a_J = ∑_i x_i^{b(i)}`. -/
noncomputable def aPoly (J : Set (Fin (m - 1))) : MvPolynomial (Fin m) k :=
  ∑ i, X i ^ blockIdx J i

variable {k}

lemma rename_aPoly (J : Set (Fin (m - 1))) (σ : Equiv.Perm (Fin m)) :
    rename σ (aPoly k J) = ∑ i, X (σ i) ^ blockIdx J i := by
  simp [aPoly, map_sum, map_pow, rename_X]

lemma aPoly_mem (J : Set (Fin (m - 1))) : aPoly k J ∈ invariants k m J := by
  rw [mem_invariants_iff_perm]
  intro σ hσ
  rw [rename_aPoly]
  have : ∀ i, X (σ i) ^ blockIdx J i = (X (σ i) : MvPolynomial (Fin m) k) ^ blockIdx J (σ i) :=
    fun i => by rw [blockIdx_eq_of_sameBlock (hσ i)]
  rw [Finset.sum_congr rfl fun i _ => this i]
  exact Equiv.sum_comp σ (fun j => (X j : MvPolynomial (Fin m) k) ^ blockIdx J j)

variable (k) in
/-- `a_J ∈ R^J`. -/
noncomputable def aJ (J : Set (Fin (m - 1))) : Rinv k m J := Rinv.mk (aPoly k J) (aPoly_mem J)

lemma coeff_rename_aPoly (J : Set (Fin (m - 1))) (π : Equiv.Perm (Fin m)) (j : Fin m) (e : ℕ) :
    (rename π (aPoly k J)).coeff (Finsupp.single j e) =
      if blockIdx J (π.symm j) = e then 1 else 0 := by
  rw [rename_aPoly, coeff_sum]
  simp only [coeff_X_pow]
  have key : ∀ i, (Finsupp.single (π i) (blockIdx J i) = Finsupp.single j e) ↔
      (i = π.symm j ∧ blockIdx J (π.symm j) = e) := by
    intro i
    rw [Finsupp.single_eq_single_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · subst h1; simp [h2]
      · exact absurd h1 (blockIdx_ne_zero J i)
    · rintro ⟨rfl, h⟩
      left; simp [h]
  simp_rw [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  by_cases h : blockIdx J (π.symm j) = e
  · simp only [h, and_true, ↓reduceIte, Finset.sum_const, Finset.filter_eq', Finset.mem_univ,
      Finset.card_singleton, one_smul]
  · simp [h]

/-- **`a_J` separates the cosets `σ W_J`**. -/
lemma mem_parabolic_of_rename_eq (J : Set (Fin (m - 1))) {σ τ : Equiv.Perm (Fin m)}
    (h : rename σ (aPoly k J) = rename τ (aPoly k J)) : τ⁻¹ * σ ∈ SW.parabolic J := by
  rw [SW.mem_parabolic]
  intro x
  have h1 := coeff_rename_aPoly (k := k) J σ (σ x) (blockIdx J x)
  have h2 := coeff_rename_aPoly (k := k) J τ (σ x) (blockIdx J x)
  rw [h, h2] at h1
  simp only [Equiv.symm_apply_apply, ↓reduceIte] at h1
  by_cases hb : blockIdx J (τ.symm (σ x)) = blockIdx J x
  · exact (sameBlock_of_blockIdx_eq hb).symm
  · simp only [hb, ↓reduceIte] at h1
    exact absurd h1.symm one_ne_zero

/-! ### Reduced words and triangularity -/

/-- Every permutation is a product of `ℓ(w)` simple reflections. -/
lemma exists_reduced_word (w : Equiv.Perm (Fin m)) :
    ∃ l : List (Fin (m - 1)), (l.map (simpleSwap m)).prod = w ∧ l.length = SW.len w := by
  induction h : SW.len w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
  by_cases hw : w = 1
  · subst hw
    exact ⟨[], rfl, by simp [← h]⟩
  · obtain ⟨j, hj⟩ := SW.exists_descent hw
    have hlen := SW.len_mul_simpleSwap_of_gt hj
    obtain ⟨l, hl, hll⟩ := ih _ (by omega) (w * simpleSwap m j) rfl
    refine ⟨l ++ [j], ?_, ?_⟩
    · simp [hl, SW.mul_simpleSwap_mul_simpleSwap]
    · simp [hll]; omega

/-- **Triangularity.** -/
lemma eq_of_mem_subProds {J : Set (Fin (m - 1))} {d d' : Equiv.Perm (Fin m)}
    (hd' : d' ∈ SW.minReps J) {l : List (Fin (m - 1))} (hl : (l.map (simpleSwap m)).prod = d)
    (hlen : l.length = SW.len d) (hle : SW.len d ≤ SW.len d') {σ : Equiv.Perm (Fin m)}
    (hσ : σ ∈ subProds l) (hpar : (d'⁻¹)⁻¹ * σ ∈ SW.parabolic J) : d = d' := by
  obtain ⟨l', hl', hy⟩ := mem_subProds hσ
  set y := σ⁻¹ with hydef
  set x := y * d'⁻¹ with hxdef
  have hx : x ∈ SW.parabolic J := by
    have := SW.inv_mem_parabolic hpar
    simpa [hxdef, hydef, mul_inv_rev] using this
  have hyx : y = x * d' := by simp [hxdef]
  have e1 := SW.len_mul_minReps hx hd'
  rw [← hyx] at e1
  have e2 : SW.len y ≤ l'.length := hy ▸ SW.len_prod_le l'
  have e3 := hl'.length_le
  have hx1 : x = 1 := SW.len_eq_zero_iff.1 (by omega)
  have hl'l : l' = l := hl'.eq_of_length (by omega)
  rw [hx1, one_mul] at hyx
  rw [← hl, ← hl'l, ← hy, hyx]

end Vmn

end CatSW
