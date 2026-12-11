/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Invariant rings `R^J` (paper, Section 3.1)

Let `k` be a commutative ring and `m : ℕ`.  We write `R := MvPolynomial (Fin m) k`; its variables
`X 0, …, X (m-1)` are the paper's `x_1, …, x_m` (indices shifted by one).

* The simple reflections of `S_m` are indexed by `j : Fin (m - 1)`: `simpleSwap m j` swaps the
  positions `j` and `j + 1` (this is the paper's `s_{j+1}`).
* For `J : Set (Fin (m - 1))`, `invariants k m J` is the paper's `R^J`, the subalgebra of
  polynomials fixed by every simple reflection of `J`.
* `SameBlock J a c`: the positions `a, c` lie in the same `J`-block, i.e. every simple reflection
  between them belongs to `J`.  This is an equivalence relation (`SameBlock.refl/symm/trans`).

Main results:
* `CatSW.invariants_antitone`, `CatSW.invariants_empty`, `CatSW.invariants_union`,
  `CatSW.sup_invariants_le_inter`;
* `CatSW.mem_invariants_iff_swap`: `f ∈ R^J` iff `f` is fixed by the transposition of any two
  positions of the same `J`-block;
* `CatSW.mem_invariants_iff_perm`: `f ∈ R^J` iff `f` is fixed by every permutation preserving the
  `J`-blocks (i.e. by the parabolic subgroup `W_J`);
* `CatSW.homogeneousComponent_mem_invariants`: homogeneous components of invariants are invariant
  (the paper grades `R` by `deg x_i = 2`; we use the standard grading, the doubling being
  irrelevant here), and `CatSW.invariants_eq_span_homogeneous`.
-/

@[expose] public section

namespace CatSW

open MvPolynomial

section Swaps

variable (m : ℕ)

/-- The lower position `j` moved by the simple reflection `j`. -/
def swapLo (j : Fin (m - 1)) : Fin m := ⟨j, by have := j.isLt; omega⟩

/-- The upper position `j + 1` moved by the simple reflection `j`. -/
def swapHi (j : Fin (m - 1)) : Fin m := ⟨j + 1, by have := j.isLt; omega⟩

/-- The simple reflection indexed by `j : Fin (m - 1)`: it swaps the positions `j` and `j + 1`.
This is the paper's `s_{j+1}` (which swaps `x_{j+1}` and `x_{j+2}`). -/
def simpleSwap (j : Fin (m - 1)) : Equiv.Perm (Fin m) :=
  Equiv.swap (swapLo m j) (swapHi m j)

@[simp] lemma swapLo_val (j : Fin (m - 1)) : (swapLo m j : ℕ) = j := rfl
@[simp] lemma swapHi_val (j : Fin (m - 1)) : (swapHi m j : ℕ) = j + 1 := rfl

end Swaps

section Blocks

variable {m : ℕ}

/-- Two positions `a, c : Fin m` lie in the same `J`-block if every simple reflection `j`
with `min a c ≤ j < max a c` belongs to `J`. -/
def SameBlock (J : Set (Fin (m - 1))) (a c : Fin m) : Prop :=
  ∀ j : Fin (m - 1), min (a : ℕ) c ≤ j → (j : ℕ) < max (a : ℕ) c → j ∈ J

namespace SameBlock

variable {J K : Set (Fin (m - 1))}

lemma refl (a : Fin m) : SameBlock J a a := fun j h1 h2 => by omega

lemma symm {a c : Fin m} (h : SameBlock J a c) : SameBlock J c a :=
  fun j h1 h2 => h j (by omega) (by omega)

lemma trans {a b c : Fin m} (h₁ : SameBlock J a b) (h₂ : SameBlock J b c) : SameBlock J a c := by
  intro j h1 h2
  by_cases hj : min (a : ℕ) b ≤ j ∧ (j : ℕ) < max (a : ℕ) b
  · exact h₁ j hj.1 hj.2
  · exact h₂ j (by omega) (by omega)

lemma mono {a c : Fin m} (hJK : J ⊆ K) (h : SameBlock J a c) : SameBlock K a c :=
  fun j h1 h2 => hJK (h j h1 h2)

lemma inter_iff {a c : Fin m} : SameBlock (J ∩ K) a c ↔ SameBlock J a c ∧ SameBlock K a c :=
  ⟨fun h => ⟨fun j h1 h2 => (h j h1 h2).1, fun j h1 h2 => (h j h1 h2).2⟩,
    fun h j h1 h2 => ⟨h.1 j h1 h2, h.2 j h1 h2⟩⟩

lemma empty_iff {a c : Fin m} : SameBlock (∅ : Set (Fin (m - 1))) a c ↔ a = c := by
  constructor
  · intro h
    by_contra hac
    have hac' : (a : ℕ) ≠ c := fun h' => hac (Fin.ext h')
    have : min (a : ℕ) c < m - 1 := by have := a.isLt; have := c.isLt; omega
    exact h ⟨min (a : ℕ) c, this⟩ le_rfl (by simp only; omega)
  · rintro rfl; exact refl a

/-- Removing the simple reflections at a given index `t` from `J` cuts exactly the blocks
straddling `t`. -/
lemma diff_iff {a c : Fin m} (t : ℕ) :
    SameBlock (J \ {j | (j : ℕ) = t}) a c ↔
      SameBlock J a c ∧ ¬ (min (a : ℕ) c ≤ t ∧ t < max (a : ℕ) c) := by
  constructor
  · intro h
    refine ⟨fun j h1 h2 => (h j h1 h2).1, fun ht => ?_⟩
    have : t < m - 1 := by have := a.isLt; have := c.isLt; omega
    exact (h ⟨t, this⟩ ht.1 ht.2).2 rfl
  · rintro ⟨h, ht⟩ j h1 h2
    exact ⟨h j h1 h2, fun hj => ht ⟨by simp only [Set.mem_ofPred_eq] at hj; omega,
      by simp only [Set.mem_ofPred_eq] at hj; omega⟩⟩

end SameBlock

lemma sameBlock_swapLo_swapHi_iff {J : Set (Fin (m - 1))} (j : Fin (m - 1)) :
    SameBlock J (swapLo m j) (swapHi m j) ↔ j ∈ J := by
  constructor
  · intro h; exact h j (by simp) (by simp)
  · intro hj i h1 h2
    simp only [swapLo_val, swapHi_val] at h1 h2
    have : i = j := Fin.ext (by omega)
    exact this ▸ hj

/-- Any position is in the same block as its image under a simple reflection of `J`. -/
lemma sameBlock_simpleSwap {J : Set (Fin (m - 1))} {j : Fin (m - 1)} (hj : j ∈ J) (a : Fin m) :
    SameBlock J a (simpleSwap m j a) := by
  have h := (sameBlock_swapLo_swapHi_iff (J := J) j).2 hj
  unfold simpleSwap
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h
  · subst h2; exact h.symm
  · exact SameBlock.refl a

open Classical in
/-- The `J`-block containing the position `a`, as a finset of positions. -/
noncomputable def blockOf (J : Set (Fin (m - 1))) (a : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (SameBlock J a)

lemma mem_blockOf {J : Set (Fin (m - 1))} {a c : Fin m} : c ∈ blockOf J a ↔ SameBlock J a c := by
  simp [blockOf]

lemma self_mem_blockOf (J : Set (Fin (m - 1))) (a : Fin m) : a ∈ blockOf J a :=
  mem_blockOf.2 (SameBlock.refl a)

lemma blockOf_eq_of_sameBlock {J : Set (Fin (m - 1))} {a c : Fin m} (h : SameBlock J a c) :
    blockOf J a = blockOf J c := by
  ext x; simp only [mem_blockOf]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

/-- A permutation preserving the `J`-blocks maps each block onto itself. -/
lemma blockOf_map_perm {J : Set (Fin (m - 1))} (σ : Equiv.Perm (Fin m))
    (hσ : ∀ x, SameBlock J x (σ x)) (a : Fin m) :
    (blockOf J a).map σ.toEmbedding = blockOf J a := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact mem_blockOf.2 ((mem_blockOf.1 hy).trans (hσ y))
  · rw [Finset.card_map]

end Blocks

section Generation

variable {m : ℕ}

/-- The transposition of two positions of the same `J`-block lies in the parabolic subgroup
`W_J`, the subgroup generated by the simple reflections of `J`. -/
theorem swap_mem_closure {J : Set (Fin (m - 1))} {a c : Fin m} (h : SameBlock J a c) :
    Equiv.swap a c ∈ Subgroup.closure (simpleSwap m '' J) := by
  -- reduce to `a ≤ c`
  wlog hac : (a : ℕ) ≤ c generalizing a c
  · rw [Equiv.swap_comm]; exact this h.symm (by omega)
  obtain ⟨d, hd⟩ : ∃ d, (c : ℕ) = a + d := ⟨c - a, by omega⟩
  induction d generalizing c with
  | zero =>
    have : a = c := Fin.ext (by omega)
    subst this; rw [Equiv.swap_self]; exact one_mem _
  | succ d ih =>
    have hc := c.isLt
    set b : Fin m := ⟨a + d, by omega⟩ with hb
    have hjlt : (b : ℕ) < m - 1 := by simp only [hb]; omega
    let j : Fin (m - 1) := ⟨b, hjlt⟩
    have hjJ : j ∈ J := h j (by simp [j, hb]) (by simp [j, hb]; omega)
    have hτ : simpleSwap m j = Equiv.swap b c := by
      unfold simpleSwap; congr 1; ext; simp [j, hb]; omega
    have hτmem : Equiv.swap b c ∈ Subgroup.closure (simpleSwap m '' J) :=
      hτ ▸ Subgroup.subset_closure ⟨j, hjJ, rfl⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · have : a = b := Fin.ext (by simp [hb, hd0])
      rw [this]; exact hτmem
    · have hab : SameBlock J a b := fun i h1 h2 => h i (by simp [hb] at h1 ⊢; omega)
        (by simp [hb] at h2 ⊢; omega)
      have ih' := ih (c := b) hab (by simp [hb]) (by simp [hb])
      have hconj : Equiv.swap a c =
          Equiv.swap b c * Equiv.swap a b * (Equiv.swap b c)⁻¹ := by
        rw [← Equiv.swap_apply_apply]
        congr 1
        · refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
          · intro h'; have := congrArg Fin.val h'; simp [hb] at this; omega
          · intro h'; have := congrArg Fin.val h'; omega
        · exact (Equiv.swap_apply_left _ _).symm
      rw [hconj]
      exact mul_mem (mul_mem hτmem ih') (inv_mem hτmem)

/-- A permutation preserving the `J`-blocks lies in the parabolic subgroup `W_J`. -/
theorem mem_closure_of_sameBlock {J : Set (Fin (m - 1))} (σ : Equiv.Perm (Fin m))
    (hσ : ∀ a, SameBlock J a (σ a)) : σ ∈ Subgroup.closure (simpleSwap m '' J) := by
  induction h : σ.support.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases h1 : σ = 1
    · subst h1; exact one_mem _
    · obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra hcon
        push Not at hcon
        exact h1 (Equiv.ext hcon)
      set σ' := Equiv.swap x (σ x) * σ with hσ'
      have hlt : σ'.support.card < n := h ▸ Equiv.Perm.card_support_swap_mul hx
      have hσ'b : ∀ a, SameBlock J a (σ' a) := by
        intro a
        refine (hσ a).trans ?_
        simp only [hσ', Equiv.Perm.coe_mul, Function.comp_apply]
        rw [Equiv.swap_apply_def]
        split_ifs with h2 h3
        · rw [h2]; exact hσ x
        · rw [h3]; exact (hσ x).symm
        · exact SameBlock.refl _
      have hmem := ih _ hlt σ' hσ'b rfl
      have : σ = Equiv.swap x (σ x) * σ' := by rw [hσ', Equiv.swap_mul_self_mul]
      rw [this]
      exact mul_mem (swap_mem_closure (hσ x)) hmem

end Generation

section Invariants

variable (k : Type*) [CommSemiring k] (m : ℕ)

/-- The paper's `R^J`: polynomials in `X 0, …, X (m-1)` fixed by every simple reflection
in `J`. -/
def invariants (J : Set (Fin (m - 1))) : Subalgebra k (MvPolynomial (Fin m) k) where
  carrier := {f | ∀ j ∈ J, rename (simpleSwap m j) f = f}
  mul_mem' := by
    intro a b ha hb j hj
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [map_mul, ha j hj, hb j hj]
  add_mem' := by
    intro a b ha hb j hj
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [map_add, ha j hj, hb j hj]
  algebraMap_mem' := by
    intro r j _
    simp [MvPolynomial.algebraMap_eq]

/-- The stabilizer of a polynomial under the permutation action by renaming variables. -/
def permStabilizer (f : MvPolynomial (Fin m) k) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {σ | rename σ f = f}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [Equiv.Perm.coe_mul, ← rename_rename, hτ, hσ]
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    conv_lhs => rw [← hσ]
    rw [rename_rename]
    simp

variable {k m}

lemma mem_invariants {J : Set (Fin (m - 1))} {f : MvPolynomial (Fin m) k} :
    f ∈ invariants k m J ↔ ∀ j ∈ J, rename (simpleSwap m j) f = f := Iff.rfl

/-- `f ∈ R^J` iff `f` is fixed by every permutation preserving the `J`-blocks. -/
theorem mem_invariants_iff_perm {J : Set (Fin (m - 1))} {f : MvPolynomial (Fin m) k} :
    f ∈ invariants k m J ↔
      ∀ σ : Equiv.Perm (Fin m), (∀ a, SameBlock J a (σ a)) → rename σ f = f := by
  constructor
  · intro hf σ hσ
    have hle : Subgroup.closure (simpleSwap m '' J) ≤ permStabilizer k m f := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hf j hj
    exact hle (mem_closure_of_sameBlock σ hσ)
  · intro h j hj
    exact h _ (sameBlock_simpleSwap hj)

/-- `f ∈ R^J` iff `f` is fixed by the transposition of any two positions of the same
`J`-block. -/
theorem mem_invariants_iff_swap {J : Set (Fin (m - 1))} {f : MvPolynomial (Fin m) k} :
    f ∈ invariants k m J ↔ ∀ a c, SameBlock J a c → rename (Equiv.swap a c) f = f := by
  constructor
  · intro hf a c hac
    refine mem_invariants_iff_perm.1 hf _ fun x => ?_
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact hac
    · subst h2; exact hac.symm
    · exact SameBlock.refl x
  · intro h j hj
    exact h _ _ ((sameBlock_swapLo_swapHi_iff j).2 hj)

theorem invariants_antitone : Antitone (invariants k m) := by
  intro J K hJK f hf j hj
  exact hf j (hJK hj)

@[simp] theorem invariants_empty : invariants k m ∅ = ⊤ := by
  ext f; simp [mem_invariants]

theorem invariants_union (J K : Set (Fin (m - 1))) :
    invariants k m (J ∪ K) = invariants k m J ⊓ invariants k m K := by
  ext f
  simp only [Algebra.mem_inf, mem_invariants, Set.mem_union]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩,
    fun h j hj => hj.elim (h.1 j) (h.2 j)⟩

theorem sup_invariants_le_inter (J K : Set (Fin (m - 1))) :
    invariants k m J ⊔ invariants k m K ≤ invariants k m (J ∩ K) :=
  sup_le (invariants_antitone Set.inter_subset_left) (invariants_antitone Set.inter_subset_right)

/-! ### Grading -/

/-- The homogeneous components of a `J`-invariant polynomial are `J`-invariant. -/
theorem homogeneousComponent_mem_invariants {J : Set (Fin (m - 1))}
    {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m J) (n : ℕ) :
    homogeneousComponent n f ∈ invariants k m J := by
  intro j hj
  rw [rename_homogeneousComponent, hf j hj]

/-- `R^J` is spanned by its homogeneous elements. -/
theorem invariants_eq_span_homogeneous (J : Set (Fin (m - 1))) :
    Subalgebra.toSubmodule (invariants k m J) =
      Submodule.span k {f | f ∈ invariants k m J ∧ ∃ n, f.IsHomogeneous n} := by
  apply le_antisymm
  · intro f hf
    rw [← sum_homogeneousComponent f]
    exact Submodule.sum_mem _ fun n _ => Submodule.subset_span
      ⟨homogeneousComponent_mem_invariants hf n, n, homogeneousComponent_isHomogeneous n f⟩
  · rw [Submodule.span_le]
    exact fun f hf => hf.1

end Invariants

end CatSW
