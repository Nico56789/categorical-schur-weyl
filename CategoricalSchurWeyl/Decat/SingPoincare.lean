/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingDecomp

/-!
# `res_J ∘ ext_J = P_J` on `[^J𝓑^∅]` (proof of Lemma 7.4)

The paper uses `res_J(R ⊗_{R^J} M) ≅ ⨁_{w ∈ W_J} M{-2ℓ(w)}` (as `R ≅ ⨁_{w ∈ W_J} R^J{-2ℓ(w)}` as
graded `R^J`-modules), so that on split Grothendieck groups
`[res_J] ∘ [ext_J] = P_J := ∑_{w ∈ W_J} v^{-2ℓ(w)}`.

We express the Poincaré polynomial `P_J` without permutations: for a `J`-block of size `b` it is
`∏_{j=1}^{b} (1 + v^{-2} + ⋯ + v^{-2(j-1)})`, and `P_J` is the product over the blocks.  Uniformly,
`P_J = ∏_{a} [pos_J(a)]` (`poincareJ`) over all positions `a : Fin m`, where `pos_J(a)` is the
position of `a` in its `J`-block (`posInBlock`, counting from `1`) and
`[c] = 1 + v^{-2} + ⋯ + v^{-2(c-1)}` (`qint`).

* `resK_comp_extK : [res_J] ∘ [ext_J] = P_J • id` on `[^J𝓑^∅]`, for **every** `J ⊆ S`
  (`k` a domain).  The proof is an induction on `J`: removing the largest `a ∈ J` splits off the
  last variable `x_q` of its block (`q = a + 1`), `R^{J \ {a}}` is free over `R^J` with basis
  `1, x_q, …, x_q^{b-1}` (`Soergel/Freeness.lean`), and `ext`, `res` factor through
  `R^{J \ {a}}` (`stepK_comp_left/right`).  So we use the bases step by step, which amounts to
  the tower basis `∏ x_j^{a_j}`, `a_j < pos(j)`.
* `poincareJ_ne_zero : P_J ≠ 0` (its value at `v = 1` is `∏_a pos_J(a) ≠ 0`).
-/

@[expose] public section

open CategoryTheory MvPolynomial

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### The polynomial `P_J` -/

/-- The quantum integer `[c] = 1 + v^{-2} + ⋯ + v^{-2(c-1)}` (Poincaré polynomial of `R^{J'}`
over `R^J` when one variable is split off a block of size `c`). -/
noncomputable def qint (c : ℕ) : LaurentPolynomial ℤ :=
  ∑ r ∈ Finset.range c, LaurentPolynomial.T (-(2 * (r : ℤ)))

@[simp] lemma qint_one : qint 1 = 1 := by simp [qint]

lemma qint_eq_sum_fin (c : ℕ) :
    qint c = ∑ r : Fin c, (LaurentPolynomial.T (-(2 * ((r : ℕ) : ℤ))) : LaurentPolynomial ℤ) :=
  (Fin.sum_univ_eq_sum_range (fun r => (LaurentPolynomial.T (-(2 * (r : ℤ))) :
    LaurentPolynomial ℤ)) c).symm

/-- The position of `a` in its `J`-block (counted from `1`): `#{c ∈ block(a) | c ≤ a}`. -/
noncomputable def posInBlock (J : Set (Fin (m - 1))) (a : Fin m) : ℕ :=
  ((blockOf J a).filter (· ≤ a)).card

lemma one_le_posInBlock (J : Set (Fin (m - 1))) (a : Fin m) : 1 ≤ posInBlock J a :=
  Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨self_mem_blockOf J a, le_rfl⟩⟩

/-- **The Poincaré polynomial `P_J = ∑_{w ∈ W_J} v^{-2ℓ(w)}` of the parabolic subgroup `W_J`**,
written as `∏_{a} [pos_J(a)]`; for each `J`-block of size `b` the factors are
`[1] [2] ⋯ [b]`, so `P_J = ∏_{blocks} ∏_{j=1}^{b} (1 + v^{-2} + ⋯ + v^{-2(j-1)})`. -/
noncomputable def poincareJ (J : Set (Fin (m - 1))) : LaurentPolynomial ℤ :=
  ∏ a : Fin m, qint (posInBlock J a)

lemma poincareJ_empty : poincareJ (m := m) ∅ = 1 := by
  refine Finset.prod_eq_one fun a _ => ?_
  have : posInBlock (∅ : Set (Fin (m - 1))) a = 1 := by
    rw [posInBlock, Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext c
    simp only [Finset.mem_filter, mem_blockOf, SameBlock.empty_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · rintro rfl; exact ⟨rfl, le_rfl⟩
  rw [this, qint_one]

/-- `P_J(1) = ∏_a pos_J(a)` (`= |W_J|`). -/
lemma eval_one_poincareJ (J : Set (Fin (m - 1))) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (poincareJ J) = ∏ a : Fin m, (posInBlock J a : ℤ) := by
  rw [poincareJ, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [qint, map_sum]

/-- **`P_J ≠ 0`.** -/
theorem poincareJ_ne_zero (J : Set (Fin (m - 1))) : poincareJ J ≠ 0 := by
  intro h
  have h1 := eval_one_poincareJ J
  rw [h, map_zero] at h1
  exact (Finset.prod_ne_zero_iff.2 fun a _ => by
    have := one_le_posInBlock J a
    omega) h1.symm

/-! ### Splitting off the last variable of the block of the largest element of `J` -/

section Max

variable {J : Set (Fin (m - 1))} {a : Fin (m - 1)}

/-- If `a ∈ J` is the largest element, no `J`-block straddles position `a + 1`. -/
lemma max_le_of_sameBlock (hmax : ∀ j ∈ J, j ≤ a) {x y : Fin m} (h : SameBlock J x y)
    (h1 : min (x : ℕ) y ≤ a + 1) : max (x : ℕ) y ≤ a + 1 := by
  by_contra h2
  have hlt : (a : ℕ) + 1 < m - 1 := by have := x.isLt; have := y.isLt; omega
  have := hmax ⟨a + 1, hlt⟩ (h ⟨a + 1, hlt⟩ h1 (by simp only; omega))
  rw [Fin.le_iff_val_le_val] at this
  simp at this

/-- Removing the largest element `a` of `J` singles out the position `q = a + 1` (the last
variable of its block). -/
lemma singlesOut_max (ha : a ∈ J) (hmax : ∀ j ∈ J, j ≤ a) :
    SinglesOut J (J \ {a}) ⟨a + 1, by omega⟩ := by
  intro x y
  have e : J \ {a} = J \ {j | (j : ℕ) = a} := by
    ext j
    simp [Fin.ext_iff]
  rw [e, SameBlock.diff_iff, Fin.ext_iff, Fin.ext_iff]
  simp only
  refine and_congr_right fun hJ => ?_
  have h1 := max_le_of_sameBlock hmax hJ
  have := ha
  omega

lemma le_of_sameBlock_max (hmax : ∀ j ∈ J, j ≤ a) {c : Fin m}
    (h : SameBlock J ⟨a + 1, by omega⟩ c) : (c : ℕ) ≤ a + 1 := by
  have := max_le_of_sameBlock hmax h (by simp)
  simp only at this
  omega

/-- `P_J = [b] P_{J \ {a}}` with `b` the size of the block of `q = a + 1`. -/
lemma poincareJ_eq_mul (ha : a ∈ J) (hmax : ∀ j ∈ J, j ≤ a) :
    poincareJ J = qint (blockOf J ⟨a + 1, by omega⟩).card * poincareJ (J \ {a}) := by
  classical
  set q : Fin m := ⟨a + 1, by omega⟩ with hq
  have hS := singlesOut_max ha hmax
  have hq1 : posInBlock J q = (blockOf J q).card := by
    rw [posInBlock, Finset.filter_true_of_mem]
    intro c hc
    rw [Fin.le_iff_val_le_val]
    exact le_of_sameBlock_max hmax (mem_blockOf.1 hc)
  have hq2 : posInBlock (J \ {a}) q = 1 := by
    rw [posInBlock, hS.blockOf_self, Finset.filter_singleton, ite_eq_left_iff.2 (fun h => absurd le_rfl h),
      Finset.card_singleton]
  have hne : ∀ x, x ≠ q → posInBlock (J \ {a}) x = posInBlock J x := by
    intro x hx
    rw [posInBlock, posInBlock, hS.blockOf_of_ne hx, Finset.filter_erase]
    refine congrArg Finset.card (Finset.erase_eq_of_notMem fun hmem => hx ?_)
    rw [Finset.mem_filter, mem_blockOf] at hmem
    have h1 := le_of_sameBlock_max hmax hmem.1.symm
    rw [Fin.le_iff_val_le_val] at hmem
    exact Fin.ext (by simp only [hq] at hmem h1 ⊢; omega)
  rw [poincareJ, poincareJ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hq1, hq2, qint_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [hne x (Finset.ne_of_mem_erase hx)]

end Max

/-! ### `[res_J] ∘ [ext_J] = P_J` -/

variable [IsDomain k]

/-- `[R^J ⊗_{R^{J'}} -] ∘ [R^{J'} ⊗_{R^J} -] = [b] id` on `[^J𝓑^∅]`, when `J' = J \ {a}` with `a`
the largest element of `J` and `b` the size of the block of `a + 1`. -/
lemma stepK_res_ext_max {J : Set (Fin (m - 1))} {a : Fin (m - 1)} (ha : a ∈ J)
    (hmax : ∀ j ∈ J, j ≤ a) :
    (stepK k m J (J \ {a})).comp (stepK k m (J \ {a}) J) =
      qint (blockOf J ⟨a + 1, by omega⟩).card • LinearMap.id := by
  have hB : HasHomBasis k (J \ {a}) (J ∩ J) (Fin (blockOf J ⟨a + 1, by omega⟩).card)
      (fun r => (r : ℕ)) := by
    rw [Set.inter_self]
    exact hasHomBasis_of_singlesOut (k := k) (singlesOut_max ha hmax) rfl
  rw [stepK_comp_eq_sum Set.sdiff_subset Set.sdiff_subset hB, stepK_self,
    qint_eq_sum_fin]

/-- **Lemma 7.4 (proof): `res_J ∘ ext_J ≅ ⨁_{w ∈ W_J} (-){-2ℓ(w)}` on split Grothendieck groups**:
`[res_J]([ext_J](x)) = P_J • x` for all `x ∈ [^J𝓑^∅]`, for every `J ⊆ S` (`k` a domain). -/
theorem resK_comp_extK (J : Set (Fin (m - 1))) :
    (resK k m J).comp (extK k m J) = poincareJ J • LinearMap.id := by
  classical
  show (stepK k m J ∅).comp (stepK k m ∅ J) = _
  obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin (m - 1)), ((S : Set (Fin (m - 1))) = J) :=
    ⟨J.toFinset, Set.coe_toFinset J⟩
  induction S using Finset.induction_on_max with
  | empty =>
    rw [Finset.coe_empty, stepK_self, poincareJ_empty, LinearMap.id_comp]
    ext x
    exact (one_smul (LaurentPolynomial ℤ) (x : KSing k m ∅)).symm
  | insert a S hlt ih =>
    set J : Set (Fin (m - 1)) := ((insert a S : Finset (Fin (m - 1))) : Set (Fin (m - 1)))
    have ha : a ∈ J := by simp [J]
    have hmax : ∀ j ∈ J, j ≤ a := by
      intro j hj
      simp only [J, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj
      rcases hj with rfl | hj
      · exact le_rfl
      · exact (hlt j hj).le
    have hJ' : J \ {a} = (S : Set (Fin (m - 1))) := by
      simp only [J, Finset.coe_insert]
      exact Set.insert_sdiff_self_of_notMem fun h => lt_irrefl a (hlt a h)
    have e1 := stepK_comp_left (k := k) (K := ∅) (Set.sdiff_subset : J \ {a} ⊆ J) (by simp)
    have e2 := stepK_comp_right (k := k) (J := ∅) (Set.sdiff_subset : J \ {a} ⊆ J) (by simp)
    have key : (stepK k m J ∅).comp (stepK k m ∅ J) = (stepK k m J (J \ {a})).comp
        (((stepK k m (J \ {a}) ∅).comp (stepK k m ∅ (J \ {a}))).comp (stepK k m (J \ {a}) J)) := by
      rw [← e1, ← e2]
      simp only [LinearMap.comp_assoc]
    have ih' : (stepK k m (J \ {a}) ∅).comp (stepK k m ∅ (J \ {a})) =
        poincareJ (J \ {a}) • LinearMap.id := by
      rw [hJ']
      exact ih
    rw [key, ih', LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul,
      stepK_res_ext_max ha hmax, smul_smul, poincareJ_eq_mul ha hmax, mul_comm]

/-- **`[res_J]([ext_J](x)) = P_J • x`**. -/
theorem resK_extK (J : Set (Fin (m - 1))) (x : KSing k m J) :
    resK k m J (extK k m J x) = poincareJ J • x := by
  have := congrArg (fun f => f x) (resK_comp_extK (k := k) J)
  simpa using this

end Vmn

end CatSW
