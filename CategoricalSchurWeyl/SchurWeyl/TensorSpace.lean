/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset

/-!
# Quantum tensor space (paper, Section 2.3.4 `ss:conventions`)

Let `A` be a commutative ring and `v : Aˣ` a unit (the paper's `𝒜'`, a commutative algebra over
`𝒜 = ℤ[v, v⁻¹]`; the universal case is `A = LaurentPolynomial ℤ`, `v = T 1`).

* `Tensor A n m` is the free `A`-module with basis `u t`, `t : Fin m → Fin (n+1)`; this is
  `V_A^{⊗ m}` with `V_A` free on `u_1, …, u_{n+1}` (indexed here by `Fin (n+1)`) and
  `u t = u_{t_1} ⊗ ⋯ ⊗ u_{t_m}`.  The colours `i ∈ I = {1, …, n}` are `i : Fin n`; the paper's
  `i` and `i+1` are `i.castSucc` and `i.succ`.
* `kOp v i`, `eOp v i`, `fOp v i` are the actions of `K_i`, `E_i`, `F_i` (given by closed formulas,
  obtained by iterating the coproduct; the lemmas `eOp_cons`, `fOp_cons`, `kOp_cons` certify that
  they agree with `Δ(E_i) = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ(F_i) = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`,
  `Δ(K_i) = K_i ⊗ K_i`).
* `eDiv v i r`, `fDiv v i r` are the divided powers `E_i^{(r)}`, `F_i^{(r)}`, given by explicit
  formulas, with `qFact v r • eDiv v i r = eOp v i ^ r` (`qFact_smul_eDiv`).
* `proj μ` is the weight projection (`1_μ` of `U̇`), `udotCentralizer` is `End_{U̇}(V^{⊗ m})`.

The operators `eOp`/`fOp` and `eDiv`/`fDiv` are special cases of the generic operators `stepOp`
and `divOp` (a "change one entry `src` into `tgt`" operator, weighted by the number of entries
equal to `tgt`/`src` on one side), which allows us to treat `E` and `F` simultaneously.
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

/-! ## Tensor space and its basis -/

/-- The tensor space `V_A^{⊗ m}`, `V_A = A^{n+1}`: the free `A`-module on multi-indices
`t : Fin m → Fin (n+1)`. -/
abbrev Tensor (A : Type*) [CommRing A] (n m : ℕ) := (Fin m → Fin (n+1)) →₀ A

section Basic

variable {A : Type*} [CommRing A] {n m : ℕ}

/-- The basis vector `u_t = u_{t_1} ⊗ ⋯ ⊗ u_{t_m}`. -/
def u (t : Fin m → Fin (n+1)) : Tensor A n m := Finsupp.single t 1

/-- The `A`-linear endomorphism of tensor space with prescribed values on the basis vectors. -/
def basisOp (f : (Fin m → Fin (n+1)) → Tensor A n m) : Tensor A n m →ₗ[A] Tensor A n m :=
  Finsupp.linearCombination A f

@[simp] lemma basisOp_u (f : (Fin m → Fin (n+1)) → Tensor A n m) (t : Fin m → Fin (n+1)) :
    basisOp f (u t) = f t := by
  simp [basisOp, u]

/-- Linear maps out of tensor space are determined by their values on the basis. -/
lemma Tensor.hom_ext {M : Type*} [AddCommMonoid M] [Module A M]
    {f g : Tensor A n m →ₗ[A] M} (h : ∀ t, f (u t) = g (u t)) : f = g :=
  Finsupp.lhom_ext' fun t => LinearMap.ext_ring (h t)

/-- `(cons j)_*`: the linear map `u t' ↦ u (Fin.cons j t')`, i.e. `x ↦ u_j ⊗ x`. -/
def consMap (j : Fin (n+1)) : Tensor A n m →ₗ[A] Tensor A n (m+1) :=
  Finsupp.lmapDomain A A (fun t : Fin m → Fin (n+1) => (Fin.cons j t : Fin (m+1) → Fin (n+1)))

@[simp] lemma consMap_u (j : Fin (n+1)) (t : Fin m → Fin (n+1)) :
    consMap (A := A) j (u t) = u (Fin.cons j t) := by
  simp [consMap, u]

/-- Linear maps out of `V^{⊗ (m+1)}` are determined by their restrictions to the
`u_j ⊗ V^{⊗ m}`. -/
lemma Tensor.hom_ext_cons {M : Type*} [AddCommMonoid M] [Module A M]
    {f g : Tensor A n (m+1) →ₗ[A] M} (h : ∀ j, f ∘ₗ consMap j = g ∘ₗ consMap j) : f = g := by
  apply Tensor.hom_ext
  intro t
  have := LinearMap.congr_fun (h (t 0)) (u (Fin.tail t))
  simpa [Fin.cons_self_tail] using this

/-! ## Integer powers of `v` -/

/-- `vpow v k = v ^ k ∈ A` for an integer `k`. -/
def vpow (v : Aˣ) (k : ℤ) : A := ((v ^ k : Aˣ) : A)

variable (v : Aˣ)

@[simp] lemma vpow_zero : vpow v 0 = 1 := by simp [vpow]

lemma vpow_add (a b : ℤ) : vpow v (a + b) = vpow v a * vpow v b := by
  simp [vpow, zpow_add]

@[simp] lemma vpow_one : vpow v 1 = v := by simp [vpow]

@[simp] lemma vpow_neg_one : vpow v (-1) = ((v⁻¹ : Aˣ) : A) := by simp [vpow]

lemma vpow_mul_vpow (a b : ℤ) : vpow v a * vpow v b = vpow v (a + b) := (vpow_add v a b).symm

lemma vpow_mul_vpow_mul (a b : ℤ) (x : A) : vpow v a * (vpow v b * x) = vpow v (a + b) * x := by
  rw [← mul_assoc, vpow_mul_vpow]

lemma vpow_smul_vpow_smul {M : Type*} [AddCommGroup M] [Module A M] (a b : ℤ) (x : M) :
    vpow v a • vpow v b • x = vpow v (a + b) • x := by
  rw [smul_smul, vpow_mul_vpow]

lemma vpow_mul_nat (a : ℤ) (k : ℕ) : vpow v (a * k) = vpow v a ^ k := by
  simp [vpow, zpow_mul]

lemma vpow_pow (a : ℤ) (k : ℕ) : vpow v a ^ k = vpow v (a * k) := (vpow_mul_nat v a k).symm

lemma mul_vpow_mul_vpow (x : A) (a b : ℤ) : x * vpow v a * vpow v b = x * vpow v (a + b) := by
  rw [mul_assoc, vpow_mul_vpow]

/-- Normalization tactic for identities between Laurent polynomials in a unit `v`:
`↑v` and `↑v⁻¹` are replaced by `vpow v 1`, `vpow v (-1)`, products of powers are merged and
the exponents normalized. -/
syntax "vring " term : tactic

macro_rules
  | `(tactic| vring $v) => `(tactic| (
      try simp only [← vpow_neg_one $v]
      try simp only [← vpow_one $v]
      try ring_nf
      try simp only [vpow_pow, vpow_mul_vpow, mul_vpow_mul_vpow, vpow_mul_vpow_mul]
      try ring_nf
      try simp only [vpow_pow, vpow_mul_vpow, mul_vpow_mul_vpow, vpow_mul_vpow_mul]
      try ring_nf
      try simp only [vpow_zero]
      try ring_nf))

/-- Images of powers of `v` under ring homomorphisms. -/
lemma map_vpow {B : Type*} [CommRing B] (φ : A →+* B) (w : Bˣ) (hw : φ v = w) (k : ℤ) :
    φ (vpow v k) = vpow w k := by
  have : Units.map (φ : A →* B) v = w := Units.ext (by simpa using hw)
  simp only [vpow]
  rw [← this, ← map_zpow]
  rfl

/-! ## Quantum integers and factorials -/

/-- The quantum integer `[s] = ∑_{j<s} v^{s-1-2j} = v^{s-1} + v^{s-3} + ⋯ + v^{1-s}`. -/
def qInt (s : ℕ) : A := ∑ j ∈ range s, vpow v ((s : ℤ) - 1 - 2 * j)

/-- The quantum factorial `[r]! = [1] [2] ⋯ [r]`. -/
def qFact (r : ℕ) : A := ∏ s ∈ range r, qInt v (s + 1)

@[simp] lemma qInt_zero : qInt v 0 = 0 := by simp [qInt]

@[simp] lemma qInt_one : qInt v 1 = 1 := by simp [qInt]

lemma qInt_succ (s : ℕ) : qInt v (s + 1) = vpow v s + vpow v (-1) * qInt v s := by
  simp only [qInt, Finset.mul_sum, vpow_mul_vpow]
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; push_cast; ring

/-- `(v - v⁻¹) [s] = v^s - v^{-s}`. -/
lemma sub_mul_qInt (s : ℕ) :
    ((v : A) - ((v⁻¹ : Aˣ) : A)) * qInt v s = vpow v s - vpow v (-s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [qInt_succ, mul_add, mul_left_comm, ih, ← vpow_one v, ← vpow_neg_one v]
    simp only [mul_sub, sub_mul, vpow_mul_vpow]
    push_cast
    ring_nf

@[simp] lemma qFact_zero : qFact v 0 = 1 := by simp [qFact]

lemma qFact_succ (r : ℕ) : qFact v (r + 1) = qFact v r * qInt v (r + 1) := by
  simp [qFact, Finset.prod_range_succ]

/-- `[r+1] v^{X + r} = ∑_{j ≤ r} v^{X + 2j}`. -/
lemma qInt_mul_vpow (r : ℕ) (X : ℤ) :
    qInt v (r + 1) * vpow v (X + r) = ∑ j ∈ range (r + 1), vpow v (X + 2 * j) := by
  rw [qInt, Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [vpow_mul_vpow]
  congr 1
  have : (r + 1 - 1 - j : ℕ) = r - j := by omega
  rw [this, Nat.cast_sub (by omega)]
  push_cast
  ring

end Basic

/-! ## Combinatorics of multi-indices -/

section Combinatorics

variable {n m : ℕ}

/-- The content (weight) of a multi-index: `content t j = #{a | t a = j}`. -/
def content (t : Fin m → Fin (n+1)) (j : Fin (n+1)) : ℕ := #{a | t a = j}

/-- The exponent of `K_i` on `u_t`: `μ_i - μ_{i+1}` where `μ = content t`. -/
def wexp (i : Fin n) (t : Fin m → Fin (n+1)) : ℤ :=
  (content t i.castSucc : ℤ) - content t i.succ

/-- The exponent of `K_i` on `u_j`: `δ_{ij} - δ_{i+1,j}`. -/
def kexp (i : Fin n) (j : Fin (n+1)) : ℤ :=
  (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0)

variable (rel : Fin m → Fin m → Prop) [DecidableRel rel]

/-- `cntRel rel t a c = #{b | rel a b ∧ t b = c}` (with `rel a b = a < b` this counts the entries
equal to `c` to the right of position `a`, with `rel a b = b < a` those to the left). -/
def cntRel (t : Fin m → Fin (n+1)) (a : Fin m) (c : Fin (n+1)) : ℕ := #{b | rel a b ∧ t b = c}

/-- The exponent of the generic one-step operator: `#{b | rel a b, t b = tgt} - #{b | rel a b, t b = src}`. -/
def dRel (src tgt : Fin (n+1)) (t : Fin m → Fin (n+1)) (a : Fin m) : ℤ :=
  (cntRel rel t a tgt : ℤ) - cntRel rel t a src

/-- The positions `a` with `t a = c`. -/
def posSet (t : Fin m → Fin (n+1)) (c : Fin (n+1)) : Finset (Fin m) := {a | t a = c}

/-- `t` with all the entries at positions in `P` changed to `c`. -/
def setTo (t : Fin m → Fin (n+1)) (P : Finset (Fin m)) (c : Fin (n+1)) : Fin m → Fin (n+1) :=
  fun a => if a ∈ P then c else t a

@[simp] lemma mem_posSet {t : Fin m → Fin (n+1)} {c : Fin (n+1)} {a : Fin m} :
    a ∈ posSet t c ↔ t a = c := by simp [posSet]

@[simp] lemma setTo_empty (t : Fin m → Fin (n+1)) (c : Fin (n+1)) : setTo t ∅ c = t := by
  funext a; simp [setTo]

lemma setTo_singleton (t : Fin m → Fin (n+1)) (a : Fin m) (c : Fin (n+1)) :
    setTo t {a} c = update t a c := by
  funext b; by_cases h : b = a <;> simp [setTo, h]

lemma update_setTo (t : Fin m → Fin (n+1)) (P : Finset (Fin m)) (a : Fin m) (c : Fin (n+1)) :
    update (setTo t P c) a c = setTo t (insert a P) c := by
  funext b; by_cases h : b = a <;> simp [setTo, h]

lemma posSet_setTo {t : Fin m → Fin (n+1)} {P : Finset (Fin m)} {src tgt : Fin (n+1)}
    (hne : src ≠ tgt) : posSet (setTo t P tgt) src = posSet t src \ P := by
  ext a; by_cases h : a ∈ P <;> simp [setTo, h, Ne.symm hne]

/-- Counting in `ℤ` as a sum of indicators. -/
lemma cntRel_eq_sum (t : Fin m → Fin (n+1)) (a : Fin m) (c : Fin (n+1)) :
    (cntRel rel t a c : ℤ) = ∑ b, if rel a b ∧ t b = c then 1 else 0 := by
  rw [cntRel, Finset.natCast_card_filter]

lemma card_filter_eq_sum (P : Finset (Fin m)) (a : Fin m) :
    ((P.filter (rel a)).card : ℤ) = ∑ b, if b ∈ P ∧ rel a b then 1 else 0 := by
  rw [Finset.natCast_card_filter]
  simp only [ite_and]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma cntRel_setTo_tgt {t : Fin m → Fin (n+1)} {P : Finset (Fin m)} {src tgt : Fin (n+1)}
    (hne : src ≠ tgt) (hP : P ⊆ posSet t src) (a : Fin m) :
    (cntRel rel (setTo t P tgt) a tgt : ℤ) = cntRel rel t a tgt + (P.filter (rel a)).card := by
  rw [cntRel_eq_sum, cntRel_eq_sum, card_filter_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ P
  · have : t b = src := mem_posSet.1 (hP hb)
    simp [setTo, hb, this, hne]
  · simp [setTo, hb]

lemma cntRel_setTo_src {t : Fin m → Fin (n+1)} {P : Finset (Fin m)} {src tgt : Fin (n+1)}
    (hne : src ≠ tgt) (hP : P ⊆ posSet t src) (a : Fin m) :
    (cntRel rel (setTo t P tgt) a src : ℤ) = cntRel rel t a src - (P.filter (rel a)).card := by
  rw [cntRel_eq_sum, cntRel_eq_sum, card_filter_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ P
  · have : t b = src := mem_posSet.1 (hP hb)
    by_cases hr : rel a b <;> simp [setTo, hb, this, Ne.symm hne, hr]
  · simp [setTo, hb]

lemma dRel_setTo {t : Fin m → Fin (n+1)} {P : Finset (Fin m)} {src tgt : Fin (n+1)}
    (hne : src ≠ tgt) (hP : P ⊆ posSet t src) (a : Fin m) :
    dRel rel src tgt (setTo t P tgt) a = dRel rel src tgt t a + 2 * (P.filter (rel a)).card := by
  simp only [dRel, cntRel_setTo_tgt rel hne hP, cntRel_setTo_src rel hne hP]
  ring

/-- Counting lemma: if `rel` is `<`, then `a ↦ #{b ∈ Q | a < b}` is a bijection `Q ≃ range #Q`. -/
lemma sum_card_filter_lt {M : Type*} [AddCommMonoid M] (Q : Finset (Fin m)) (g : ℕ → M) :
    ∑ a ∈ Q, g (Q.filter (fun b => a < b)).card = ∑ j ∈ range Q.card, g j := by
  induction Q using Finset.induction_on_max generalizing g with
  | empty => simp
  | insert M Q hM ih =>
    have hMQ : M ∉ Q := fun h => lt_irrefl _ (hM M h)
    rw [Finset.sum_insert hMQ, Finset.card_insert_of_notMem hMQ, Finset.sum_range_succ', add_comm]
    congr 1
    rotate_left
    · have : (insert M Q).filter (fun b => M < b) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false,
          not_and]
        rintro (rfl | hb) h
        · exact lt_irrefl _ h
        · exact lt_asymm h (hM b hb)
      simp [this]
    · rw [← ih (fun j => g (j + 1))]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : (insert M Q).filter (fun b => a < b) = insert M (Q.filter (fun b => a < b)) := by
        simp [Finset.filter_insert, hM a ha]
      rw [this, Finset.card_insert_of_notMem (by simp [hMQ])]

/-- Counting lemma for `rel a b = b < a`. -/
lemma sum_card_filter_gt {M : Type*} [AddCommMonoid M] (Q : Finset (Fin m)) (g : ℕ → M) :
    ∑ a ∈ Q, g (Q.filter (fun b => b < a)).card = ∑ j ∈ range Q.card, g j := by
  induction Q using Finset.induction_on_min generalizing g with
  | empty => simp
  | insert M Q hM ih =>
    have hMQ : M ∉ Q := fun h => lt_irrefl _ (hM M h)
    rw [Finset.sum_insert hMQ, Finset.card_insert_of_notMem hMQ, Finset.sum_range_succ', add_comm]
    congr 1
    rotate_left
    · have : (insert M Q).filter (fun b => b < M) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false,
          not_and]
        rintro (rfl | hb) h
        · exact lt_irrefl _ h
        · exact lt_asymm h (hM b hb)
      simp [this]
    · rw [← ih (fun j => g (j + 1))]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : (insert M Q).filter (fun b => b < a) = insert M (Q.filter (fun b => b < a)) := by
        simp [Finset.filter_insert, hM a ha]
      rw [this, Finset.card_insert_of_notMem (by simp [hMQ])]

/-- Reindexing pairs `(P, a)` with `a ∉ P` by `(P ∪ {a}, a)`. -/
lemma sum_powersetCard_sdiff {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α)
    (r : ℕ) (F : Finset α → α → M) :
    ∑ P ∈ S.powersetCard r, ∑ a ∈ S \ P, F (insert a P) a =
      ∑ Q ∈ S.powersetCard (r + 1), ∑ a ∈ Q, F Q a := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    refine ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
  · rintro ⟨Q, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    refine ⟨⟨(Finset.erase_subset _ _).trans h.1.1, ?_⟩, h.1.1 h.2, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem h.2, h.1.2]; rfl
  · rintro ⟨P, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨Q, a⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨P, a⟩ _; rfl

end Combinatorics

/-! ## Generic one-step and divided-power operators -/

section Generic

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}
variable (rel : Fin m → Fin m → Prop) [DecidableRel rel] (src tgt : Fin (n+1))

/-- The generic one-step operator: change one entry equal to `src` into `tgt`,
`u_t ↦ ∑_{a : t a = src} v^{dRel rel src tgt t a} u_{t[a ↦ tgt]}`. -/
def stepOp : Tensor A n m →ₗ[A] Tensor A n m :=
  basisOp fun t => ∑ a ∈ posSet t src, vpow v (dRel rel src tgt t a) • u (update t a tgt)

/-- The generic divided power: change `r` entries equal to `src` into `tgt`,
`u_t ↦ ∑_{P ⊆ {t = src}, |P| = r} v^{∑_{a ∈ P} dRel rel src tgt t a + r(r-1)/2} u_{t[P ↦ tgt]}`. -/
def divOp (r : ℕ) : Tensor A n m →ₗ[A] Tensor A n m :=
  basisOp fun t => ∑ P ∈ (posSet t src).powersetCard r,
    vpow v (∑ a ∈ P, dRel rel src tgt t a + r.choose 2) • u (setTo t P tgt)

lemma stepOp_u (t : Fin m → Fin (n+1)) : stepOp v rel src tgt (u t) =
    ∑ a ∈ posSet t src, vpow v (dRel rel src tgt t a) • u (update t a tgt) :=
  basisOp_u _ _

lemma divOp_u (r : ℕ) (t : Fin m → Fin (n+1)) : divOp v rel src tgt r (u t) =
    ∑ P ∈ (posSet t src).powersetCard r,
      vpow v (∑ a ∈ P, dRel rel src tgt t a + r.choose 2) • u (setTo t P tgt) :=
  basisOp_u _ _

lemma divOp_zero : divOp v rel src tgt 0 = 1 := by
  apply Tensor.hom_ext; intro t
  simp [divOp_u]

lemma divOp_one : divOp v rel src tgt 1 = stepOp v rel src tgt := by
  apply Tensor.hom_ext; intro t
  rw [divOp_u, stepOp_u, Finset.powersetCard_one, Finset.sum_map]
  simp [setTo_singleton]

/-- The key recursion `step ∘ div_r = [r+1] div_{r+1}`. -/
theorem stepOp_comp_divOp (hne : src ≠ tgt) (hirr : ∀ a, ¬ rel a a)
    (hcount : ∀ (Q : Finset (Fin m)) (g : ℕ → A),
      ∑ a ∈ Q, g (Q.filter (rel a)).card = ∑ j ∈ range Q.card, g j) (r : ℕ) :
    stepOp v rel src tgt ∘ₗ divOp v rel src tgt r =
      qInt v (r + 1) • divOp v rel src tgt (r + 1) := by
  apply Tensor.hom_ext; intro t
  rw [LinearMap.comp_apply, LinearMap.smul_apply, divOp_u, divOp_u, map_sum, Finset.smul_sum]
  have step1 : ∀ P ∈ (posSet t src).powersetCard r,
      stepOp v rel src tgt (vpow v (∑ a ∈ P, dRel rel src tgt t a + r.choose 2) •
        u (setTo t P tgt)) =
      ∑ a ∈ posSet t src \ P, vpow v (∑ b ∈ insert a P, dRel rel src tgt t b + r.choose 2 +
        2 * ((insert a P).filter (rel a)).card) • u (setTo t (insert a P) tgt) := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    rw [map_smul, stepOp_u, posSet_setTo hne, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_sdiff] at ha
    rw [smul_smul, vpow_mul_vpow, dRel_setTo rel hne hP.1, update_setTo, Finset.sum_insert ha.2,
      Finset.filter_insert]
    simp only [hirr a, ite_false]
    congr 2; ring
  rw [Finset.sum_congr rfl step1, sum_powersetCard_sdiff (posSet t src) r (fun Q a =>
    vpow v (∑ b ∈ Q, dRel rel src tgt t b + r.choose 2 + 2 * (Q.filter (rel a)).card) •
      u (setTo t Q tgt))]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.mem_powersetCard] at hQ
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  rw [hcount Q (fun j => vpow v (∑ b ∈ Q, dRel rel src tgt t b + r.choose 2 + 2 * j)), hQ.2]
  have hc : ((r + 1).choose 2 : ℤ) = r.choose 2 + r := by
    have := Nat.choose_succ_succ' r 1
    simp only [Nat.reduceAdd, Nat.choose_one_right] at this
    rw [this]; push_cast; ring
  rw [hc, ← add_assoc, qInt_mul_vpow]

end Generic

/-! ## The operators `K_i`, `E_i`, `F_i` and the divided powers -/

section Ops

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

/-- `K_i` acting on tensor space: `K_i u_t = v^{μ_i - μ_{i+1}} u_t`, `μ = content t`. -/
def kOp (i : Fin n) : Tensor A n m →ₗ[A] Tensor A n m :=
  basisOp fun t => vpow v (wexp i t) • u t

/-- `E_i` acting on tensor space (closed formula for the iterated coproduct, see `eOp_u`). -/
def eOp (i : Fin n) : Tensor A n m →ₗ[A] Tensor A n m :=
  stepOp v (fun a b : Fin m => a < b) i.succ i.castSucc

/-- `F_i` acting on tensor space (closed formula for the iterated coproduct, see `fOp_u`). -/
def fOp (i : Fin n) : Tensor A n m →ₗ[A] Tensor A n m :=
  stepOp v (fun a b : Fin m => b < a) i.castSucc i.succ

/-- The divided power `E_i^{(r)}` (explicit formula, see `eDiv_u` and `qFact_smul_eDiv`). -/
def eDiv (i : Fin n) (r : ℕ) : Tensor A n m →ₗ[A] Tensor A n m :=
  divOp v (fun a b : Fin m => a < b) i.succ i.castSucc r

/-- The divided power `F_i^{(r)}` (explicit formula, see `fDiv_u` and `qFact_smul_fDiv`). -/
def fDiv (i : Fin n) (r : ℕ) : Tensor A n m →ₗ[A] Tensor A n m :=
  divOp v (fun a b : Fin m => b < a) i.castSucc i.succ r

lemma kOp_u (i : Fin n) (t : Fin m → Fin (n+1)) : kOp v i (u t) = vpow v (wexp i t) • u t :=
  basisOp_u _ _

/-- The closed formula for `E_i`:
`E_i u_t = ∑_{a : t_a = i+1} v^{#{b > a | t_b = i} - #{b > a | t_b = i+1}} u_{t[a ↦ i]}`. -/
lemma eOp_u (i : Fin n) (t : Fin m → Fin (n+1)) :
    eOp v i (u t) = ∑ a ∈ univ.filter (fun a => t a = i.succ),
      vpow v ((#{b | a < b ∧ t b = i.castSucc} : ℤ) - #{b | a < b ∧ t b = i.succ}) •
        u (update t a i.castSucc) :=
  basisOp_u _ _

/-- The closed formula for `F_i`:
`F_i u_t = ∑_{a : t_a = i} v^{-(#{b < a | t_b = i} - #{b < a | t_b = i+1})} u_{t[a ↦ i+1]}`. -/
lemma fOp_u (i : Fin n) (t : Fin m → Fin (n+1)) :
    fOp v i (u t) = ∑ a ∈ univ.filter (fun a => t a = i.castSucc),
      vpow v (-((#{b | b < a ∧ t b = i.castSucc} : ℤ) - #{b | b < a ∧ t b = i.succ})) •
        u (update t a i.succ) := by
  rw [fOp, stepOp_u]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [neg_sub]; rfl

/-- The explicit formula for `E_i^{(r)}`: sum over the sets `P` of `r` positions with entry `i+1`,
changed to `i`, with exponent `∑_{a ∈ P} (#{b > a | t_b = i} - #{b > a | t_b = i+1}) + r(r-1)/2`. -/
lemma eDiv_u (i : Fin n) (r : ℕ) (t : Fin m → Fin (n+1)) :
    eDiv v i r (u t) = ∑ P ∈ (univ.filter (fun a => t a = i.succ)).powersetCard r,
      vpow v (∑ a ∈ P, ((#{b | a < b ∧ t b = i.castSucc} : ℤ) - #{b | a < b ∧ t b = i.succ}) +
        r.choose 2) • u (setTo t P i.castSucc) :=
  basisOp_u _ _

/-- The explicit formula for `F_i^{(r)}`: sum over the sets `P` of `r` positions with entry `i`,
changed to `i+1`, with exponent `-∑_{a ∈ P} (#{b < a | t_b = i} - #{b < a | t_b = i+1}) + r(r-1)/2`. -/
lemma fDiv_u (i : Fin n) (r : ℕ) (t : Fin m → Fin (n+1)) :
    fDiv v i r (u t) = ∑ P ∈ (univ.filter (fun a => t a = i.castSucc)).powersetCard r,
      vpow v (-∑ a ∈ P, ((#{b | b < a ∧ t b = i.castSucc} : ℤ) - #{b | b < a ∧ t b = i.succ}) +
        r.choose 2) • u (setTo t P i.succ) := by
  rw [fDiv, divOp_u]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_neg_distrib]
  simp only [neg_sub]; rfl

@[simp] lemma eDiv_zero (i : Fin n) : eDiv (m := m) v i 0 = 1 := divOp_zero _ _ _ _
@[simp] lemma fDiv_zero (i : Fin n) : fDiv (m := m) v i 0 = 1 := divOp_zero _ _ _ _
@[simp] lemma eDiv_one (i : Fin n) : eDiv (m := m) v i 1 = eOp v i := divOp_one _ _ _ _
@[simp] lemma fDiv_one (i : Fin n) : fDiv (m := m) v i 1 = fOp v i := divOp_one _ _ _ _

lemma castSucc_ne_succ (i : Fin n) : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne

/-- `E_i E_i^{(r)} = [r+1] E_i^{(r+1)}`. -/
theorem eOp_comp_eDiv (i : Fin n) (r : ℕ) :
    eOp (m := m) v i ∘ₗ eDiv v i r = qInt v (r + 1) • eDiv v i (r + 1) :=
  stepOp_comp_divOp v (fun a b : Fin m => a < b) _ _ (castSucc_ne_succ i).symm (fun a => lt_irrefl a)
    (fun Q g => sum_card_filter_lt Q g) r

/-- `F_i F_i^{(r)} = [r+1] F_i^{(r+1)}`. -/
theorem fOp_comp_fDiv (i : Fin n) (r : ℕ) :
    fOp (m := m) v i ∘ₗ fDiv v i r = qInt v (r + 1) • fDiv v i (r + 1) :=
  stepOp_comp_divOp v (fun a b : Fin m => b < a) _ _ (castSucc_ne_succ i) (fun a => lt_irrefl a)
    (fun Q g => sum_card_filter_gt Q g) r

/-- `[r]! E_i^{(r)} = E_i^r`. -/
theorem qFact_smul_eDiv (i : Fin n) (r : ℕ) :
    qFact v r • eDiv (m := m) v i r = eOp v i ^ r := by
  induction r with
  | zero => simp [Module.End.one_eq_id]
  | succ r ih =>
    rw [pow_succ', ← ih, mul_smul_comm, Module.End.mul_eq_comp, eOp_comp_eDiv, smul_smul,
      qFact_succ]

/-- `[r]! F_i^{(r)} = F_i^r`. -/
theorem qFact_smul_fDiv (i : Fin n) (r : ℕ) :
    qFact v r • fDiv (m := m) v i r = fOp v i ^ r := by
  induction r with
  | zero => simp [Module.End.one_eq_id]
  | succ r ih =>
    rw [pow_succ', ← ih, mul_smul_comm, Module.End.mul_eq_comp, fOp_comp_fDiv, smul_smul,
      qFact_succ]

end Ops

/-! ## Validation: the coproduct formulas

With respect to the decomposition `V^{⊗(m+1)} = V ⊗ V^{⊗ m}`, `u_{cons j t'} = u_j ⊗ u_{t'}`, the
closed formulas satisfy `E = E ⊗ K + 1 ⊗ E`, `F = F ⊗ 1 + K⁻¹ ⊗ F`, `K = K ⊗ K`. -/

section Cons

variable {n m : ℕ}

lemma card_filter_fin_succ (p : Fin (m+1) → Prop) [DecidablePred p] :
    #{b | p b} = (if p 0 then 1 else 0) + #{b : Fin m | p b.succ} := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

lemma content_cons (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) (c : Fin (n+1)) :
    content (Fin.cons j t' : Fin (m+1) → Fin (n+1)) c = (if j = c then 1 else 0) + content t' c := by
  simp only [content]
  rw [card_filter_fin_succ]
  simp

lemma wexp_cons (i : Fin n) (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) :
    wexp i (Fin.cons j t' : Fin (m+1) → Fin (n+1)) = kexp i j + wexp i t' := by
  simp only [wexp, kexp, content_cons]
  push_cast
  ring

lemma cntRel_lt_cons_zero (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) (c : Fin (n+1)) :
    cntRel (fun a b : Fin (m+1) => a < b) (Fin.cons j t' : Fin (m+1) → Fin (n+1)) 0 c =
      content t' c := by
  simp only [cntRel, content]
  rw [card_filter_fin_succ]
  simp [Fin.succ_pos]

lemma cntRel_lt_cons_succ (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) (a : Fin m) (c : Fin (n+1)) :
    cntRel (fun a b : Fin (m+1) => a < b) (Fin.cons j t' : Fin (m+1) → Fin (n+1)) a.succ c =
      cntRel (fun a b : Fin m => a < b) t' a c := by
  simp only [cntRel]
  rw [card_filter_fin_succ]
  simp

lemma cntRel_gt_cons_zero (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) (c : Fin (n+1)) :
    cntRel (fun a b : Fin (m+1) => b < a) (Fin.cons j t' : Fin (m+1) → Fin (n+1)) 0 c = 0 := by
  simp [cntRel]

lemma cntRel_gt_cons_succ (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) (a : Fin m) (c : Fin (n+1)) :
    cntRel (fun a b : Fin (m+1) => b < a) (Fin.cons j t' : Fin (m+1) → Fin (n+1)) a.succ c =
      (if j = c then 1 else 0) + cntRel (fun a b : Fin m => b < a) t' a c := by
  simp only [cntRel]
  rw [card_filter_fin_succ]
  simp [Fin.succ_pos]

lemma sum_posSet_cons {M : Type*} [AddCommMonoid M] (j : Fin (n+1)) (t' : Fin m → Fin (n+1))
    (c : Fin (n+1)) (f : Fin (m+1) → M) :
    ∑ a ∈ posSet (Fin.cons j t' : Fin (m+1) → Fin (n+1)) c, f a =
      (if j = c then f 0 else 0) + ∑ a ∈ posSet t' c, f a.succ := by
  simp only [posSet]
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp

variable {A : Type*} [CommRing A] (v : Aˣ)

/-- Validation of `E_i`: `Δ(E_i) = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem eOp_cons (i : Fin n) (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) :
    eOp v i (u (Fin.cons j t' : Fin (m+1) → Fin (n+1)) : Tensor A n (m+1)) =
      (if j = i.succ then vpow v (content t' i.castSucc - content t' i.succ : ℤ) •
          u (Fin.cons i.castSucc t' : Fin (m+1) → Fin (n+1)) else 0) +
        consMap j (eOp v i (u t')) := by
  rw [eOp, stepOp_u, sum_posSet_cons, eOp, stepOp_u, map_sum]
  congr 1
  · split_ifs
    · simp [dRel, cntRel_lt_cons_zero, Fin.update_cons_zero]
    · rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [dRel, cntRel_lt_cons_succ, ← Fin.cons_update]

/-- Validation of `F_i`: `Δ(F_i) = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem fOp_cons (i : Fin n) (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) :
    fOp v i (u (Fin.cons j t' : Fin (m+1) → Fin (n+1)) : Tensor A n (m+1)) =
      (if j = i.castSucc then u (Fin.cons i.succ t' : Fin (m+1) → Fin (n+1)) else 0) +
        vpow v (-kexp i j) • consMap j (fOp v i (u t')) := by
  rw [fOp, stepOp_u, sum_posSet_cons, fOp, stepOp_u, map_sum, Finset.smul_sum]
  congr 1
  · split_ifs
    · simp [dRel, cntRel_gt_cons_zero, Fin.update_cons_zero]
    · rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_smul, vpow_mul_vpow, consMap_u, Fin.cons_update]
    congr 2
    simp only [dRel, cntRel_gt_cons_succ, kexp]
    push_cast
    ring

/-- Validation of `K_i`: `Δ(K_i) = K_i ⊗ K_i`. -/
theorem kOp_cons (i : Fin n) (j : Fin (n+1)) (t' : Fin m → Fin (n+1)) :
    kOp v i (u (Fin.cons j t' : Fin (m+1) → Fin (n+1)) : Tensor A n (m+1)) =
      vpow v (kexp i j) • consMap j (kOp v i (u t')) := by
  rw [kOp_u, kOp_u, map_smul, smul_smul, vpow_mul_vpow, wexp_cons, consMap_u]

/-- Linear-map form of `eOp_cons`. -/
theorem eOp_comp_consMap (i : Fin n) (j : Fin (n+1)) :
    eOp v i ∘ₗ (consMap j : Tensor A n m →ₗ[A] Tensor A n (m+1)) =
      (if j = i.succ then consMap i.castSucc ∘ₗ kOp v i else 0) + consMap j ∘ₗ eOp v i := by
  apply Tensor.hom_ext; intro t'
  rw [LinearMap.comp_apply, consMap_u, eOp_cons]
  split_ifs <;> simp [kOp_u, wexp]

/-- Linear-map form of `fOp_cons`. -/
theorem fOp_comp_consMap (i : Fin n) (j : Fin (n+1)) :
    fOp v i ∘ₗ (consMap j : Tensor A n m →ₗ[A] Tensor A n (m+1)) =
      (if j = i.castSucc then consMap i.succ else 0) + vpow v (-kexp i j) • (consMap j ∘ₗ fOp v i) := by
  apply Tensor.hom_ext; intro t'
  rw [LinearMap.comp_apply, consMap_u, fOp_cons]
  split_ifs <;> simp

/-- Linear-map form of `kOp_cons`. -/
theorem kOp_comp_consMap (i : Fin n) (j : Fin (n+1)) :
    kOp v i ∘ₗ (consMap j : Tensor A n m →ₗ[A] Tensor A n (m+1)) =
      vpow v (kexp i j) • (consMap j ∘ₗ kOp v i) := by
  apply Tensor.hom_ext; intro t'
  rw [LinearMap.comp_apply, consMap_u, kOp_cons]
  simp

/-! ### `m = 1`: the operators on `V` are the paper's `E_i`, `F_i`, `K_i`. -/

lemma const_eq_cons (j : Fin (n+1)) :
    (fun _ : Fin 1 => j) = (Fin.cons j (Fin.elim0 : Fin 0 → Fin (n+1)) : Fin 1 → Fin (n+1)) := by
  funext a; fin_cases a; rfl

lemma eOp_zero_tensor (i : Fin n) : eOp v i = (0 : Module.End A (Tensor A n 0)) := by
  apply Tensor.hom_ext; intro t; simp [eOp, stepOp_u, posSet]

lemma fOp_zero_tensor (i : Fin n) : fOp v i = (0 : Module.End A (Tensor A n 0)) := by
  apply Tensor.hom_ext; intro t; simp [fOp, stepOp_u, posSet]

/-- On `V`: `E_i u_{i+1} = u_i` and `E_i u_j = 0` otherwise. -/
theorem eOp_V (i : Fin n) (j : Fin (n+1)) :
    eOp v i (u (fun _ : Fin 1 => j) : Tensor A n 1) =
      if j = i.succ then u (fun _ : Fin 1 => i.castSucc) else 0 := by
  rw [const_eq_cons, eOp_cons, eOp_zero_tensor, const_eq_cons]
  simp [content]

/-- On `V`: `F_i u_i = u_{i+1}` and `F_i u_j = 0` otherwise. -/
theorem fOp_V (i : Fin n) (j : Fin (n+1)) :
    fOp v i (u (fun _ : Fin 1 => j) : Tensor A n 1) =
      if j = i.castSucc then u (fun _ : Fin 1 => i.succ) else 0 := by
  rw [const_eq_cons, fOp_cons, fOp_zero_tensor, const_eq_cons]
  simp

/-- On `V`: `K_i u_j = v^{δ_{ij} - δ_{i+1,j}} u_j`. -/
theorem kOp_V (i : Fin n) (j : Fin (n+1)) :
    kOp v i (u (fun _ : Fin 1 => j) : Tensor A n 1) = vpow v (kexp i j) • u (fun _ : Fin 1 => j) := by
  rw [kOp_u, const_eq_cons, wexp_cons]
  simp [wexp, content]

/-! ### Applied forms, for rewriting -/

section Applied

variable {n m : ℕ} {A : Type*} [CommRing A] (v : Aˣ)

lemma eOp_consMap_of_eq (i : Fin n) {j : Fin (n+1)} (h : j = i.succ) (y : Tensor A n m) :
    eOp v i (consMap j y) = consMap i.castSucc (kOp v i y) + consMap j (eOp v i y) := by
  have := LinearMap.congr_fun (eOp_comp_consMap (m := m) v i j) y
  simpa [h] using this

lemma eOp_consMap_of_ne (i : Fin n) {j : Fin (n+1)} (h : j ≠ i.succ) (y : Tensor A n m) :
    eOp v i (consMap j y) = consMap j (eOp v i y) := by
  have := LinearMap.congr_fun (eOp_comp_consMap (m := m) v i j) y
  simpa [h] using this

lemma fOp_consMap_of_eq (i : Fin n) {j : Fin (n+1)} (h : j = i.castSucc) (y : Tensor A n m) :
    fOp v i (consMap j y) = consMap i.succ y + vpow v (-kexp i j) • consMap j (fOp v i y) := by
  have := LinearMap.congr_fun (fOp_comp_consMap (m := m) v i j) y
  simpa [h] using this

lemma fOp_consMap_of_ne (i : Fin n) {j : Fin (n+1)} (h : j ≠ i.castSucc) (y : Tensor A n m) :
    fOp v i (consMap j y) = vpow v (-kexp i j) • consMap j (fOp v i y) := by
  have := LinearMap.congr_fun (fOp_comp_consMap (m := m) v i j) y
  simpa [h] using this

lemma kOp_consMap (i : Fin n) (j : Fin (n+1)) (y : Tensor A n m) :
    kOp v i (consMap j y) = vpow v (kexp i j) • consMap j (kOp v i y) := by
  have := LinearMap.congr_fun (kOp_comp_consMap (m := m) v i j) y
  simpa using this

end Applied

/-- Trichotomy of a colour `a` with respect to the pair `i < i+1`. -/
lemma fin_cases_wrt (a : Fin (n+1)) (i : Fin n) :
    a < i.castSucc ∨ a = i.castSucc ∨ a = i.succ ∨ i.succ < a := by
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega

lemma ite_pos' {p : Prop} [Decidable p] {α : Sort*} {x y : α} (h : p) :
    (if p then x else y) = x := by simp [h]

lemma ite_neg' {p : Prop} [Decidable p] {α : Sort*} {x y : α} (h : ¬p) :
    (if p then x else y) = y := by simp [h]

/-- `omega` after translating comparisons of `Fin` values (including `castSucc`, `succ`) to `ℕ`. -/
syntax "fomega" : tactic

macro_rules
  | `(tactic| fomega) => `(tactic| first
      | omega
      | (simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, ne_eq,
          not_lt, not_le] at *; omega))

end Cons

/-! ## Weight projections and weights of the divided powers -/

section Weights

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

/-- The weight projection `1_μ`: projection onto the span of the `u_t` with `content t = μ`
(weights of tensor space are identified with weak compositions `μ` of `m` into `n+1` parts). -/
def proj (μ : Fin (n+1) → ℕ) : Tensor A n m →ₗ[A] Tensor A n m :=
  basisOp fun t => if content t = μ then u t else 0

lemma proj_u (μ : Fin (n+1) → ℕ) (t : Fin m → Fin (n+1)) :
    proj μ (u t : Tensor A n m) = if content t = μ then u t else 0 :=
  basisOp_u _ _

lemma proj_comp_proj (μ ν : Fin (n+1) → ℕ) :
    proj μ ∘ₗ proj ν = if μ = ν then (proj μ : Tensor A n m →ₗ[A] Tensor A n m) else 0 := by
  apply Tensor.hom_ext; intro t
  by_cases h : μ = ν
  · subst h; by_cases ht : content t = μ <;> simp [proj_u, ht]
  · simp only [h, ↓reduceIte]
    by_cases ht : content t = ν
    · simp [proj_u, ht, Ne.symm h]
    · simp [proj_u, ht]

/-- The weight `μ + r(ε_tgt - ε_src)` (with truncated subtraction, irrelevant when `r ≤ μ src`). -/
def shiftW (src tgt : Fin (n+1)) (r : ℕ) (μ : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
  update (update μ tgt (μ tgt + r)) src (μ src - r)

/-- The weight `μ + r α_i` (the weight of `E_i^{(r)} u_t` for `u_t` of weight `μ`). -/
abbrev shiftE (i : Fin n) (r : ℕ) (μ : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
  shiftW i.succ i.castSucc r μ

/-- The weight `μ - r α_i` (the weight of `F_i^{(r)} u_t` for `u_t` of weight `μ`). -/
abbrev shiftF (i : Fin n) (r : ℕ) (μ : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
  shiftW i.castSucc i.succ r μ

lemma content_setTo {t : Fin m → Fin (n+1)} {P : Finset (Fin m)} {src tgt : Fin (n+1)}
    (hne : src ≠ tgt) (hP : P ⊆ posSet t src) :
    content (setTo t P tgt) = shiftW src tgt P.card (content t) := by
  funext c
  have hP' : ∀ a ∈ P, t a = src := fun a ha => mem_posSet.1 (hP ha)
  simp only [shiftW, content]
  by_cases hcs : c = src
  · subst hcs
    rw [update_self]
    have : (univ.filter fun a => setTo t P tgt a = c) = posSet t c \ P := by
      ext a; rw [Finset.mem_filter]
      by_cases ha : a ∈ P <;> simp [setTo, ha, Ne.symm hne]
    rw [this, Finset.card_sdiff_of_subset hP]; rfl
  · rw [update_of_ne hcs]
    by_cases hct : c = tgt
    · subst hct
      rw [update_self]
      have : (univ.filter fun a => setTo t P c a = c) = posSet t c ∪ P := by
        ext a; rw [Finset.mem_filter]
        by_cases ha : a ∈ P <;> simp [setTo, ha]
      rw [this, Finset.card_union_of_disjoint]
      · rfl
      · rw [Finset.disjoint_left]
        intro a ha haP
        exact hne ((hP' a haP).symm.trans (mem_posSet.1 ha))
    · rw [update_of_ne hct]
      congr 1; ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      by_cases ha : a ∈ P
      · simp [setTo, ha, hP' a ha, Ne.symm hcs, Ne.symm hct]
      · simp [setTo, ha]

lemma proj_divOp_u (rel : Fin m → Fin m → Prop) [DecidableRel rel] {src tgt : Fin (n+1)}
    (hne : src ≠ tgt) (r : ℕ) (ν : Fin (n+1) → ℕ) (t : Fin m → Fin (n+1)) :
    proj ν (divOp v rel src tgt r (u t)) =
      if ν = shiftW src tgt r (content t) then divOp v rel src tgt r (u t) else 0 := by
  rw [divOp_u, map_sum]
  split_ifs with h
  · refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.mem_powersetCard] at hP
    rw [map_smul, proj_u, content_setTo hne hP.1, hP.2]; simp [h]
  · refine Finset.sum_eq_zero fun P hP => ?_
    rw [Finset.mem_powersetCard] at hP
    rw [map_smul, proj_u, content_setTo hne hP.1, hP.2]; simp [Ne.symm h]

/-- `E_i^{(r)}` maps the weight space `μ` to the weight space `μ + r α_i`. -/
theorem proj_eDiv_u (i : Fin n) (r : ℕ) (ν : Fin (n+1) → ℕ) (t : Fin m → Fin (n+1)) :
    proj ν (eDiv v i r (u t) : Tensor A n m) =
      if ν = shiftE i r (content t) then eDiv v i r (u t) else 0 :=
  proj_divOp_u v _ (castSucc_ne_succ i).symm r ν t

/-- `F_i^{(r)}` maps the weight space `μ` to the weight space `μ - r α_i`. -/
theorem proj_fDiv_u (i : Fin n) (r : ℕ) (ν : Fin (n+1) → ℕ) (t : Fin m → Fin (n+1)) :
    proj ν (fDiv v i r (u t) : Tensor A n m) =
      if ν = shiftF i r (content t) then fDiv v i r (u t) else 0 :=
  proj_divOp_u v _ (castSucc_ne_succ i) r ν t

/-- Operator form: `1_ν E_i^{(r)} 1_μ = δ_{ν, μ + r α_i} E_i^{(r)} 1_μ`. -/
theorem proj_comp_eDiv_comp_proj (i : Fin n) (r : ℕ) (μ ν : Fin (n+1) → ℕ) :
    proj ν ∘ₗ eDiv v i r ∘ₗ proj μ =
      if ν = shiftE i r μ then eDiv v i r ∘ₗ proj μ else (0 : Module.End A (Tensor A n m)) := by
  apply Tensor.hom_ext; intro t
  by_cases ht : content t = μ
  · subst ht
    split_ifs <;> simp [proj_u, proj_eDiv_u, *]
  · split_ifs <;> simp [proj_u, ht]

/-- Operator form: `1_ν F_i^{(r)} 1_μ = δ_{ν, μ - r α_i} F_i^{(r)} 1_μ`. -/
theorem proj_comp_fDiv_comp_proj (i : Fin n) (r : ℕ) (μ ν : Fin (n+1) → ℕ) :
    proj ν ∘ₗ fDiv v i r ∘ₗ proj μ =
      if ν = shiftF i r μ then fDiv v i r ∘ₗ proj μ else (0 : Module.End A (Tensor A n m)) := by
  apply Tensor.hom_ext; intro t
  by_cases ht : content t = μ
  · subst ht
    split_ifs <;> simp [proj_u, proj_fDiv_u, *]
  · split_ifs <;> simp [proj_u, ht]

/-- `K_i` commutes with the weight projections. -/
theorem kOp_comp_proj (i : Fin n) (μ : Fin (n+1) → ℕ) :
    kOp v i ∘ₗ proj μ = proj μ ∘ₗ (kOp v i : Module.End A (Tensor A n m)) := by
  apply Tensor.hom_ext; intro t
  by_cases ht : content t = μ <;> simp [proj_u, kOp_u, ht]

end Weights

/-! ## Base change -/

section BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {n m : ℕ}

/-- The base change map `V_A^{⊗ m} → V_B^{⊗ m}` induced by `φ : A → B` (coefficientwise). -/
def bc : Tensor A n m →+ Tensor B n m := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

@[simp] lemma bc_u (t : Fin m → Fin (n+1)) : bc φ (u t : Tensor A n m) = u t := by
  simp [bc, u]

lemma bc_smul (c : A) (x : Tensor A n m) : bc φ (c • x) = φ c • bc φ x := by
  ext t; simp [bc]

/-- If a linear map over `B` agrees with the base change of one over `A` on basis vectors,
they are intertwined by `bc φ`. -/
lemma bc_intertwine {f : Tensor A n m →ₗ[A] Tensor A n m} {g : Tensor B n m →ₗ[B] Tensor B n m}
    (h : ∀ t, bc φ (f (u t)) = g (u t)) (x : Tensor A n m) : bc φ (f x) = g (bc φ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single t c =>
    have : (Finsupp.single t c : Tensor A n m) = c • u t := by simp [u]
    rw [this, map_smul, bc_smul, h, bc_smul, map_smul, bc_u]

/-- Transfer of commutation relations along a base change. -/
lemma commute_of_bc {fA gA : Module.End A (Tensor A n m)} {fB gB : Module.End B (Tensor B n m)}
    (hf : ∀ x, bc φ (fA x) = fB (bc φ x)) (hg : ∀ x, bc φ (gA x) = gB (bc φ x))
    (h : Commute fA gA) : Commute fB gB := by
  show fB * gB = gB * fB
  apply Tensor.hom_ext; intro t
  have := congrArg (bc φ) (LinearMap.congr_fun h.eq (u t))
  simp only [mul_apply_eq_comp] at this ⊢
  rw [← bc_u φ t, ← hg, ← hf, ← hf, ← hg, this]

variable (v : Aˣ) (w : Bˣ) (hw : φ v = w)
include hw

lemma bc_stepOp (rel : Fin m → Fin m → Prop) [DecidableRel rel] (src tgt : Fin (n+1))
    (x : Tensor A n m) :
    bc φ (stepOp v rel src tgt x) = stepOp w rel src tgt (bc φ x) := by
  refine bc_intertwine φ (fun t => ?_) x
  simp [stepOp_u, map_sum, bc_smul, map_vpow v φ w hw]

lemma bc_divOp (rel : Fin m → Fin m → Prop) [DecidableRel rel] (src tgt : Fin (n+1)) (r : ℕ)
    (x : Tensor A n m) :
    bc φ (divOp v rel src tgt r x) = divOp w rel src tgt r (bc φ x) := by
  refine bc_intertwine φ (fun t => ?_) x
  simp [divOp_u, map_sum, bc_smul, map_vpow v φ w hw]

lemma bc_kOp (i : Fin n) (x : Tensor A n m) : bc φ (kOp v i x) = kOp w i (bc φ x) := by
  refine bc_intertwine φ (fun t => ?_) x
  simp [kOp_u, bc_smul, map_vpow v φ w hw]

lemma bc_eOp (i : Fin n) (x : Tensor A n m) : bc φ (eOp v i x) = eOp w i (bc φ x) :=
  bc_stepOp φ v w hw _ _ _ x

lemma bc_fOp (i : Fin n) (x : Tensor A n m) : bc φ (fOp v i x) = fOp w i (bc φ x) :=
  bc_stepOp φ v w hw _ _ _ x

lemma bc_eDiv (i : Fin n) (r : ℕ) (x : Tensor A n m) :
    bc φ (eDiv v i r x) = eDiv w i r (bc φ x) :=
  bc_divOp φ v w hw _ _ _ r x

lemma bc_fDiv (i : Fin n) (r : ℕ) (x : Tensor A n m) :
    bc φ (fDiv v i r x) = fDiv w i r (bc φ x) :=
  bc_divOp φ v w hw _ _ _ r x

omit hw in
lemma bc_proj (μ : Fin (n+1) → ℕ) (x : Tensor A n m) : bc φ (proj μ x) = proj μ (bc φ x) := by
  refine bc_intertwine φ (fun t => ?_) x
  by_cases h : content t = μ <;> simp [proj_u, h]

lemma map_qInt (s : ℕ) : φ (qInt v s) = qInt w s := by
  simp [qInt, map_sum, map_vpow v φ w hw]

lemma map_qFact (r : ℕ) : φ (qFact v r) = qFact w r := by
  simp [qFact, map_prod, map_qInt φ v w hw]

end BaseChange

/-! ## The universal case `A = ℤ[v, v⁻¹]` -/

section Universal

open LaurentPolynomial

/-- The unit `v = T 1` of `ℤ[T, T⁻¹]`. -/
def vT : (LaurentPolynomial ℤ)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

/-- The specialization `ℤ[T, T⁻¹] → A`, `T ↦ v`. -/
def laurentEval {A : Type*} [CommRing A] (v : Aˣ) : LaurentPolynomial ℤ →+* A :=
  LaurentPolynomial.eval₂ (Int.castRingHom A) v

lemma laurentEval_vT {A : Type*} [CommRing A] (v : Aˣ) : laurentEval v (vT : LaurentPolynomial ℤ) = v := by
  simp [laurentEval, vT, eval₂_T]

lemma qFact_vT_ne_zero (r : ℕ) : qFact vT r ≠ 0 := by
  intro h
  have h1 := congrArg (laurentEval (1 : ℤˣ)) h
  rw [map_qFact _ vT 1 (laurentEval_vT 1), map_zero] at h1
  have hv : ∀ k, vpow (1 : ℤˣ) k = 1 := fun k => by simp [vpow]
  have hq : ∀ s, qInt (1 : ℤˣ) s = s := fun s => by simp [qInt, hv]
  simp only [qFact, hq, Finset.prod_eq_zero_iff, Finset.mem_range] at h1
  obtain ⟨s, _, hs⟩ := h1
  push_cast at hs; omega

variable {n m : ℕ}

/-- Tensor space over `ℤ[v, v⁻¹]` is torsion-free. -/
lemma smul_cancel_laurent {c : LaurentPolynomial ℤ} (hc : c ≠ 0) {x y : Tensor (LaurentPolynomial ℤ) n m}
    (h : c • x = c • y) : x = y := by
  refine Finsupp.ext fun t => ?_
  have := congrArg (fun z => z t) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc this

lemma End_smul_cancel_laurent {c : LaurentPolynomial ℤ} (hc : c ≠ 0)
    {X Y : Module.End (LaurentPolynomial ℤ) (Tensor (LaurentPolynomial ℤ) n m)}
    (h : c • X = c • Y) : X = Y := by
  refine LinearMap.ext fun x => ?_
  exact smul_cancel_laurent hc (by simpa using LinearMap.congr_fun h x)

/-- Over `ℤ[v, v⁻¹]`, `E_i^{(r)}` is the unique operator `X` with `[r]! X = E_i^r`. -/
theorem eDiv_unique (i : Fin n) (r : ℕ)
    (X : Module.End (LaurentPolynomial ℤ) (Tensor (LaurentPolynomial ℤ) n m))
    (h : qFact vT r • X = eOp vT i ^ r) : X = eDiv vT i r :=
  End_smul_cancel_laurent (qFact_vT_ne_zero r) (h.trans (qFact_smul_eDiv vT i r).symm)

/-- Over `ℤ[v, v⁻¹]`, `F_i^{(r)}` is the unique operator `X` with `[r]! X = F_i^r`. -/
theorem fDiv_unique (i : Fin n) (r : ℕ)
    (X : Module.End (LaurentPolynomial ℤ) (Tensor (LaurentPolynomial ℤ) n m))
    (h : qFact vT r • X = fOp vT i ^ r) : X = fDiv vT i r :=
  End_smul_cancel_laurent (qFact_vT_ne_zero r) (h.trans (qFact_smul_fDiv vT i r).symm)

end Universal

/-! ## The centralizer of `U̇` -/

section Centralizer

variable (A : Type*) [CommRing A] (v : Aˣ) (n m : ℕ)

/-- The generators of the action of `U̇_A` on tensor space: weight projections and divided
powers. -/
def udotGens : Set (Module.End A (Tensor A n m)) :=
  Set.range (fun μ : Fin (n+1) → ℕ => proj μ) ∪
    Set.range (fun p : Fin n × ℕ => eDiv v p.1 p.2) ∪ Set.range (fun p : Fin n × ℕ => fDiv v p.1 p.2)

variable {A n m} in
/-- `φ` commutes with `U̇_A`: with all weight projections and all divided powers. -/
def IsUdotEquivariant (φ : Module.End A (Tensor A n m)) : Prop :=
  (∀ μ, Commute φ (proj μ)) ∧ (∀ i r, Commute φ (eDiv v i r)) ∧ (∀ i r, Commute φ (fDiv v i r))

/-- `End_{U̇_A}(V_A^{⊗ m})`, as a subalgebra of `End_A(V_A^{⊗ m})`. -/
def udotCentralizer : Subalgebra A (Module.End A (Tensor A n m)) :=
  Subalgebra.centralizer A (udotGens A v n m)

variable {A v n m} in
theorem mem_udotCentralizer_iff (φ : Module.End A (Tensor A n m)) :
    φ ∈ udotCentralizer A v n m ↔ IsUdotEquivariant v φ := by
  rw [udotCentralizer, Subalgebra.mem_centralizer_iff, IsUdotEquivariant]
  constructor
  · intro h
    refine ⟨fun μ => (h _ ?_).symm, fun i r => (h _ ?_).symm, fun i r => (h _ ?_).symm⟩
    · exact Or.inl (Or.inl ⟨μ, rfl⟩)
    · exact Or.inl (Or.inr ⟨(i, r), rfl⟩)
    · exact Or.inr ⟨(i, r), rfl⟩
  · rintro ⟨h1, h2, h3⟩ g hg
    rcases hg with (⟨μ, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨⟨i, r⟩, rfl⟩
    · exact (h1 μ).symm.eq
    · exact (h2 i r).symm.eq
    · exact (h3 i r).symm.eq

end Centralizer

/-! ## Ordered multi-indices `t_μ` and the divided powers on them

For a weak composition `μ` of `m` into `n+1` parts, `tOf μ = (1^{μ_1}, 2^{μ_2}, …)` is the weakly
increasing multi-index of content `μ`. -/

section Ordered

variable {n m : ℕ}

/-- The partial sums `psum μ j = ∑_{k < j} μ k`. -/
def psum (μ : Fin (n+1) → ℕ) (j : Fin (n+1)) : ℕ := ∑ k ∈ univ.filter (· < j), μ k

/-- The weakly increasing multi-index `t_μ = (1^{μ_1}, 2^{μ_2}, …)`: `tOf μ a` is the largest `j`
with `psum μ j ≤ a`. -/
def tOf (μ : Fin (n+1) → ℕ) (a : Fin m) : Fin (n+1) :=
  (univ.filter fun j => psum μ j ≤ a).max' ⟨0, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp [psum]⟩

lemma psum_add_le {μ : Fin (n+1) → ℕ} {j j' : Fin (n+1)} (h : j < j') :
    psum μ j + μ j ≤ psum μ j' := by
  simp only [psum]
  rw [add_comm, ← Finset.sum_insert (s := univ.filter (· < j)) (by simp)]
  apply Finset.sum_le_sum_of_subset
  intro k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro (rfl | hk)
  · exact h
  · exact hk.trans h

lemma psum_add_le_sum (μ : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    psum μ j + μ j ≤ ∑ k, μ k := by
  simp only [psum]
  rw [add_comm, ← Finset.sum_insert (s := univ.filter (· < j)) (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma psum_last_add (μ : Fin (n+1) → ℕ) : psum μ (Fin.last n) + μ (Fin.last n) = ∑ k, μ k := by
  have : univ.filter (· < Fin.last n) = univ.erase (Fin.last n) := by
    ext k; simp [Fin.lt_last_iff_ne_last]
  simp only [psum, this]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

lemma psum_of_succ (μ : Fin (n+1) → ℕ) {j j' : Fin (n+1)} (h : (j' : ℕ) = j + 1) :
    psum μ j' = psum μ j + μ j := by
  have : univ.filter (· < j') = insert j (univ.filter (· < j)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; fomega
  simp only [psum, this]
  rw [Finset.sum_insert (by simp), add_comm]

lemma psum_succ (μ : Fin (n+1) → ℕ) (j : Fin n) :
    psum μ j.succ = psum μ j.castSucc + μ j.castSucc := by
  have : univ.filter (· < j.succ) = insert j.castSucc (univ.filter (· < j.castSucc)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; fomega
  simp only [psum, this]
  rw [Finset.sum_insert (by simp), add_comm]

lemma tOf_mono (μ : Fin (n+1) → ℕ) : Monotone (tOf (m := m) μ) := by
  intro a a' h
  apply Finset.max'_subset
  intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hj; exact hj.trans (by simpa using h)

/-- Characterization of `tOf`: `tOf μ a = j` iff `∑_{k<j} μ_k ≤ a < ∑_{k ≤ j} μ_k`. -/
theorem tOf_eq_iff {μ : Fin (n+1) → ℕ} (hμ : ∑ k, μ k = m) (a : Fin m) (j : Fin (n+1)) :
    tOf μ a = j ↔ psum μ j ≤ a ∧ (a : ℕ) < psum μ j + μ j := by
  set s := univ.filter fun j => psum μ j ≤ (a : ℕ)
  have hmem : ∀ j, j ∈ s ↔ psum μ j ≤ a := fun j => by simp [s]
  have key : psum μ (tOf μ a) ≤ a ∧ (a : ℕ) < psum μ (tOf μ a) + μ (tOf μ a) := by
    refine ⟨(hmem _).1 (Finset.max'_mem _ _), ?_⟩
    by_contra hcon
    push Not at hcon
    by_cases hl : tOf μ a = Fin.last n
    · have := psum_last_add μ
      rw [← hl] at this; omega
    · have hlt : ((tOf μ a : Fin (n+1)) : ℕ) < n := by
        have := Fin.lt_last_iff_ne_last.2 hl
        simpa [Fin.lt_def] using this
      set t := tOf μ a
      let t' : Fin (n+1) := ⟨t + 1, by omega⟩
      have hp : psum μ t' = psum μ t + μ t := psum_of_succ μ rfl
      have hmem' : t' ∈ s := (hmem t').2 (by omega)
      have := Finset.le_max' s _ hmem'
      have h2 : t < t' := by rw [Fin.lt_def]; simp [t']
      exact absurd (lt_of_lt_of_le h2 this) (lt_irrefl _)
  constructor
  · rintro rfl; exact key
  · rintro ⟨h1, h2⟩
    have hle : j ≤ tOf μ a := Finset.le_max' s j ((hmem j).2 h1)
    rcases hle.lt_or_eq with hlt | heq
    · have := psum_add_le (μ := μ) hlt
      omega
    · exact heq.symm

lemma card_fin_interval (lo len : ℕ) (h : lo + len ≤ m) :
    #{a : Fin m | lo ≤ (a : ℕ) ∧ (a : ℕ) < lo + len} = len := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun x => if lo ≤ x ∧ x < lo + len then 1 else 0),
    ← Finset.card_filter]
  have : (range m).filter (fun x => lo ≤ x ∧ x < lo + len) = Finset.Ico lo (lo + len) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

/-- `t_μ` has content `μ`. -/
theorem content_tOf {μ : Fin (n+1) → ℕ} (hμ : ∑ k, μ k = m) :
    content (tOf (m := m) μ) = μ := by
  funext j
  simp only [content]
  rw [Finset.filter_congr (fun a _ => tOf_eq_iff hμ a j)]
  exact card_fin_interval _ _ (hμ ▸ psum_add_le_sum μ j)

lemma shiftW_cast {src tgt : Fin (n+1)} (hne : src ≠ tgt) {r : ℕ} {μ : Fin (n+1) → ℕ}
    (hr : r ≤ μ src) (k : Fin (n+1)) :
    ((shiftW src tgt r μ k : ℕ) : ℤ) =
      μ k + r * ((if k = tgt then 1 else 0) - (if k = src then 1 else 0)) := by
  simp only [shiftW, update_apply]
  by_cases h1 : k = src
  · subst h1; simp [hne]; omega
  · by_cases h2 : k = tgt <;> simp [h1, h2, Ne.symm hne]

lemma psum_shiftW_cast {src tgt : Fin (n+1)} (hne : src ≠ tgt) {r : ℕ} {μ : Fin (n+1) → ℕ}
    (hr : r ≤ μ src) (j : Fin (n+1)) :
    ((psum (shiftW src tgt r μ) j : ℕ) : ℤ) =
      psum μ j + r * ((if tgt < j then 1 else 0) - (if src < j then 1 else 0)) := by
  simp only [psum, Nat.cast_sum, shiftW_cast hne hr]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

lemma sum_shiftW {src tgt : Fin (n+1)} (hne : src ≠ tgt) {r : ℕ} {μ : Fin (n+1) → ℕ}
    (hr : r ≤ μ src) : ∑ k, shiftW src tgt r μ k = ∑ k, μ k := by
  have : ((∑ k, shiftW src tgt r μ k : ℕ) : ℤ) = ((∑ k, μ k : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, shiftW_cast hne hr, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, mul_zero,
      add_zero]
  exact_mod_cast this

/-- Changing all the entries `src` of `t_μ` into an adjacent value `tgt` gives `t_{μ'}`. -/
lemma setTo_tOf {src tgt : Fin (n+1)} (hadj : (tgt : ℕ) + 1 = src ∨ (src : ℕ) + 1 = tgt)
    {μ : Fin (n+1) → ℕ} (hμ : ∑ k, μ k = m) :
    setTo (tOf (m := m) μ) (posSet (tOf μ) src) tgt = tOf (shiftW src tgt (μ src) μ) := by
  have hne : src ≠ tgt := by intro h; subst h; omega
  have hμ' : ∑ k, shiftW src tgt (μ src) μ k = m := (sum_shiftW hne le_rfl).trans hμ
  funext a
  have hj := (tOf_eq_iff hμ a (tOf μ a)).1 rfl
  symm
  rw [tOf_eq_iff hμ']
  have hp := psum_shiftW_cast hne (le_refl (μ src)) (μ := μ)
  have hs := shiftW_cast hne (le_refl (μ src)) (μ := μ)
  have hsucc : psum μ (max src tgt) = psum μ (min src tgt) + μ (min src tgt) := by
    rcases hadj with hadj | hadj
    · rw [max_eq_left (by fomega), min_eq_right (by fomega)]; exact psum_of_succ μ hadj.symm
    · rw [max_eq_right (by fomega), min_eq_left (by fomega)]; exact psum_of_succ μ hadj.symm
  by_cases ha : tOf μ a = src
  · have e : setTo (tOf μ) (posSet (tOf μ) src) tgt a = tgt := by simp [setTo, ha]
    rw [e]
    rw [ha] at hj
    have hp1 := hp tgt
    have hs1 := hs tgt
    rcases hadj with hadj | hadj
    · rw [max_eq_left (by fomega), min_eq_right (by fomega)] at hsucc
      split_ifs at hp1 hs1 <;> constructor <;> fomega
    · rw [max_eq_right (by fomega), min_eq_left (by fomega)] at hsucc
      split_ifs at hp1 hs1 <;> constructor <;> fomega
  · have e : setTo (tOf μ) (posSet (tOf μ) src) tgt a = tOf μ a := by simp [setTo, ha]
    rw [e]
    generalize tOf μ a = j at *
    have hp1 := hp j
    have hs1 := hs j
    rcases hadj with hadj | hadj
    · rw [max_eq_left (by fomega), min_eq_right (by fomega)] at hsucc
      split_ifs at hp1 hs1 <;> constructor <;> fomega
    · rw [max_eq_right (by fomega), min_eq_left (by fomega)] at hsucc
      split_ifs at hp1 hs1 <;> constructor <;> fomega

end Ordered

/-! ### The two formulas of the proof of Proposition `prop:SW` -/

section OrderedDiv

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

lemma sum_range_cast_eq_choose (k : ℕ) : (∑ j ∈ range k, (j : ℤ)) = (k.choose 2 : ℕ) := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]; push_cast; rfl

lemma card_posSet_tOf {μ : Fin (n+1) → ℕ} (hμ : ∑ k, μ k = m) (c : Fin (n+1)) :
    (posSet (tOf (m := m) μ) c).card = μ c := by
  have := congrFun (content_tOf hμ) c
  rw [content] at this
  exact this

/-- `E_i^{(b)} u_{t_μ} = u_{t_{μ + b α_i}}` if `μ_{i+1} = b` (all the entries `i+1` become `i`). -/
theorem eDiv_tOf {μ : Fin (n+1) → ℕ} (hμ : ∑ k, μ k = m) (i : Fin n) {b : ℕ}
    (hb : μ i.succ = b) :
    eDiv v i b (u (tOf (m := m) μ) : Tensor A n m) = u (tOf (shiftE i b μ)) := by
  rw [eDiv, divOp_u]
  set t := tOf (m := m) μ
  have hcard : (posSet t i.succ).card = b := (card_posSet_tOf hμ i.succ).trans hb
  rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
  have hexp : ∑ a ∈ posSet t i.succ, dRel (fun a b : Fin m => a < b) i.succ i.castSucc t a +
      ((posSet t i.succ).card.choose 2 : ℕ) = 0 := by
    have h1 : ∀ a ∈ posSet t i.succ, dRel (fun a b : Fin m => a < b) i.succ i.castSucc t a =
        -(((posSet t i.succ).filter (fun b => a < b)).card : ℤ) := by
      intro a ha
      rw [mem_posSet] at ha
      have z : cntRel (fun a b : Fin m => a < b) t a i.castSucc = 0 := by
        rw [cntRel, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro x - ⟨hax, hx⟩
        have := tOf_mono μ hax.le
        change t a ≤ t x at this
        rw [ha, hx] at this
        exact absurd this (not_le.2 Fin.castSucc_lt_succ)
      have w : cntRel (fun a b : Fin m => a < b) t a i.succ =
          ((posSet t i.succ).filter (fun b => a < b)).card := by
        rw [cntRel]; congr 1; ext x
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      simp [dRel, z, w]
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
      sum_card_filter_lt (posSet t i.succ) (fun j => (j : ℤ)), sum_range_cast_eq_choose]
    ring
  rw [hexp, vpow_zero, one_smul, setTo_tOf (Or.inl (by simp)) hμ, hb, hcard]

/-- `F_i^{(a)} u_{t_μ} = u_{t_{μ - a α_i}}` if `μ_i = a` (all the entries `i` become `i+1`). -/
theorem fDiv_tOf {μ : Fin (n+1) → ℕ} (hμ : ∑ k, μ k = m) (i : Fin n) {a : ℕ}
    (ha : μ i.castSucc = a) :
    fDiv v i a (u (tOf (m := m) μ) : Tensor A n m) = u (tOf (shiftF i a μ)) := by
  rw [fDiv, divOp_u]
  set t := tOf (m := m) μ
  have hcard : (posSet t i.castSucc).card = a := (card_posSet_tOf hμ i.castSucc).trans ha
  rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
  have hexp : ∑ x ∈ posSet t i.castSucc, dRel (fun a b : Fin m => b < a) i.castSucc i.succ t x +
      ((posSet t i.castSucc).card.choose 2 : ℕ) = 0 := by
    have h1 : ∀ x ∈ posSet t i.castSucc, dRel (fun a b : Fin m => b < a) i.castSucc i.succ t x =
        -(((posSet t i.castSucc).filter (fun b => b < x)).card : ℤ) := by
      intro x hx
      rw [mem_posSet] at hx
      have z : cntRel (fun a b : Fin m => b < a) t x i.succ = 0 := by
        rw [cntRel, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro y - ⟨hyx, hy⟩
        have := tOf_mono μ hyx.le
        change t y ≤ t x at this
        rw [hx, hy] at this
        exact absurd this (not_le.2 Fin.castSucc_lt_succ)
      have w : cntRel (fun a b : Fin m => b < a) t x i.castSucc =
          ((posSet t i.castSucc).filter (fun b => b < x)).card := by
        rw [cntRel]; congr 1; ext y
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      simp [dRel, z, w]
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
      sum_card_filter_gt (posSet t i.castSucc) (fun j => (j : ℤ)), sum_range_cast_eq_choose]
    ring
  rw [hexp, vpow_zero, one_smul, setTo_tOf (Or.inr (by simp)) hμ, ha, hcard]

end OrderedDiv


end CatSW.SW

end
