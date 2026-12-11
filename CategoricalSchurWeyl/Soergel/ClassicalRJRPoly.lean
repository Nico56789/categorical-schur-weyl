/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLCrossingDiag
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Demazure operators and Frobenius traces `R → R^J` (ring part of `R ⊗_{R^J} R ∈ 𝓑`)

This file contains the polynomial part of the proof that `R ⊗_{R^J} R` is a graded direct summand
of a classical Bott–Samelson bimodule (paper, §3.2, l. 749: "`^∅𝓑^∅` is the usual category of
Soergel bimodules", and the proof of Lemma 7.4 `thm:Abe`).  Here `R = k[x_1, …, x_m]`
(`MvPolynomial (Fin m) k`), `k` a commutative domain.

* `CatSW.dem l` : the Demazure operator `∂_l f = (f - s_l f) / (x_l - x_{l+1})` of the simple
  reflection `s_l = simpleSwap m l` (a `k`-linear map; `R^{s_l}`-linear, of degree `-2`);
* `CatSW.demWord w = ∂_{w_1} ∘ ⋯ ∘ ∂_{w_r}` for a word `w = [w_1, …, w_r]`;
* `CatSW.IsFrobTrace S U T τ` : `T` is a Frobenius trace for the extension `S ⊆ U` of subalgebras
  of `R`: it maps `U` to `S`, is `S`-linear, homogeneous of degree `τ`, and there are dual bases
  `(b_j)`, `(b'_j)` of `U` over `S` (homogeneous, of complementary degrees) with
  `g = ∑_j T(g b'_j) b_j = ∑_j T(g b_j) b'_j` for `g ∈ U`;
* `CatSW.IsFrobTrace.comp` : Frobenius traces compose;
* `CatSW.isFrobTrace_block` : for a `J`-block `[p, q]`, `∂_p ∘ ∂_{p+1} ∘ ⋯ ∘ ∂_{q-1}` is a
  Frobenius trace for `R^J ⊆ R^{J \ {s_{q-1}}}` (dual bases `x_q^r` and explicit `b'_r`);
* **`CatSW.exists_demWord_isFrobTrace`** : for every `J` there is a word `w` in the letters of `J`
  such that `∂_w : R → R^J` is a Frobenius trace for `R^J ⊆ R`.
-/

@[expose] public section

namespace CatSW

open MvPolynomial Finset

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Demazure operators -/

section Demazure

lemma swapHi_ne_swapLo (l : Fin (m - 1)) : swapHi m l ≠ swapLo m l := by
  intro h; have := congrArg Fin.val h; simp at this

variable [IsDomain k]

/-- The Demazure operator `∂_l f = (f - s_l f) / (x_l - x_{l+1})` of the simple reflection
`s_l = simpleSwap m l` (which swaps the positions `l` and `l + 1`). -/
noncomputable def dem (l : Fin (m - 1)) :
    MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k where
  toFun := divDiff (swapHi m l) (swapLo m l)
  map_add' := divDiff_add (swapHi_ne_swapLo l)
  map_smul' := divDiff_smul (swapHi_ne_swapLo l)

lemma dem_apply (l : Fin (m - 1)) (f : MvPolynomial (Fin m) k) :
    dem l f = divDiff (swapHi m l) (swapLo m l) f := rfl

/-- `∂_l` is linear over `s_l`-invariant polynomials. -/
lemma dem_mul_left (l : Fin (m - 1)) {p : MvPolynomial (Fin m) k}
    (hp : rename (simpleSwap m l) p = p) (f : MvPolynomial (Fin m) k) :
    dem l (p * f) = p * dem l f :=
  divDiff_mul_left (swapHi_ne_swapLo l) (by rw [Equiv.swap_comm]; exact hp) f

/-- `∂_l` has degree `-2` (doubled grading). -/
lemma dem_mem_polyDeg (l : Fin (m - 1)) {d : ℤ} {f : MvPolynomial (Fin m) k}
    (hf : f ∈ polyDeg k m d) : dem l f ∈ polyDeg k m (d - 2) :=
  divDiff_mem_polyDeg (swapHi_ne_swapLo l) hf

/-- `∂_l (x_{l+1}^n) = - ∑_{t < n} x_l^t x_{l+1}^{n-1-t}`. -/
lemma dem_X_pow (l : Fin (m - 1)) (n : ℕ) :
    dem l (X (swapHi m l) ^ n : MvPolynomial (Fin m) k) =
      -∑ t ∈ range n, X (swapLo m l) ^ t * X (swapHi m l) ^ (n - 1 - t) := by
  rw [dem_apply]
  apply divDiff_eq (swapHi_ne_swapLo l)
  rw [map_pow, rename_X, Equiv.swap_apply_left]
  linear_combination (-1 : MvPolynomial (Fin m) k) *
    geom_sum₂_mul (X (swapLo m l) : MvPolynomial (Fin m) k) (X (swapHi m l)) n

/-- The composite Demazure operator `∂_w = ∂_{w_1} ∘ ⋯ ∘ ∂_{w_r}` of a word `w`. -/
noncomputable def demWord :
    List (Fin (m - 1)) → (MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k)
  | [] => LinearMap.id
  | l :: w => dem l ∘ₗ demWord w

@[simp] lemma demWord_nil : demWord (k := k) (m := m) [] = LinearMap.id := rfl

@[simp] lemma demWord_cons (l : Fin (m - 1)) (w : List (Fin (m - 1))) :
    demWord (k := k) (l :: w) = dem l ∘ₗ demWord w := rfl

lemma demWord_append (w w' : List (Fin (m - 1))) :
    demWord (k := k) (w ++ w') = demWord w ∘ₗ demWord w' := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ih, LinearMap.comp_assoc]

/-- `∂_w` is linear over polynomials fixed by all the letters of `w`. -/
lemma demWord_mul_left (w : List (Fin (m - 1))) {p : MvPolynomial (Fin m) k}
    (hp : ∀ l ∈ w, rename (simpleSwap m l) p = p) (f : MvPolynomial (Fin m) k) :
    demWord w (p * f) = p * demWord w f := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [demWord_cons, LinearMap.coe_comp, Function.comp_apply]
    rw [ih (fun l' hl' => hp l' (List.mem_cons_of_mem _ hl')),
      dem_mul_left l (hp l List.mem_cons_self)]

/-- `∂_w` is `R^J`-linear if all the letters of `w` lie in `J`. -/
lemma demWord_mul_left_of_mem (J : Set (Fin (m - 1))) (w : List (Fin (m - 1)))
    (hw : ∀ l ∈ w, l ∈ J) {p : MvPolynomial (Fin m) k} (hp : p ∈ invariants k m J)
    (f : MvPolynomial (Fin m) k) : demWord w (p * f) = p * demWord w f :=
  demWord_mul_left w (fun l hl => hp l (hw l hl)) f

/-- `∂_w` has degree `-2 ℓ(w)`. -/
lemma demWord_mem_polyDeg (w : List (Fin (m - 1))) {d : ℤ} {f : MvPolynomial (Fin m) k}
    (hf : f ∈ polyDeg k m d) : demWord w f ∈ polyDeg k m (d - 2 * w.length) := by
  induction w generalizing d with
  | nil => simpa using hf
  | cons l w ih =>
    have := dem_mem_polyDeg l (ih hf)
    simp only [demWord_cons, LinearMap.coe_comp, Function.comp_apply, List.length_cons]
    convert this using 2
    push_cast; ring

end Demazure

/-! ### The word `s_p s_{p+1} ⋯ s_{p+a-1}` of a block -/

section BlockWord

variable (m) in
/-- The word `[s_p, s_{p+1}, …, s_{p+a-1}]` (letters out of range are dropped; they do not occur
in our uses). -/
def blockWord (p : ℕ) : ℕ → List (Fin (m - 1))
  | 0 => []
  | a + 1 => blockWord p a ++ (if h : p + a < m - 1 then [⟨p + a, h⟩] else [])

lemma mem_blockWord {p a : ℕ} {l : Fin (m - 1)} (hl : l ∈ blockWord m p a) :
    p ≤ (l : ℕ) ∧ (l : ℕ) < p + a := by
  induction a with
  | zero => simp [blockWord] at hl
  | succ a ih =>
    simp only [blockWord, List.mem_append] at hl
    rcases hl with hl | hl
    · have := ih hl; omega
    · split_ifs at hl with h
      · simp only [List.mem_singleton] at hl; subst hl; simp
      · simp at hl

lemma length_blockWord {p a : ℕ} (h : p + a ≤ m - 1) : (blockWord m p a).length = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [blockWord, List.length_append, show p + a < m - 1 by omega, ↓reduceDIte,
      ih (by omega)]
    rfl

variable [IsDomain k]

/-- **The key computation.** For `n ≤ a`, `∂_p ∘ ⋯ ∘ ∂_{p+a-1} (x_{p+a}^n)` is `0` if `n < a` and
`(-1)^a` if `n = a`. -/
theorem demWord_blockWord_X_pow (p : ℕ) (a : ℕ) (hq : p + a < m) (n : ℕ) (hn : n ≤ a) :
    demWord (blockWord m p a) (X ⟨p + a, hq⟩ ^ n : MvPolynomial (Fin m) k) =
      if n = a then (-1) ^ a else 0 := by
  induction a generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [blockWord]
  | succ a ih =>
    have ha : p + a < m - 1 := by omega
    let l : Fin (m - 1) := ⟨p + a, ha⟩
    have hhi : swapHi m l = ⟨p + (a + 1), hq⟩ := Fin.ext (by simp [l]; omega)
    have hlo : swapLo m l = ⟨p + a, by omega⟩ := Fin.ext rfl
    simp only [blockWord, ha, ↓reduceDIte, demWord_append, demWord_cons, demWord_nil,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
    rw [← hhi, dem_X_pow, map_neg, map_sum]
    have hterm : ∀ t ∈ range n,
        demWord (blockWord m p a)
          (X (swapLo m l) ^ t * X (swapHi m l) ^ (n - 1 - t) : MvPolynomial (Fin m) k) =
          X (swapHi m l) ^ (n - 1 - t) * (if t = a then (-1) ^ a else 0) := by
      intro t ht
      rw [mul_comm, demWord_mul_left, hlo, ih (by omega) t (by simp at ht; omega)]
      intro l' hl'
      have := mem_blockWord hl'
      rw [map_pow, rename_X]
      congr 1
      unfold simpleSwap
      rw [Equiv.swap_apply_of_ne_of_ne] <;>
        · intro h; have := congrArg Fin.val h; simp [l] at this; omega
    rw [Finset.sum_congr rfl hterm]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hna : n = a + 1
    · subst hna
      simp [pow_succ]
    · have h2 : a ∉ range n := by simp; omega
      simp [hna, h2]

end BlockWord

/-! ### Frobenius traces -/

section Frobenius

lemma mul_mem_polyDeg {d e : ℤ} {f g : MvPolynomial (Fin m) k} (hf : f ∈ polyDeg k m d)
    (hg : g ∈ polyDeg k m e) : f * g ∈ polyDeg k m (d + e) := by
  simp only [polyDeg, mem_weightedHomogeneousSubmodule] at hf hg ⊢
  exact hf.mul hg

lemma one_mem_polyDeg : (1 : MvPolynomial (Fin m) k) ∈ polyDeg k m 0 := by
  simp only [polyDeg, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_one k _

lemma pow_mem_polyDeg {d : ℤ} {f : MvPolynomial (Fin m) k} (hf : f ∈ polyDeg k m d) (n : ℕ) :
    f ^ n ∈ polyDeg k m (n * d) := by
  induction n with
  | zero => simpa using one_mem_polyDeg
  | succ n ih =>
    rw [pow_succ]
    convert mul_mem_polyDeg ih hf using 2
    push_cast; ring

lemma neg_one_pow_mul_mem_polyDeg {d : ℤ} {f : MvPolynomial (Fin m) k} (hf : f ∈ polyDeg k m d)
    (n : ℕ) : (-1) ^ n * f ∈ polyDeg k m d := by
  rcases neg_one_pow_eq_or (MvPolynomial (Fin m) k) n with h | h <;> rw [h]
  · simpa using hf
  · simpa using neg_mem hf

variable (S U : Subalgebra k (MvPolynomial (Fin m) k))
  (T : MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k) (τ : ℤ)

/-- Dual bases for a Frobenius trace `T` of an extension `S ⊆ U` of subalgebras of `R`:
homogeneous families `(b_j)`, `(b'_j)` in `U` of complementary degrees
(`deg b_j + deg b'_j + τ = 0`) with `g = ∑_j T(g b'_j) b_j = ∑_j T(g b_j) b'_j` for `g ∈ U`. -/
structure FrobBasis where
  /-- the index set -/
  ι : Type
  [fintype : Fintype ι]
  /-- the basis -/
  b : ι → MvPolynomial (Fin m) k
  /-- the dual basis -/
  b' : ι → MvPolynomial (Fin m) k
  /-- the degrees of the basis -/
  β : ι → ℤ
  /-- the degrees of the dual basis -/
  β' : ι → ℤ
  b_mem : ∀ j, b j ∈ U
  b'_mem : ∀ j, b' j ∈ U
  b_deg : ∀ j, b j ∈ polyDeg k m (β j)
  b'_deg : ∀ j, b' j ∈ polyDeg k m (β' j)
  deg_add : ∀ j, β j + β' j + τ = 0
  expand₁ : ∀ g ∈ U, ∑ j, T (g * b' j) * b j = g
  expand₂ : ∀ g ∈ U, ∑ j, T (g * b j) * b' j = g

attribute [instance] FrobBasis.fintype

/-- `T` is a Frobenius trace for the extension `S ⊆ U` (`S, U` subalgebras of `R`): `T` maps `U`
into `S`, is `S`-linear, homogeneous of degree `τ` (doubled grading), and admits dual bases
(`FrobBasis`).  For `U = R`, `S = R^J` and `T = ∂_{w}` this is the Frobenius property of the
extension `R^J ⊆ R` used in the proof of Lemma 7.4 (`thm:Abe`). -/
structure IsFrobTrace : Prop where
  map_mem : ∀ g ∈ U, T g ∈ S
  map_mul : ∀ f ∈ S, ∀ g, T (f * g) = f * T g
  map_deg : ∀ (d : ℤ) (f : MvPolynomial (Fin m) k), f ∈ polyDeg k m d → T f ∈ polyDeg k m (d + τ)
  basis : Nonempty (FrobBasis U T τ)

variable {U T τ S}

/-- **Frobenius traces compose**: if `T'` is a Frobenius trace for `S ⊆ U` and `T` one for
`U ⊆ R`, then `T' ∘ T` is one for `S ⊆ R` (dual bases: products of dual bases). -/
theorem IsFrobTrace.comp {T' : MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k} {τ' : ℤ}
    (hSU : S ≤ U) (h' : IsFrobTrace S U T' τ') (h : IsFrobTrace U ⊤ T τ) :
    IsFrobTrace S ⊤ (T' ∘ₗ T) (τ + τ') := by
  obtain ⟨B⟩ := h.basis
  obtain ⟨B'⟩ := h'.basis
  refine ⟨fun g _ => h'.map_mem _ (h.map_mem g trivial), fun f hf g => ?_,
    fun d f hf => ?_, ⟨?_⟩⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [h.map_mul f (hSU hf), h'.map_mul f hf]
  · have := h'.map_deg _ _ (h.map_deg d f hf)
    simpa [add_assoc] using this
  refine
    { ι := B.ι × B'.ι
      b := fun x => B.b x.1 * B'.b x.2
      b' := fun x => B.b' x.1 * B'.b' x.2
      β := fun x => B.β x.1 + B'.β x.2
      β' := fun x => B.β' x.1 + B'.β' x.2
      b_mem := fun _ => trivial
      b'_mem := fun _ => trivial
      b_deg := fun x => mul_mem_polyDeg (B.b_deg x.1) (B'.b_deg x.2)
      b'_deg := fun x => mul_mem_polyDeg (B.b'_deg x.1) (B'.b'_deg x.2)
      deg_add := fun x => by have := B.deg_add x.1; have := B'.deg_add x.2; linarith
      expand₁ := fun g _ => ?_
      expand₂ := fun g _ => ?_ }
  · simp only [LinearMap.coe_comp, Function.comp_apply, Fintype.sum_prod_type]
    calc ∑ l, ∑ r, T' (T (g * (B.b' l * B'.b' r))) * (B.b l * B'.b r)
        = ∑ l, (∑ r, T' (T (g * B.b' l) * B'.b' r) * B'.b r) * B.b l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show g * (B.b' l * B'.b' r) = B'.b' r * (g * B.b' l) by ring,
            h.map_mul _ (B'.b'_mem r), mul_comm (B'.b' r)]
          ring
      _ = ∑ l, T (g * B.b' l) * B.b l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [B'.expand₁ _ (h.map_mem _ trivial)]
      _ = g := B.expand₁ g trivial
  · simp only [LinearMap.coe_comp, Function.comp_apply, Fintype.sum_prod_type]
    calc ∑ l, ∑ r, T' (T (g * (B.b l * B'.b r))) * (B.b' l * B'.b' r)
        = ∑ l, (∑ r, T' (T (g * B.b l) * B'.b r) * B'.b' r) * B.b' l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show g * (B.b l * B'.b r) = B'.b r * (g * B.b l) by ring,
            h.map_mul _ (B'.b_mem r), mul_comm (B'.b r)]
          ring
      _ = ∑ l, T (g * B.b l) * B.b' l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [B'.expand₂ _ (h.map_mem _ trivial)]
      _ = g := B.expand₂ g trivial

/-- Dual bases from a spanning family `(b_i)` of `U` over `S` and a family `(b'_j)` in `U` with
`T(b_i b'_j) = δ_{ij}`. -/
def FrobBasis.ofDual (hSU : S ≤ U) (hmem : ∀ g ∈ U, T g ∈ S)
    (hmul : ∀ f ∈ S, ∀ g, T (f * g) = f * T g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b b' : ι → MvPolynomial (Fin m) k) (β β' : ι → ℤ) (hb : ∀ j, b j ∈ U) (hb' : ∀ j, b' j ∈ U)
    (hbd : ∀ j, b j ∈ polyDeg k m (β j)) (hbd' : ∀ j, b' j ∈ polyDeg k m (β' j))
    (hdeg : ∀ j, β j + β' j + τ = 0)
    (hspan : ∀ g ∈ U, ∃ α : ι → MvPolynomial (Fin m) k, (∀ i, α i ∈ S) ∧ g = ∑ i, α i * b i)
    (hdual : ∀ i j, T (b i * b' j) = if i = j then 1 else 0) : FrobBasis U T τ :=
  have e₁ : ∀ g ∈ U, ∑ j, T (g * b' j) * b j = g := by
    intro g hg
    obtain ⟨α, hα, rfl⟩ := hspan g hg
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, map_sum]
    simp_rw [mul_assoc, hmul _ (hα _), hdual, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  { ι := ι, b := b, b' := b', β := β, β' := β', b_mem := hb, b'_mem := hb', b_deg := hbd,
    b'_deg := hbd', deg_add := hdeg, expand₁ := e₁
    expand₂ := by
      intro g hg
      set h := ∑ j, T (g * b j) * b' j with hh
      have hhU : h ∈ U := Subalgebra.sum_mem _ fun j _ =>
        Subalgebra.mul_mem _ (hSU (hmem _ (Subalgebra.mul_mem _ hg (hb j)))) (hb' j)
      -- `T(h b_s) = T(g b_s)` for all `s`
      have h1 : ∀ s, T ((g - h) * b s) = 0 := by
        intro s
        rw [sub_mul, map_sub, sub_eq_zero, hh, Finset.sum_mul, map_sum]
        simp_rw [mul_assoc, hmul _ (hmem _ (Subalgebra.mul_mem _ hg (hb _))), mul_comm (b' _),
          hdual, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      have h2 : ∀ y ∈ U, T ((g - h) * y) = 0 := by
        intro y hy
        obtain ⟨α, hα, rfl⟩ := hspan y hy
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_left_comm, hmul _ (hα i), h1, mul_zero]
      have h3 := e₁ (g - h) (Subalgebra.sub_mem _ hg hhU)
      simp_rw [h2 _ (hb' _), zero_mul, Finset.sum_const_zero] at h3
      exact (sub_eq_zero.1 h3.symm).symm }

end Frobenius

/-! ### The Frobenius trace of a block, and the induction on `J` -/

section Block

variable [IsDomain k]

omit [IsDomain k] in
/-- The convolution identity behind the dual basis of `R^{J'}` over `R^J`: if `γ n = 0` for
`n < a` and `(q_u)` is the inverse of the power series `∑_d γ(a + d) X^d`, then
`∑_{u ≤ a - r} q_u γ(s + a - r - u) = δ_{rs}` for `r, s ≤ a`. -/
lemma conv_dual_aux (γ qq : ℕ → MvPolynomial (Fin m) k) (a : ℕ) (hlt : ∀ n < a, γ n = 0)
    (hconv : ∀ d, ∑ ij ∈ antidiagonal d, qq ij.1 * γ (a + ij.2) = if d = 0 then 1 else 0)
    (r s : ℕ) (hr : r ≤ a) (hs : s ≤ a) :
    ∑ u ∈ range (a - r + 1), qq u * γ (s + (a - r - u)) = if s = r then 1 else 0 := by
  by_cases hsr : s < r
  · rw [ite_eq_right (show ¬ s = r by omega)]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [hlt _ (by simp at hu; omega), mul_zero]
  · rw [← Finset.sum_subset (range_subset_range.2 (show s - r + 1 ≤ a - r + 1 by omega))]
    · have := hconv (s - r)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => qq i * γ (a + j))] at this
      have e : (s = r) = (s - r = 0) := propext (by omega)
      simp only [e]
      rw [← this]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [mem_range] at hu
      congr 2
      omega
    · intro u hu hu'
      simp only [mem_range] at hu hu'
      rw [hlt _ (by omega), mul_zero]

/-- **The Frobenius trace of a block.** Let `[p, q]` be a `J`-block, `a = q - p` and
`J' = J \ {s_{q-1}}` (so that `x_q` is a `J'`-block by itself).  Then
`∂_p ∘ ∂_{p+1} ∘ ⋯ ∘ ∂_{q-1}` is a Frobenius trace for `R^J ⊆ R^{J'}`, of degree `-2a`, with
basis `x_q^r` (`r ≤ a`). -/
theorem isFrobTrace_block {J : Set (Fin (m - 1))} {p q : Fin m} (h : IsBlock J p q) :
    IsFrobTrace (invariants k m J) (invariants k m (J \ {j | (j : ℕ) + 1 = q}))
      (demWord (blockWord m p ((q : ℕ) - p))) (-2 * (((q : ℕ) - p : ℕ) : ℤ)) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = (q : ℕ) - p := ⟨_, rfl⟩
  rw [← ha]
  have hpq : (p : ℕ) ≤ q := h.le
  have hq : (p : ℕ) + a < m := by omega
  have hXq : (X ⟨(p : ℕ) + a, hq⟩ : MvPolynomial (Fin m) k) = X q := by
    congr 1; ext; simp only; omega
  have hw : ∀ l ∈ blockWord m p a, l ∈ J := fun l hl => by
    have := mem_blockWord hl; exact h.inner l this.1 (by omega)
  have hSU := h.invariants_le_last k
  have hzU := h.X_mem_last k
  have hmul : ∀ f ∈ invariants k m J, ∀ g, demWord (blockWord m p a) (f * g) =
      f * demWord (blockWord m p a) g :=
    fun f hf g => demWord_mul_left_of_mem J _ hw hf g
  have hγ : ∀ n ≤ a, demWord (blockWord m p a) (X q ^ n : MvPolynomial (Fin m) k) =
      if n = a then (-1) ^ a else 0 := fun n hn => by
    rw [← hXq]; exact demWord_blockWord_X_pow (p : ℕ) a hq n hn
  have hmem : ∀ g ∈ invariants k m (J \ {j | (j : ℕ) + 1 = q}),
      demWord (blockWord m p a) g ∈ invariants k m J := by
    intro g hg
    obtain ⟨α, hα, rfl⟩ := h.exists_sum_last g hg
    rw [map_sum]
    refine Subalgebra.sum_mem _ fun r _ => ?_
    rw [hmul _ (hα r), hγ r (by omega)]
    refine Subalgebra.mul_mem _ (hα r) ?_
    split_ifs
    · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · exact Subalgebra.zero_mem _
  have hdeg : ∀ (d : ℤ) (f : MvPolynomial (Fin m) k), f ∈ polyDeg k m d →
      demWord (blockWord m p a) f ∈ polyDeg k m (d + -2 * (a : ℤ)) := by
    intro d f hf
    have := demWord_mem_polyDeg (blockWord m p a) hf
    rw [length_blockWord (by have := q.isLt; omega)] at this
    convert this using 2; ring
  -- the coefficients `c_d = ∂(x_q^{a+d})` and the inverse power series `Q`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MvPolynomial (Fin m) k,
      ∀ d, c d = demWord (blockWord m p a) (X q ^ (a + d)) := ⟨_, fun _ => rfl⟩
  have hcS : ∀ d, c d ∈ invariants k m J := fun d => by
    rw [hc]; exact hmem _ (Subalgebra.pow_mem _ hzU _)
  have hcdeg : ∀ d : ℕ, c d ∈ polyDeg k m (2 * (d : ℤ)) := fun d => by
    have := hdeg _ _ (pow_mem_polyDeg (X_mem_polyDeg (k := k) q) (a + d))
    rw [hc]; convert this using 2; push_cast; ring
  let u : (MvPolynomial (Fin m) k)ˣ := (-1) ^ a
  have hu : (u : MvPolynomial (Fin m) k) = (-1) ^ a := by simp [u]
  have hu' : ((u⁻¹ : (MvPolynomial (Fin m) k)ˣ) : MvPolynomial (Fin m) k) = (-1) ^ a := by
    simp [u]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = PowerSeries.invOfUnit (PowerSeries.mk c) u := ⟨_, rfl⟩
  have hqq : ∀ n : ℕ, PowerSeries.coeff n Q ∈ invariants k m J ∧
      PowerSeries.coeff n Q ∈ polyDeg k m (2 * (n : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hQ, PowerSeries.coeff_invOfUnit, ← hQ]
      split_ifs with hn
      · subst hn
        rw [hu']
        refine ⟨Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _, ?_⟩
        simpa using neg_one_pow_mul_mem_polyDeg (one_mem_polyDeg (k := k) (m := m)) a
      · rw [hu', show -((-1 : MvPolynomial (Fin m) k) ^ a) = (-1) ^ (a + 1) by ring]
        refine ⟨Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
          (Subalgebra.sum_mem _ fun x hx => ?_), neg_one_pow_mul_mem_polyDeg
            (Submodule.sum_mem _ fun x hx => ?_) _⟩
        · split_ifs with hx2
          · rw [PowerSeries.coeff_mk]
            exact Subalgebra.mul_mem _ (hcS _) (ih _ hx2).1
          · exact Subalgebra.zero_mem _
        · split_ifs with hx2
          · rw [PowerSeries.coeff_mk]
            have := mul_mem_polyDeg (hcdeg x.1) (ih _ hx2).2
            rw [mem_antidiagonal] at hx
            convert this using 2
            rw [← hx]; push_cast; ring
          · exact zero_mem _
  have hconv : ∀ d, ∑ ij ∈ antidiagonal d, PowerSeries.coeff ij.1 Q *
      demWord (blockWord m p a) (X q ^ (a + ij.2) : MvPolynomial (Fin m) k) =
        if d = 0 then 1 else 0 := by
    intro d
    have hQm : Q * PowerSeries.mk c = 1 := by
      rw [hQ]
      refine PowerSeries.invOfUnit_mul _ _ ?_
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hc, add_zero,
        hγ a le_rfl, ite_eq_left rfl, hu]
    have := congrArg (PowerSeries.coeff d) hQm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [PowerSeries.coeff_mk, hc]
  -- the dual bases
  refine ⟨hmem, hmul, hdeg, ⟨FrobBasis.ofDual hSU hmem hmul
    (fun r : Fin (a + 1) => (X q ^ (r : ℕ) : MvPolynomial (Fin m) k))
    (fun r => ∑ u ∈ range (a - r + 1), PowerSeries.coeff u Q * X q ^ (a - r - u))
    (fun r => 2 * (r : ℕ)) (fun r => 2 * ((a - r : ℕ) : ℤ))
    (fun r => Subalgebra.pow_mem _ hzU _)
    (fun r => Subalgebra.sum_mem _ fun u _ =>
      Subalgebra.mul_mem _ (hSU (hqq u).1) (Subalgebra.pow_mem _ hzU _))
    (fun r => by
      have := pow_mem_polyDeg (X_mem_polyDeg (k := k) q) r
      convert this using 2; ring)
    (fun r => Submodule.sum_mem _ fun u hu => by
      have := mul_mem_polyDeg (hqq u).2 (pow_mem_polyDeg (X_mem_polyDeg (k := k) q) (a - r - u))
      simp only [mem_range] at hu
      convert this using 2
      have := r.isLt
      push_cast [Nat.cast_sub (show (r : ℕ) ≤ a by omega),
        Nat.cast_sub (show u ≤ a - r by omega)]
      ring)
    (fun r => by
      have := r.isLt
      push_cast [Nat.cast_sub (show (r : ℕ) ≤ a by omega)]
      ring)
    (fun g hg => by subst ha; exact h.exists_sum_last g hg)
    (fun i j => ?_)⟩⟩
  rw [Finset.mul_sum, map_sum]
  have e : ∀ u ∈ range (a - j + 1), demWord (blockWord m p a)
      (X q ^ (i : ℕ) * (PowerSeries.coeff u Q * X q ^ (a - j - u))) =
      PowerSeries.coeff u Q * demWord (blockWord m p a) (X q ^ ((i : ℕ) + (a - j - u))) := by
    intro u _
    rw [← hmul _ (hqq u).1, pow_add]
    ring_nf
  rw [Finset.sum_congr rfl e]
  have := conv_dual_aux (fun n => demWord (blockWord m p a) (X q ^ n : MvPolynomial (Fin m) k))
    (fun n => PowerSeries.coeff n Q) a
    (fun n hn => by rw [hγ n hn.le, ite_eq_right hn.ne]) hconv j i (by have := j.isLt; omega)
    (by have := i.isLt; omega)
  rw [this]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [ite_eq_right (Fin.val_ne_of_ne hij), ite_eq_right hij]

omit [IsDomain k] in
/-- For `J = ∅` the identity is a Frobenius trace for `R ⊆ R`. -/
theorem isFrobTrace_empty :
    IsFrobTrace (invariants k m ∅) ⊤ (LinearMap.id : MvPolynomial (Fin m) k →ₗ[k] _) 0 := by
  refine ⟨fun g _ j hj => absurd hj (Set.notMem_empty j), fun _ _ _ => rfl,
    fun d f hf => by simpa using hf, ⟨?_⟩⟩
  exact
    { ι := Unit
      b := fun _ => 1
      b' := fun _ => 1
      β := fun _ => 0
      β' := fun _ => 0
      b_mem := fun _ => trivial
      b'_mem := fun _ => trivial
      b_deg := fun _ => one_mem_polyDeg
      b'_deg := fun _ => one_mem_polyDeg
      deg_add := fun _ => rfl
      expand₁ := fun g _ => by simp
      expand₂ := fun g _ => by simp }

/-- **Frobenius property of `R^J ⊆ R`.** For every set `J` of simple reflections there is a word
`w` in the letters of `J` such that the Demazure operator `∂_w : R → R^J` is a Frobenius trace
for `R^J ⊆ R`, of degree `-2 ℓ(w)`.  (The word is built block by block: remove the last simple
reflection `s_j` of the last block `[p, j + 1]` of `J` (`j = max J`), and prepend
`s_p s_{p+1} ⋯ s_j` to the word of `J \ {s_j}`.) -/
theorem exists_demWord_isFrobTrace (J : Set (Fin (m - 1))) :
    ∃ w : List (Fin (m - 1)), (∀ l ∈ w, l ∈ J) ∧
      IsFrobTrace (invariants k m J) ⊤ (demWord w) (-2 * (w.length : ℤ)) := by
  classical
  induction hn : J.ncard using Nat.strong_induction_on generalizing J with
  | _ n ih =>
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], fun l hl => by simp at hl, by simpa using isFrobTrace_empty⟩
  -- `j = max J`, and `[p, j + 1]` is the last block of `J`
  obtain ⟨j, hjJ, hjmax⟩ := (Set.toFinite J).toFinset.exists_max_image id
    ((Set.Finite.toFinset_nonempty _).2 hne)
  simp only [Set.Finite.mem_toFinset, id] at hjJ hjmax
  have hP : ∃ p : ℕ, ∀ l : Fin (m - 1), p ≤ (l : ℕ) → l ≤ j → l ∈ J :=
    ⟨j, fun l h1 h2 => by rwa [show l = j from le_antisymm h2 (Fin.le_iff_val_le_val.2 h1)]⟩
  set p := Nat.find hP with hp
  have hp_spec : ∀ l : Fin (m - 1), p ≤ (l : ℕ) → l ≤ j → l ∈ J := Nat.find_spec hP
  have hp_le : p ≤ j := Nat.find_min' hP
    (fun l h1 h2 => by rwa [show l = j from le_antisymm h2 (Fin.le_iff_val_le_val.2 h1)])
  have hj := j.isLt
  let q : Fin m := swapHi m j
  let p' : Fin m := ⟨p, by omega⟩
  have hblock : IsBlock J p' q := by
    refine ⟨Fin.le_iff_val_le_val.2 (by simp [p', q]; omega), fun l h1 h2 => ?_, fun l h1 hl => ?_,
      fun l h1 hl => ?_⟩
    · exact hp_spec l h1 (Fin.le_iff_val_le_val.2 (by simp [q] at h2; omega))
    · have h1p : (l : ℕ) + 1 = p := h1
      have hlt : (l : ℕ) < p := by omega
      refine Nat.find_min hP hlt fun l' h1' h2' => ?_
      by_cases hl' : l' = l
      · rwa [hl']
      · have : (l' : ℕ) ≠ l := fun h => hl' (Fin.ext h)
        exact hp_spec l' (by omega) h2'
    · have := Fin.le_iff_val_le_val.1 (hjmax l hl)
      simp [q] at h1; omega
  set I := J \ {l : Fin (m - 1) | (l : ℕ) + 1 = q} with hI
  have hIJ : I ⊆ J := Set.sdiff_subset
  have hjI : j ∉ I := fun h => h.2 (by simp [q])
  have hlt : I.ncard < n := by
    rw [← hn]
    exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hIJ).2 ⟨j, hjJ, hjI⟩)
  obtain ⟨w', hw'I, hw'⟩ := ih _ hlt I rfl
  have hqp : (q : ℕ) - (p' : ℕ) + (p' : ℕ) ≤ m - 1 := by simp [p', q]; omega
  refine ⟨blockWord m p' ((q : ℕ) - p') ++ w', fun l hl => ?_, ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · have := mem_blockWord hl
      exact hblock.inner l this.1 (by omega)
    · exact hIJ (hw'I l hl)
  · rw [demWord_append, List.length_append, length_blockWord (by omega)]
    have := (isFrobTrace_block (k := k) hblock).comp (hblock.invariants_le_last k) hw'
    convert this using 1
    push_cast; ring

end Block

end CatSW
