/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Relations
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Group.Int

/-!
# Integrable 2-representations: the full Definition 4.2 and integrability

`CatSW.KMData.IsTwoRep` (file `Relations.lean`) records the weight conditions of (R2) and the
relations (R3), (R4) of Definition 4.2.  It does **not** contain

* the decomposition `𝒱 = ⨁_λ 𝒱_λ` of (R1), which consists of two conditions:
  1. there are no nonzero morphisms between objects of different weights
     (`KMData.WtOrthogonal`);
  2. every object is a finite direct sum (biproduct) of objects of single weights
     (`KMData.WtDecomposable`, stated with explicit inclusions and projections;
     `KMData.WtDecomposable.exists_bicone` repackages it as a Mathlib bilimit bicone);
* the *biadjointness* of (R2): besides the adjunction `E_i ⊣ F_i` (part of the data
  `KMData.adj`), there is an adjunction `F_i ⊣ E_i`;
* integrability (Theorem 5.2: "an integrable 2-representation"): the functors `E_i`, `F_i` are
  *locally nilpotent*, i.e. for every object `M` some power `E_i^N M`, `F_i^N M` is a zero
  object (`KMData.LocallyNilpotent`).  This is the standard notion (Chuang–Rouquier, Rouquier,
  Khovanov–Lauda); the paper justifies it for `𝒱_{m,n}` by "only finitely many weight categories
  are nonzero" (proof of Theorem 5.2).

The structure `KMData.IsIntegrableTwoRep` bundles `IsTwoRep` with all of these.

## The paper's justification of integrability

`KMData.locallyNilpotent_of_finite_support`: if every object is a finite sum of objects of single
weights, `E_i 𝒱_λ ⊆ 𝒱_{λ+α_i}`, `F_i 𝒱_λ ⊆ 𝒱_{λ-α_i}`, objects of weight outside a *finite* set
`S` are zero, and there is an additive height function `ht : Λ →+ ℤ` with `ht α_i > 0`, then
all `E_i`, `F_i` are locally nilpotent.  (The height only serves to see that the weights
`λ + N α_i` eventually leave `S`.)

## Powers of functors

`CatSW.funPow G N = G ⋙ ⋯ ⋙ G` (`N` factors; `funPow G 0 = 𝟭`).  In the paper's right-to-left
notation this is `G^N`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits

universe w v u

section FunPow

variable {C : Type u} [Category.{v} C]

/-- The `N`-th power `G^N = G ⋙ ⋯ ⋙ G` of an endofunctor (`G^0 = 𝟭`). -/
def funPow (G : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | N + 1 => funPow G N ⋙ G

@[simp] lemma funPow_zero (G : C ⥤ C) : funPow G 0 = 𝟭 C := rfl

lemma funPow_succ (G : C ⥤ C) (N : ℕ) : funPow G (N + 1) = funPow G N ⋙ G := rfl

@[simp] lemma funPow_succ_obj (G : C ⥤ C) (N : ℕ) (M : C) :
    (funPow G (N + 1)).obj M = G.obj ((funPow G N).obj M) := rfl

/-- The objects of `G^N M` are the iterates `G.obj^[N] M`. -/
lemma funPow_obj (G : C ⥤ C) (N : ℕ) (M : C) : (funPow G N).obj M = G.obj^[N] M := by
  induction N with
  | zero => rfl
  | succ N ih => rw [funPow_succ_obj, ih, Function.iterate_succ_apply']

/-- Powers of an additive functor are additive. -/
instance funPow_additive [Preadditive C] (G : C ⥤ C) [G.Additive] (N : ℕ) :
    (funPow G N).Additive := by
  induction N with
  | zero => exact inferInstanceAs (𝟭 C).Additive
  | succ N ih => exact inferInstanceAs (funPow G N ⋙ G).Additive

/-- If `G^N M` is zero, so is `G^{N'} M` for `N ≤ N'` (for `G` preserving zero morphisms). -/
lemma funPow_isZero_mono [HasZeroMorphisms C] (G : C ⥤ C) [G.PreservesZeroMorphisms] {M : C}
    {N N' : ℕ} (h : N ≤ N') (hN : IsZero ((funPow G N).obj M)) : IsZero ((funPow G N').obj M) := by
  induction N', h using Nat.le_induction with
  | base => exact hN
  | succ N' _ ih => exact Functor.map_isZero G ih

end FunPow

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

namespace KMData

variable (D : KMData k I Λ V)

/-- (R1), first half of `𝒱 = ⨁_λ 𝒱_λ`: there are no nonzero morphisms between objects of
different weights. -/
def WtOrthogonal : Prop :=
  ∀ (lam mu : Λ) (M M' : V), lam ≠ mu → D.wt lam M → D.wt mu M' → ∀ f : M ⟶ M', f = 0

/-- (R1), second half of `𝒱 = ⨁_λ 𝒱_λ`: every object `M` is a finite direct sum of objects
`N j` of single weights `lam j`, with inclusions `q j : N j ⟶ M` and projections `p j : M ⟶ N j`
satisfying the biproduct equations `q j ≫ p j = 𝟙`, `q j ≫ p j' = 0` (`j ≠ j'`) and
`∑ j, p j ≫ q j = 𝟙 M`. -/
def WtDecomposable : Prop :=
  ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (N : ι → V) (lam : ι → Λ) (p : ∀ j, M ⟶ N j)
    (q : ∀ j, N j ⟶ M), (∀ j, D.wt (lam j) (N j)) ∧ (∀ j, q j ≫ p j = 𝟙 (N j)) ∧
      (∀ j j', j ≠ j' → q j ≫ p j' = 0) ∧ ∑ j, p j ≫ q j = 𝟙 M

/-- Integrability: the functors `E_i` and `F_i` are locally nilpotent, i.e. for every object `M`
and every `i` there is `N` such that `E_i^N M` and `F_i^N M` are zero objects. -/
def LocallyNilpotent : Prop :=
  ∀ (i : I) (M : V), ∃ N : ℕ, IsZero ((funPow (D.E i) N).obj M) ∧ IsZero ((funPow (D.F i) N).obj M)

variable {D}

/-- The decomposition of `WtDecomposable` is a bilimit bicone in Mathlib's sense, with cone point
`M`: `M ≅ ⨁_j N j`. -/
lemma WtDecomposable.exists_bicone (h : D.WtDecomposable) (M : V) :
    ∃ (ι : Type) (_ : Fintype ι) (N : ι → V) (lam : ι → Λ) (b : Bicone N),
      (∀ j, D.wt (lam j) (N j)) ∧ b.pt = M ∧ Nonempty b.IsBilimit := by
  classical
  obtain ⟨ι, _, N, lam, p, q, hwt, hqp, hqp', htot⟩ := h M
  let b : Bicone N :=
    { pt := M
      π := p
      ι := q
      ι_π := fun j j' => by
        by_cases hj : j = j'
        · subst hj; simp [hqp]
        · simp [hj, hqp' j j' hj] }
  exact ⟨ι, inferInstance, N, lam, b, hwt, rfl, ⟨isBilimitOfTotal b htot⟩⟩

end KMData

/-- **Definition 4.2, complete**, together with **integrability** (Theorem 5.2): the datum `D`
is an integrable 2-representation of `𝒜_{n+1}`.  On top of `KMData.IsTwoRep` ((R2) weight
conditions, (R3), (R4)) it requires

* (R1) `𝒱 = ⨁_λ 𝒱_λ`: `wt_orth` and `wt_decomp`;
* (R2) biadjointness: an adjunction `F_i ⊣ E_i` for every `i` (the adjunction `E_i ⊣ F_i` is
  `D.adj i`);
* integrability: `E_i`, `F_i` are locally nilpotent. -/
structure KMData.IsIntegrableTwoRep {n : ℕ} {Λ : Type*} [AddCommGroup Λ]
    (D : KMData k (Fin n) Λ V) (α : Fin n → Λ) (pairing : Λ → Fin n → ℤ) : Prop
    extends D.IsTwoRep α pairing where
  /-- (R1): no nonzero morphisms between objects of different weights -/
  wt_orth : D.WtOrthogonal
  /-- (R1): every object is a finite direct sum of objects of single weights -/
  wt_decomp : D.WtDecomposable
  /-- (R2): `E_i` and `F_i` are biadjoint; `E_i ⊣ F_i` is `D.adj i`, this is `F_i ⊣ E_i` -/
  biadj : ∀ i : Fin n, Nonempty (D.F i ⊣ D.E i)
  /-- integrability: `E_i` and `F_i` are locally nilpotent -/
  locallyNilpotent : D.LocallyNilpotent

namespace KMData

variable {D : KMData k I Λ V}

/-- Auxiliary: iterating a functor `G` that shifts weights by `a`, with `ht a > 0`, on an object
of a single weight eventually produces a zero object, if objects of weight outside a finite set
`S` are zero. -/
lemma exists_funPow_isZero_of_wt [AddCommGroup Λ] (G : V ⥤ V) (a : Λ)
    (hG : ∀ (lam : Λ) (M : V), D.wt lam M → D.wt (lam + a) (G.obj M))
    (S : Set Λ) (hS : S.Finite) (hzero : ∀ lam, lam ∉ S → ∀ M : V, D.wt lam M → IsZero M)
    (ht : Λ →+ ℤ) (ha : 0 < ht a) (lam : Λ) (M : V) (hM : D.wt lam M) :
    ∃ N : ℕ, IsZero ((funPow G N).obj M) := by
  -- weights of the iterates
  have hwt : ∀ N : ℕ, D.wt (lam + N • a) ((funPow G N).obj M) := by
    intro N
    induction N with
    | zero => simpa using hM
    | succ N ih =>
      have := hG _ _ ih
      rwa [add_assoc, ← succ_nsmul] at this
  -- a bound for the height on `S`
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ mu ∈ S, ht mu ≤ B := by
    obtain ⟨B, hB⟩ := (hS.image ht).bddAbove
    exact ⟨B, fun mu hmu => hB ⟨mu, hmu, rfl⟩⟩
  refine ⟨(B - ht lam).toNat + 1, hzero _ ?_ _ (hwt _)⟩
  intro hmem
  have h1 := hB _ hmem
  rw [map_add, map_nsmul, nsmul_eq_mul] at h1
  have h2 : ((B - ht lam).toNat + 1 : ℤ) ≤ ((B - ht lam).toNat + 1 : ℕ) * ht a := by
    push_cast
    nlinarith
  have h3 : B - ht lam ≤ ((B - ht lam).toNat : ℤ) := Int.self_le_toNat _
  push_cast at h1 h2
  linarith

/-- Auxiliary: a functor `G` shifting weights by `a` with `ht a > 0` is locally nilpotent, if
every object is a finite sum of objects of single weights and only finitely many weights carry
nonzero objects. -/
lemma exists_funPow_isZero [AddCommGroup Λ] (G : V ⥤ V) [G.Additive] (a : Λ)
    (hG : ∀ (lam : Λ) (M : V), D.wt lam M → D.wt (lam + a) (G.obj M))
    (hdec : D.WtDecomposable)
    (S : Set Λ) (hS : S.Finite) (hzero : ∀ lam, lam ∉ S → ∀ M : V, D.wt lam M → IsZero M)
    (ht : Λ →+ ℤ) (ha : 0 < ht a) (M : V) :
    ∃ N : ℕ, IsZero ((funPow G N).obj M) := by
  classical
  obtain ⟨ι, _, Nj, lam, p, q, hwt, -, -, htot⟩ := hdec M
  choose Nf hNf using fun j =>
    exists_funPow_isZero_of_wt G a hG S hS hzero ht ha (lam j) (Nj j) (hwt j)
  let N := Finset.univ.sup Nf
  refine ⟨N, ?_⟩
  rw [IsZero.iff_id_eq_zero]
  have hz : ∀ j, IsZero ((funPow G N).obj (Nj j)) := fun j =>
    funPow_isZero_mono G (Finset.le_sup (Finset.mem_univ j)) (hNf j)
  rw [← (funPow G N).map_id, ← htot, Functor.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Functor.map_comp, (hz j).eq_of_src ((funPow G N).map (q j)) 0, Limits.comp_zero]

/-- **Integrability from finiteness of the support** (paper, proof of Theorem 5.2: "it is
integrable because only finitely many weight categories are nonzero"): if every object is a
finite direct sum of objects of single weights, `E_i 𝒱_λ ⊆ 𝒱_{λ+α_i}`,
`F_i 𝒱_λ ⊆ 𝒱_{λ-α_i}`, the objects of weight outside a finite set `S` are zero, and there is an
additive height `ht : Λ →+ ℤ` with `ht α_i > 0`, then the `E_i` and `F_i` are locally
nilpotent. -/
theorem locallyNilpotent_of_finite_support [AddCommGroup Λ] (D : KMData k I Λ V) (α : I → Λ)
    (hE : ∀ (i : I) (lam : Λ) (M : V), D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
    (hF : ∀ (i : I) (lam : Λ) (M : V), D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))
    (hdec : D.WtDecomposable)
    (S : Set Λ) (hS : S.Finite) (hzero : ∀ lam, lam ∉ S → ∀ M : V, D.wt lam M → IsZero M)
    (ht : Λ →+ ℤ) (hht : ∀ i, 0 < ht (α i)) :
    D.LocallyNilpotent := by
  intro i M
  obtain ⟨N₁, h₁⟩ := exists_funPow_isZero (D := D) (D.E i) (α i) (hE i) hdec S hS hzero ht
    (hht i) M
  obtain ⟨N₂, h₂⟩ := exists_funPow_isZero (D := D) (D.F i) (-α i)
    (fun lam M h => by simpa [sub_eq_add_neg] using hF i lam M h) hdec S hS hzero (-ht)
    (by simpa using hht i) M
  exact ⟨max N₁ N₂, funPow_isZero_mono _ (le_max_left _ _) h₁,
    funPow_isZero_mono _ (le_max_right _ _) h₂⟩

end KMData

end CatSW
