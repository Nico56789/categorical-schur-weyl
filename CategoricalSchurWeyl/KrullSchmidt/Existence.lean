/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.KrullSchmidt.Decomposition
public import CategoricalSchurWeyl.KrullSchmidt.LocalAlgebra
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hom-finite Karoubian linear categories are Krull–Schmidt

Let `k` be a field and `C` a `k`-linear category in which all hom spaces are finite-dimensional
and idempotents split.  Then:

* `isLocalRing_end`: a nonzero object whose only idempotent endomorphisms are `0` and `𝟙` has a
  local endomorphism ring (Fitting's lemma, `isLocalRing_of_finiteDimensional`);
* **`hasLocalDecomposition`**: every object is a finite direct sum of objects with local
  endomorphism rings (by induction on `dim_k End(X)`: a nontrivial idempotent `e` splits `X` as
  `Y ⊞ Z` with `dim End Y, dim End Z < dim End X`);
* **`isKrullSchmidt`**: `C` is Krull–Schmidt.

Nothing about biproducts is assumed: the biproducts used are constructed from split idempotents.
-/

@[expose] public section

namespace CatSW.KrullSchmidt

open CategoryTheory Limits Module

universe v u

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

instance (X : C) : FiniteDimensional k (End X) :=
  LinearEquiv.finiteDimensional (End.linearEquiv (R := k)).symm

lemma nontrivial_end_of_not_isZero {X : C} (hX : ¬ IsZero X) : Nontrivial (End X) :=
  ⟨⟨1, 0, fun h => hX ((IsZero.iff_id_eq_zero X).2 (congrArg End.asHom h))⟩⟩

include k in
/-- A nonzero object whose only idempotent endomorphisms are `0` and `𝟙` has a local
endomorphism ring. -/
theorem isLocalRing_end {X : C} (hX : ¬ IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : IsLocalRing (End X) := by
  have := nontrivial_end_of_not_isZero hX
  refine isLocalRing_of_finiteDimensional k fun e he => ?_
  rcases h e.asHom (congrArg End.asHom he) with h0 | h1
  · exact Or.inl (End.ext h0)
  · exact Or.inr (End.ext h1)

include k in
/-- If `Y` is a retract of `X` via `iY, pY` and `Z` a nonzero retract via `iZ, pZ` with
`iZ ≫ pY = 0`, then `dim End Y < dim End X`. -/
lemma finrank_end_lt {X Y Z : C} (iY : Y ⟶ X) (pY : X ⟶ Y) (hY : iY ≫ pY = 𝟙 Y) (iZ : Z ⟶ X)
    (pZ : X ⟶ Z) (hZ : iZ ≫ pZ = 𝟙 Z) (hZ0 : ¬ IsZero Z) (h0 : iZ ≫ pY = 0) :
    finrank k (Y ⟶ Y) < finrank k (X ⟶ X) := by
  let φ : (Y ⟶ Y) →ₗ[k] (X ⟶ X) :=
    { toFun := fun f => pY ≫ f ≫ iY
      map_add' := by simp
      map_smul' := by simp }
  let ψ : (X ⟶ X) →ₗ[k] (Z ⟶ Z) :=
    { toFun := fun g => iZ ≫ g ≫ pZ
      map_add' := by simp
      map_smul' := by simp }
  have hφ : Function.Injective φ := by
    intro f f' hff'
    have := congrArg (fun g => iY ≫ g ≫ pY) hff'
    simpa [φ, reassoc_of% hY, hY] using this
  have hle : LinearMap.range φ ≤ LinearMap.ker ψ := by
    rintro _ ⟨f, rfl⟩
    simp [φ, ψ, reassoc_of% h0]
  have hlt : LinearMap.ker ψ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : ψ (𝟙 X) = 0 := by
      rw [← LinearMap.mem_ker, htop]; trivial
    apply hZ0
    rw [IsZero.iff_id_eq_zero, ← hZ]
    simpa [ψ] using this
  calc finrank k (Y ⟶ Y) = finrank k (LinearMap.range φ) :=
        (LinearMap.finrank_range_of_inj hφ).symm
    _ ≤ finrank k (LinearMap.ker ψ) := Submodule.finrank_mono hle
    _ < finrank k (X ⟶ X) := Submodule.finrank_lt hlt.ne

variable [IsIdempotentComplete C]

include k in
/-- **Existence of Krull–Schmidt decompositions**: in a `k`-linear category with
finite-dimensional hom spaces and split idempotents, every object is a finite direct sum of
objects with local endomorphism rings. -/
theorem hasLocalDecomposition (X : C) : HasLocalDecomposition X := by
  induction h : finrank k (X ⟶ X) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases hX : IsZero X
  · exact HasLocalDecomposition.of_isZero hX
  by_cases hidem : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X
  · have := isLocalRing_end k hX hidem
    exact HasLocalDecomposition.of_isLocalRing X
  push Not at hidem
  obtain ⟨e, he, he0, he1⟩ := hidem
  obtain ⟨Y, iY, pY, hY, hYe⟩ := IsIdempotentComplete.idempotents_split X e he
  obtain ⟨Z, iZ, pZ, hZ, hZe⟩ :=
    IsIdempotentComplete.idempotents_split X (𝟙 X - e) (Idempotents.idem_of_id_sub_idem e he)
  have hYZ : iY ≫ pZ = 0 := by
    have : iY ≫ (𝟙 X - e) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← hYe, reassoc_of% hY, sub_self]
    calc iY ≫ pZ = iY ≫ (pZ ≫ iZ) ≫ pZ := by rw [Category.assoc, hZ, Category.comp_id]
      _ = 0 := by rw [hZe, ← Category.assoc, this, zero_comp]
  have hZY : iZ ≫ pY = 0 := by
    have : iZ ≫ e = 0 := by
      have h1 : iZ ≫ (𝟙 X - e) = iZ := by rw [← hZe, reassoc_of% hZ]
      rw [Preadditive.comp_sub, Category.comp_id] at h1
      have : iZ - (iZ - iZ ≫ e) = iZ ≫ e := by abel
      rw [← this, h1, sub_self]
    calc iZ ≫ pY = iZ ≫ (pY ≫ iY) ≫ pY := by rw [Category.assoc, hY, Category.comp_id]
      _ = 0 := by rw [hYe, ← Category.assoc, this, zero_comp]
  have hY0 : ¬ IsZero Y := fun h0 => he0 (by rw [← hYe, h0.eq_of_src iY 0, comp_zero])
  have hZ0 : ¬ IsZero Z := fun h0 => he1 (by
    have : 𝟙 X - e = 0 := by rw [← hZe, h0.eq_of_src iZ 0, comp_zero]
    exact (sub_eq_zero.1 this).symm)
  let b : BinaryBicone Y Z :=
    { pt := X
      fst := pY
      snd := pZ
      inl := iY
      inr := iZ
      inl_fst := hY
      inl_snd := hYZ
      inr_fst := hZY
      inr_snd := hZ }
  have hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
    change pY ≫ iY + pZ ≫ iZ = 𝟙 X
    rw [hYe, hZe]; abel
  exact HasLocalDecomposition.of_binaryBicone b hb
    (ih _ (h ▸ finrank_end_lt k iY pY hY iZ pZ hZ hZ0 hZY) Y rfl)
    (ih _ (h ▸ finrank_end_lt k iZ pZ hZ iY pY hY hY0 hYZ) Z rfl)

include k in
/-- **A `k`-linear category with finite-dimensional hom spaces and split idempotents is
Krull–Schmidt.** -/
theorem isKrullSchmidt : IsKrullSchmidt C :=
  ⟨hasLocalDecomposition k⟩

end

end CatSW.KrullSchmidt
