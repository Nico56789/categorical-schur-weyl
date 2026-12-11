/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.KrullSchmidt.Decomposition
public import CategoricalSchurWeyl.Decat.K0
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The split Grothendieck group of a Krull–Schmidt category is free

Let `C` be a Krull–Schmidt category (every object is a finite direct sum of objects with local
endomorphism rings) with finite biproducts.  Then the split Grothendieck group `K0 C` is a free
abelian group, with basis the classes `[L]` of the isomorphism classes of objects `L` with local
endomorphism rings (the indecomposable objects).

## Main declarations

* `LocalObj C`: objects with local endomorphism rings; `LocalIsoClass C`: their isomorphism
  classes; `LocalIsoClass.mk`, `LocalIsoClass.mk_eq_mk_iff`;
* `K0.multHom L : K0 C →+ ℤ` for `L` with local endomorphism ring: the multiplicity of `L` as a
  direct summand (`K0.multHom_mk_of_isLocalRing`);
* **`K0.basisLocal C : Basis (LocalIsoClass C) ℤ (K0 C)`**, `K0.basisLocal_mk`;
* `K0.free C : Module.Free ℤ (K0 C)`.
-/

@[expose] public section

namespace CatSW.KrullSchmidt

open CategoryTheory Limits Module

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Objects with local endomorphism rings. -/
def LocalObj : Type u := {X : C // IsLocalRing (End X)}

/-- Isomorphism of objects with local endomorphism rings. -/
instance LocalObj.setoid : Setoid (LocalObj C) where
  r X Y := Nonempty (X.1 ≅ Y.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

/-- Isomorphism classes of objects with local endomorphism rings (= isomorphism classes of
indecomposable objects, in a Krull–Schmidt category). -/
def LocalIsoClass : Type u := Quotient (LocalObj.setoid C)

variable {C}

/-- The isomorphism class of an object with local endomorphism ring. -/
def LocalIsoClass.mk (X : C) [h : IsLocalRing (End X)] : LocalIsoClass C :=
  Quotient.mk _ ⟨X, h⟩

lemma LocalIsoClass.mk_eq_mk_iff (X Y : C) [IsLocalRing (End X)] [IsLocalRing (End Y)] :
    LocalIsoClass.mk X = LocalIsoClass.mk Y ↔ Nonempty (X ≅ Y) :=
  Quotient.eq

/-- A representative of an isomorphism class. -/
noncomputable def LocalIsoClass.out (q : LocalIsoClass C) : C := (Quotient.out q).1

instance (q : LocalIsoClass C) : IsLocalRing (End q.out) := (Quotient.out q).2

lemma LocalIsoClass.mk_out (q : LocalIsoClass C) : LocalIsoClass.mk q.out = q :=
  Quotient.out_eq q

lemma LocalIsoClass.nonempty_iso_out (X : C) [IsLocalRing (End X)] :
    Nonempty ((LocalIsoClass.mk X).out ≅ X) :=
  Quotient.mk_out (s := LocalObj.setoid C) ⟨X, inferInstance⟩

namespace K0

/-- The class `[L] ∈ K0 C` of an isomorphism class of objects. -/
def localClass (q : LocalIsoClass C) : K0 C :=
  Quotient.lift (s := LocalObj.setoid C) (fun X => K0.mk X.1) (fun _ _ ⟨e⟩ => K0.mk_eq_of_iso e) q

@[simp]
lemma localClass_mk (X : C) [IsLocalRing (End X)] : localClass (LocalIsoClass.mk X) = K0.mk X :=
  rfl

lemma localClass_eq (q : LocalIsoClass C) : localClass q = K0.mk q.out := by
  conv_lhs => rw [← LocalIsoClass.mk_out q]
  rfl

section Mult

variable [IsKrullSchmidt C] (L : C) [IsLocalRing (End L)]

lemma mult_ne_top (X : C) : mult L X ≠ ⊤ := by
  classical
  obtain ⟨ι, _, F, c, hF, ⟨hc⟩, ⟨e⟩⟩ := IsKrullSchmidt.hasLocalDecomposition X
  rw [← mult_eq_of_iso L e, mult_pt_eq_card L hF c (IsBilimit.total hc)]
  exact ENat.natCast_ne_top _

/-- The **multiplicity homomorphism** `K0 C → ℤ`: `[X] ↦` the number of summands isomorphic to `L`
in a decomposition of `X` into objects with local endomorphism rings. -/
noncomputable def multHom : K0 C →+ ℤ :=
  K0.lift (fun X => ((mult L X).toNat : ℤ)) (fun e => by rw [mult_eq_of_iso L e])
    (fun c hc => by
      rw [mult_pt_of_binary_total L c (IsBilimit.binary_total hc),
        ENat.toNat_add (mult_ne_top L _) (mult_ne_top L _), Nat.cast_add])

lemma multHom_mk (X : C) : multHom L (K0.mk X) = ((mult L X).toNat : ℤ) :=
  K0.lift_mk _ _ _ X

open Classical in
lemma multHom_mk_of_isLocalRing (X : C) [IsLocalRing (End X)] :
    multHom L (K0.mk X) = if Nonempty (X ≅ L) then 1 else 0 := by
  rw [multHom_mk, mult_of_isLocalRing]
  split_ifs <;> rfl

end Mult

variable (C) [IsKrullSchmidt C] [HasFiniteBiproducts C]

omit [HasFiniteBiproducts C] in
lemma linearIndependent_localClass : LinearIndependent ℤ (localClass (C := C)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg q₀ hq₀
  have h := congrArg (multHom q₀.out) hg
  rw [map_sum, map_zero, Finset.sum_eq_single q₀] at h
  · have h1 : Nonempty (q₀.out ≅ q₀.out) := ⟨Iso.refl _⟩
    rw [map_zsmul, localClass_eq, multHom_mk_of_isLocalRing] at h
    simpa [h1] using h
  · intro q _ hq
    have h1 : ¬ Nonempty (q.out ≅ q₀.out) := by
      rintro ⟨e⟩
      apply hq
      rw [← LocalIsoClass.mk_out q, ← LocalIsoClass.mk_out q₀]
      exact (LocalIsoClass.mk_eq_mk_iff _ _).2 ⟨e⟩
    rw [map_zsmul, localClass_eq, multHom_mk_of_isLocalRing]
    simp [h1]
  · intro h; exact absurd hq₀ h

lemma span_localClass : ⊤ ≤ Submodule.span ℤ (Set.range (localClass (C := C))) := by
  intro x hx
  clear hx
  induction x using K0.induction_on with
  | zero => exact Submodule.zero_mem _
  | mk X =>
    obtain ⟨ι, _, F, c, hF, ⟨hc⟩, ⟨e⟩⟩ := IsKrullSchmidt.hasLocalDecomposition X
    rw [← K0.mk_eq_of_iso e, K0.mk_pt_of_bicone_isBilimit c hc]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨@LocalIsoClass.mk _ _ _ (F i)
      (hF i), ?_⟩
    exact @localClass_mk _ _ _ (F i) (hF i)
  | neg x hx => exact Submodule.neg_mem _ hx
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- **The split Grothendieck group of a Krull–Schmidt category is free**, with basis the classes
of the isomorphism classes of objects with local endomorphism rings. -/
noncomputable def basisLocal : Basis (LocalIsoClass C) ℤ (K0 C) :=
  Basis.mk (linearIndependent_localClass C) (span_localClass C)

@[simp]
lemma basisLocal_apply (q : LocalIsoClass C) : basisLocal C q = localClass q := by
  simp [basisLocal]

lemma basisLocal_mk (X : C) [IsLocalRing (End X)] :
    basisLocal C (LocalIsoClass.mk X) = K0.mk X := by
  simp

theorem free : Module.Free ℤ (K0 C) :=
  Module.Free.of_basis (basisLocal C)

end K0

end CatSW.KrullSchmidt
