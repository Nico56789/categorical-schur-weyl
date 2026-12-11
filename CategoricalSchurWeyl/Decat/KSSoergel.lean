/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.External
public import CategoricalSchurWeyl.Decat.KSGraded
public import CategoricalSchurWeyl.KrullSchmidt.Existence
public import CategoricalSchurWeyl.Decat.KSRigid
public import CategoricalSchurWeyl.Decat.KSSummand

/-!
# Krull–Schmidt for singular Soergel bimodules: proof of `KSHyp`

For `k` a field, the category `(^J𝓑^∅)^gr` of singular Soergel `(R^J, R)`-bimodules with
degree-zero morphisms is Krull–Schmidt, and `[^J𝓑^∅]` is a free `𝒜`-module (paper, Section 7.2,
end of the proof of Lemma 7.4).

* `Vmn.finiteDimensional_hom_deg0`: degree-zero hom spaces are finite-dimensional
  (`IsSingSoergel.rightFG`, `RightFG.finiteDimensional_of_injective`);
* `Vmn.isIdempotentComplete_deg0`: degree-zero idempotents split (images of idempotents,
  `GrBimod.exists_split_idempotent`, and closure under summands,
  `IsSingSoergel.of_isGradedSummand'`);
* `Vmn.shift_rigid`: no nonzero object is isomorphic in degree `0` to a nontrivial shift of
  itself (`GrBimod.eq_zero_of_shift_iso`);
* `Vmn.isKrullSchmidt_deg0` (via `KrullSchmidt.isKrullSchmidt`);
* **`Vmn.ksHyp : KSHyp k m`** (via `K0.free_laurent_of_isKrullSchmidt`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits HomGrading KrullSchmidt GrBimod

universe u

variable (k : Type u) [Field k] (m : ℕ)

namespace Vmn

variable (J : Set (Fin (m - 1)))

/-- Degree-zero hom spaces of singular Soergel bimodules are finite-dimensional. -/
theorem finiteDimensional_hom_deg0 (X Y : Deg0 (SBim k m J ∅)) :
    FiniteDimensional k (X ⟶ Y) :=
  RightFG.finiteDimensional_of_injective (Rinv.finiteDimensional_deg k m ∅)
    X.obj.property.rightFG Y.obj.property.rightFG
    { toFun := fun f => f.hom.hom.toLin
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ _ h => WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ (GrBimod.hom_ext h)))
    (fun f => f.hom.hom.isBimodMap) (fun f => f.property)

/-- Degree-zero idempotents split in `^J𝓑^∅` (the class of singular Soergel bimodules is closed
under graded summands, `IsSingSoergel.of_isGradedSummand'`). -/
theorem isIdempotentComplete_deg0 : IsIdempotentComplete (Deg0 (SBim k m J ∅)) := by
  refine ⟨fun X p hp => ?_⟩
  have hp' : p.hom.hom ≫ p.hom.hom = p.hom.hom := congrArg (fun f => f.hom.hom) hp
  obtain ⟨I, i, q, hi, hq, hiq, hqi⟩ := exists_split_idempotent p.hom.hom p.property hp'
  have hI : IsSingSoergel k m J ∅ I :=
    IsSingSoergel.of_isGradedSummand' X.obj.property ⟨i, q, hi, hq, hiq⟩
  let Y : Deg0 (SBim k m J ∅) := ⟨⟨I, hI⟩⟩
  exact ⟨Y, ⟨ObjectProperty.homMk (X := Y.obj) (Y := X.obj) i, hi⟩,
    ⟨ObjectProperty.homMk (X := X.obj) (Y := Y.obj) q, hq⟩,
    WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ hiq),
    WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ hqi)⟩

theorem shift_rigid (L : Deg0 (SBim k m J ∅)) (hL : ¬ IsZero L) (t : ℤ)
    (e : (⟨HasShift.shift L.obj t⟩ : Deg0 (SBim k m J ∅)) ≅ L) : t = 0 := by
  have hne : ∃ x : L.obj.obj, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hL
    rw [IsZero.iff_id_eq_zero]
    apply WideSubcategory.hom_ext _
    apply ObjectProperty.hom_ext
    apply GrBimod.hom_ext
    ext x
    rw [h x]
    simp
  exact GrBimod.eq_zero_of_shift_iso L.obj.property.degBddBelow hne
    ((IsSingSoergel k m J ∅).ι.mapIso (Deg0.isoObj e)) (Deg0.isoObj_hom_isDeg e)

/-- `(^J𝓑^∅)^gr` is Krull–Schmidt (`k` a field). -/
theorem isKrullSchmidt_deg0 : IsKrullSchmidt (Deg0 (SBim k m J ∅)) :=
  have := finiteDimensional_hom_deg0 k m J
  have := isIdempotentComplete_deg0 k m J
  isKrullSchmidt k

/-- **Krull–Schmidt for singular Soergel bimodules**: for `k` a field, `[^J𝓑^∅]` is a free
`𝒜`-module.  This discharges the hypothesis `KSHyp` of `Decat/External.lean`. -/
theorem ksHyp : KSHyp k m where
  free J := by
    have := isKrullSchmidt_deg0 k m J
    refine K0.free_laurent_of_isKrullSchmidt (fun L _ t ⟨e⟩ => shift_rigid k m J L ?_ t e)
    intro hL
    exact one_ne_zero (End.ext (hL.eq_of_src _ _) : (1 : End L) = 0)

end Vmn

end CatSW
