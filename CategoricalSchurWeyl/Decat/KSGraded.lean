/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Graded
public import CategoricalSchurWeyl.KrullSchmidt.K0
public import CategoricalSchurWeyl.KrullSchmidt.LaurentFree
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Krull–Schmidt for degree-zero categories: freeness of `K0(C^gr)` over `𝒜`

Let `C` be a category with a hom-grading and grading shifts (`HomGrading C`, `HasShift C`), and
`C^gr = Deg0 C` its degree-zero subcategory, so that `K0(C^gr)` is an `𝒜 = ℤ[v, v⁻¹]`-module with
`v^t [M] = [M{t}]` (`Decat/Graded.lean`).

* (if degrees are stable under scalars, `HomGrading.IsSMulClosed k C`, then `C^gr` is `k`-linear:
  `WideSub.instLinear` in `TwoRep/Linear.lean`);
* `Deg0.endShiftEquiv M t : End (M{t}) ≃+* End M` in `C^gr` (conjugation by `M{t} ≅ M`);
  hence `isLocalRing_end_shift`: shifts preserve local endomorphism rings;
* **`K0.free_laurent_of_isKrullSchmidt`**: if `C^gr` is Krull–Schmidt and no object of `C^gr`
  with local endomorphism ring is isomorphic (in degree `0`) to a nontrivial shift of itself,
  then `K0(C^gr)` is a free `𝒜`-module (paper, Section 7.2, end of the proof of Lemma 7.4:
  "free over `𝒜` by Krull–Schmidt, since no indecomposable is isomorphic to a nontrivial shift of
  itself").  A basis is given by representatives of the shift orbits of isomorphism classes of
  indecomposables (`K0.basisLaurent`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits HomGrading KrullSchmidt LaurentPolynomial Module

universe u v

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HomGrading C] [IsNegClosed C] [HasShift C]

/-- Conjugation by the degree-`t` isomorphism `M{t} ≅ M` identifies the degree-zero endomorphism
rings of `M{t}` and `M`. -/
noncomputable def Deg0.endShiftEquiv (M : Deg0 C) (t : ℤ) :
    End (⟨shift M.obj t⟩ : Deg0 C) ≃+* End M where
  toFun f := End.of ⟨(shiftIso M.obj t).inv ≫ f.asHom.hom ≫ (shiftIso M.obj t).hom,
    isDeg_comp' (isDeg_inv _ (isDeg_shiftIso M.obj t))
      (isDeg_comp' f.asHom.property (isDeg_shiftIso M.obj t) (zero_add t)) (neg_add_cancel t)⟩
  invFun f := End.of ⟨(shiftIso M.obj t).hom ≫ f.asHom.hom ≫ (shiftIso M.obj t).inv,
    isDeg_comp' (isDeg_shiftIso M.obj t)
      (isDeg_comp' f.asHom.property (isDeg_inv _ (isDeg_shiftIso M.obj t)) (zero_add (-t)))
      (add_neg_cancel t)⟩
  left_inv f := by
    apply End.ext; apply WideSubcategory.hom_ext
    simp
  right_inv f := by
    apply End.ext; apply WideSubcategory.hom_ext
    simp
  map_mul' f g := by
    apply End.ext; apply WideSubcategory.hom_ext
    simp
  map_add' f g := by
    apply End.ext; apply WideSubcategory.hom_ext
    change _ = (shiftIso M.obj t).inv ≫ f.asHom.hom ≫ (shiftIso M.obj t).hom +
      (shiftIso M.obj t).inv ≫ g.asHom.hom ≫ (shiftIso M.obj t).hom
    change (shiftIso M.obj t).inv ≫ (f.asHom.hom + g.asHom.hom) ≫ (shiftIso M.obj t).hom = _
    simp [Preadditive.add_comp, Preadditive.comp_add]

/-- Shifts of objects with local (degree-zero) endomorphism rings have local endomorphism
rings. -/
lemma isLocalRing_end_shift (M : Deg0 C) [IsLocalRing (End M)] (t : ℤ) :
    IsLocalRing (End (⟨shift M.obj t⟩ : Deg0 C)) := by
  have : Nontrivial (End (⟨shift M.obj t⟩ : Deg0 C)) :=
    (Deg0.endShiftEquiv M t).symm.injective.nontrivial
  exact IsLocalRing.of_surjective' (Deg0.endShiftEquiv M t).symm.toRingHom
    (Deg0.endShiftEquiv M t).symm.surjective

omit [IsNegClosed C] in
/-- Shifting preserves isomorphism in `C^gr`. -/
lemma Deg0.nonempty_iso_shift {M N : Deg0 C} (e : M ≅ N) (t : ℤ) :
    Nonempty ((⟨shift M.obj t⟩ : Deg0 C) ≅ ⟨shift N.obj t⟩) :=
  ⟨Deg0.isoMk (shiftIso M.obj t ≪≫ Deg0.isoObj e ≪≫ (shiftIso N.obj t).symm)
    (isDeg_comp' (isDeg_shiftIso _ t) (isDeg_comp' (Deg0.isoObj_hom_isDeg e)
      (isDeg_inv _ (isDeg_shiftIso _ t)) (zero_add (-t))) (add_neg_cancel t))⟩

namespace K0

/-- The shift action on isomorphism classes of indecomposables: `[L] ↦ [L{t}]`. -/
noncomputable def shiftClass (t : ℤ) (q : LocalIsoClass (Deg0 C)) : LocalIsoClass (Deg0 C) :=
  @LocalIsoClass.mk _ _ _ (⟨shift q.out.obj t⟩ : Deg0 C) (isLocalRing_end_shift q.out t)

variable [HasDeg0Biproducts C] [IsKrullSchmidt (Deg0 C)]

lemma T_smul_basisLocal (t : ℤ) (q : LocalIsoClass (Deg0 C)) :
    (T t : LaurentPolynomial ℤ) • KrullSchmidt.K0.basisLocal (Deg0 C) q = KrullSchmidt.K0.basisLocal (Deg0 C) (shiftClass t q) := by
  rw [KrullSchmidt.K0.basisLocal_apply, KrullSchmidt.K0.basisLocal_apply,
    KrullSchmidt.K0.localClass_eq, shiftClass, KrullSchmidt.K0.localClass_eq]
  change (T t : LaurentPolynomial ℤ) • mkGr q.out.obj = _
  rw [T_smul_mkGr]
  have := @LocalIsoClass.nonempty_iso_out _ _ _ (⟨shift q.out.obj t⟩ : Deg0 C)
    (isLocalRing_end_shift q.out t)
  exact (K0.mk_eq_of_iso this.some).symm

/-- **Freeness of `K0(C^gr)` over `𝒜`.**  If `C^gr` is Krull–Schmidt and no indecomposable object
is isomorphic in degree `0` to a nontrivial shift of itself, then `K0(C^gr)` is a free
`ℤ[v, v⁻¹]`-module. -/
theorem free_laurent_of_isKrullSchmidt
    (hrigid : ∀ (L : Deg0 C) [IsLocalRing (End L)] (t : ℤ),
      Nonempty ((⟨shift L.obj t⟩ : Deg0 C) ≅ L) → t = 0) :
    Module.Free (LaurentPolynomial ℤ) (K0 (Deg0 C)) :=
  free_of_basis_shift (KrullSchmidt.K0.basisLocal (Deg0 C)) shiftClass T_smul_basisLocal (fun t q h => by
    apply hrigid q.out t
    have h' : shiftClass t q = LocalIsoClass.mk q.out := by rw [h, LocalIsoClass.mk_out]
    exact (@LocalIsoClass.mk_eq_mk_iff _ _ _ _ _ (isLocalRing_end_shift q.out t) _).1 h')

end K0

end Shift

end CatSW
