/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.ClassicalSoergel
public import CategoricalSchurWeyl.Soergel.CentralLocal

/-!
# `^∅𝓑^∅` is the ordinary category of Soergel bimodules (reduction to `R ⊗_{R^J} R`)

Paper, Section 3.2 (`\label{sec:singSoergel}`, main.tex l. 749): "By [W] (and the proof of
Lemma 7.4 over any field), `^∅𝓑^∅` is the usual category of Soergel bimodules."

We prove `IsSoergel k m M ↔ IsSingSoergel k m ∅ ∅ M` (`k` a field) assuming the statement
`ClassicalRJR k m`: *for every `J`, the `(R, R)`-bimodule `R ⊗_{R^J} R` is a graded summand of a
grading shift of a classical Bott–Samelson bimodule* (proved in `Soergel/ClassicalRJR.lean`; the
unconditional statements are in `Soergel/ClassicalMain.lean`).  The hypothesis is an explicit
argument, instantiated there.

The induction is the one of the proof of Lemma 7.4 (`thm:Abe`): for a singular expression
`e = (J = J_0, …, J_d = K)` we show that `R ⊗_{R^J} BS(e) ⊗_{R^K} R` is a graded summand of a
shifted classical Bott–Samelson bimodule, by induction on `d` (removing the first step):

* `d = 0`: `R ⊗_{R^J} R^J ⊗_{R^J} R ≅ R ⊗_{R^J} R` (`ClassicalRJR`);
* first step `J ⊆ J'`: `R ⊗_{R^J} R^J ⊗_{R^{J'}} X ≅ R ⊗_{R^{J'}} X` (induction);
* first step `J' ⊆ J`: `R^{J'}` is a graded `(R^{J'}, R^{J'})`-summand of `R`
  (`isGradedSummand_stepBimod_comp`), so `R ⊗_{R^J} R^{J'} ⊗_{R^{J'}} X` is a graded summand of
  `(R ⊗_{R^J} R) ⊗_R (R ⊗_{R^{J'}} X)`, and both factors are handled by `ClassicalRJR` and the
  induction hypothesis; classical Bott–Samelson bimodules are closed under `⊗_R`.

For `J = K = ∅`, `R ⊗_R BS(e) ⊗_R R ≅ BS(e)`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory GrBimod Vmn

universe u

variable (k : Type u) [CommRing k] (m : ℕ)

/-- The statement proved in `Soergel/ClassicalRJR.lean` (`RJR_isGradedSummand_classical`): for
every set `J` of simple reflections, `R ⊗_{R^J} R` is a graded direct summand of a grading shift
of a classical Bott–Samelson bimodule `R ⊗_{R^{s_1}} ⋯ ⊗_{R^{s_r}} R`. -/
def ClassicalRJR : Prop :=
  ∀ J : Set (Fin (m - 1)), ∃ (w : List (Fin (m - 1))) (t : ℤ),
    IsGradedSummand (stepBimod k m ∅ J ≫ stepBimod k m J ∅) ((classicalBSList k m w).shift t)

variable {k m} [IsDomain k]

/-- **Induction of Lemma 7.4.** For every singular expression `e : J → K`,
`R ⊗_{R^J} BS(e) ⊗_{R^K} R` is a graded summand of a shifted classical Bott–Samelson bimodule. -/
theorem stepBS_isGradedSummand_classical (hRJR : ClassicalRJR k m) :
    {J K : Set (Fin (m - 1))} → (e : SingExpr m J K) →
      ∃ (w : List (Fin (m - 1))) (t : ℤ),
        IsGradedSummand (stepBimod k m ∅ J ≫ (BS k e ≫ stepBimod k m K ∅))
          ((classicalBSList k m w).shift t)
  | _, _, .nil J => by
    obtain ⟨w, t, h⟩ := hRJR J
    exact ⟨w, t, h.iso_left (whiskerLeftIso _ (λ_ _).symm)
      (GrAlg.whiskerLeft_isHomogeneous _ (GrAlg.leftUnitor_inv_isHomogeneous _))⟩
  | _, K, .cons (J := J) (J' := J') hJJ' e => by
    obtain ⟨w, t, ih⟩ := stepBS_isGradedSummand_classical hRJR e
    set Y := BS k e ≫ stepBimod k m K ∅
    -- `R ⊗_{R^J} (R^{J∩J'} ⊗_{R^{J'}} BS(e)) ⊗_{R^K} R ≅ R ⊗_{R^J} (R^{J∩J'} ⊗_{R^{J'}} Y)`
    have h0 : IsGradedSummand (stepBimod k m ∅ J ≫ (BS k (.cons hJJ' e) ≫ stepBimod k m K ∅))
        (stepBimod k m ∅ J ≫ (stepBimod k m J J' ≫ Y)) :=
      IsGradedSummand.of_iso (whiskerLeftIso _ (α_ _ _ _))
        (GrAlg.whiskerLeft_isHomogeneous _ (GrAlg.associator_hom_isHomogeneous _ _ _))
    have hsub : J ⊆ J' ∨ J' ⊆ J := by
      obtain ⟨s, ⟨-, h⟩ | ⟨-, h⟩⟩ := hJJ'.cases
      · exact Or.inl (h ▸ Set.subset_insert s J)
      · exact Or.inr (h ▸ Set.subset_insert s J')
    rcases hsub with hsub | hsub
    · -- upward step: `R ⊗_{R^J} R^J ≅ R` as `(R, R^{J'})`-bimodules
      exact ⟨w, t, h0.trans (ih.iso_left
        ((whiskerRightIso (stepBimodCompIsoRight hsub (by simp)) Y).symm ≪≫ α_ _ _ _)
        (Iso.trans_hom_isHomogeneous₀
          (Iso.symm_hom_isHomogeneous₀ (GrAlg.whiskerRight_isHomogeneous
            (stepBimodCompIsoRight_hom_isHomogeneous hsub _) Y))
          (GrAlg.associator_hom_isHomogeneous _ _ _)))⟩
    · -- downward step: `R^{J'}` is a summand of `R ⊗_R R`
      obtain ⟨w₀, t₀, h₀⟩ := hRJR J
      have hY : IsGradedSummand Y (stepBimod k m J' ∅ ≫ (stepBimod k m ∅ J' ≫ Y)) :=
        isGradedSummand_stepBimod_comp Y
      have h1 := ((IsGradedSummand.refl (stepBimod k m ∅ J)).tensor
        ((IsGradedSummand.refl (stepBimod k m J J')).tensor hY))
      set Z := stepBimod k m ∅ J' ≫ Y
      -- `R ⊗_{R^J} (R^{J'} ⊗_{R^{J'}} (R ⊗_R Z)) ≅ (R ⊗_{R^J} R) ⊗_R Z`
      have h2 : IsGradedSummand
          (stepBimod k m ∅ J ≫ (stepBimod k m J J' ≫ (stepBimod k m J' ∅ ≫ Z)))
          ((stepBimod k m ∅ J ≫ stepBimod k m J ∅) ≫ Z) :=
        IsGradedSummand.of_iso
          (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
              whiskerRightIso (stepBimodCompIsoLeft hsub (by simp)) Z) ≪≫ (α_ _ _ _).symm)
          (Iso.trans_hom_isHomogeneous₀
            (GrAlg.whiskerLeft_isHomogeneous _ (Iso.trans_hom_isHomogeneous₀
              (GrAlg.associator_inv_isHomogeneous _ _ _)
              (GrAlg.whiskerRight_isHomogeneous
                (stepBimodCompIsoLeft_hom_isHomogeneous hsub _) Z)))
            (GrAlg.associator_inv_isHomogeneous _ _ _))
      exact ⟨w₀ ++ w, t₀ + t, (h0.trans h1).trans (h2.trans
        (isGradedSummand_classical_tensor h₀ ih))⟩

/-- Every singular Bott–Samelson bimodule `BS(e)`, `e : ∅ → ∅`, is a graded summand of a grading
shift of a classical Bott–Samelson bimodule. -/
theorem BS_isGradedSummand_classical (hRJR : ClassicalRJR k m) (e : SingExpr m ∅ ∅) :
    ∃ (w : List (Fin (m - 1))) (t : ℤ),
      IsGradedSummand (BS k e) ((classicalBSList k m w).shift t) := by
  obtain ⟨w, t, h⟩ := stepBS_isGradedSummand_classical hRJR e
  refine ⟨w, t, h.iso_left ?_ ?_⟩
  · exact whiskerLeftIso _ (whiskerLeftIso _ (stepBimodSelfIso ∅) ≪≫ ρ_ _) ≪≫
      whiskerRightIso (stepBimodSelfIso ∅) _ ≪≫ λ_ _
  · exact Iso.trans_hom_isHomogeneous₀
      (GrAlg.whiskerLeft_isHomogeneous _ (Iso.trans_hom_isHomogeneous₀
        (GrAlg.whiskerLeft_isHomogeneous _ (stepBimodSelfIso_hom_isHomogeneous ∅))
        (GrAlg.rightUnitor_hom_isHomogeneous _)))
      (Iso.trans_hom_isHomogeneous₀
        (GrAlg.whiskerRight_isHomogeneous (stepBimodSelfIso_hom_isHomogeneous ∅) _)
        (GrAlg.leftUnitor_hom_isHomogeneous _))

/-- Objects of `^∅𝓑^∅` are (ordinary) Soergel bimodules, given `ClassicalRJR`. -/
theorem IsSingSoergel.isSoergel (hRJR : ClassicalRJR k m) {M : RR k m ⟶ RR k m}
    (hM : IsSingSoergel k m ∅ ∅ M) : IsSoergel k m M := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := hM
  choose w s hw using fun j => (hX j).elim fun ej hej =>
    hej ▸ BS_isGradedSummand_classical hRJR ej
  have hS : IsGradedSummand (GrBimod.directSum fun j => (N j).shift (t j))
      (classicalSum k m w (fun j => t j + s j)) :=
    IsGradedSummand.directSum fun j =>
      (((hN j).trans (hw j)).shift (t j)).iso_right (shiftAddIso _ _ _)
        (shiftAddIso_hom_isHomogeneous _ _ _)
  exact ⟨ι, inferInstance, inferInstance, w, fun j => t j + s j,
    (IsGradedSummand.of_iso e he).trans hS⟩

/-- **`^∅𝓑^∅` is the ordinary category of Soergel bimodules** (`k` a field), given
`ClassicalRJR`. -/
theorem isSoergel_iff_isSingSoergel_of {k : Type u} [Field k] (hRJR : ClassicalRJR k m)
    (M : RR k m ⟶ RR k m) : IsSoergel k m M ↔ IsSingSoergel k m ∅ ∅ M :=
  ⟨IsSoergel.isSingSoergel, IsSingSoergel.isSoergel hRJR⟩

end CatSW
