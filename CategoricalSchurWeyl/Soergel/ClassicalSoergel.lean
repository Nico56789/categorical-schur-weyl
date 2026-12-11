/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BottSamelson
public import CategoricalSchurWeyl.Decat.KSSummand

/-!
# The ordinary category of Soergel bimodules of `S_m`

The paper (Section 3.2, `\label{sec:singSoergel}`, paper/main.tex l. 749) defines the singular
Soergel categories `^J𝓑^K` and states: "By [W] (and the proof of Lemma 7.4 over any field),
`^∅𝓑^∅` is the usual category of Soergel bimodules".  The project defines `𝓑_m` as `^∅𝓑^∅`
(`Pℬ k m`, `Vmn.Bcat k m`).  In this file we define the *usual* category of Soergel bimodules,
without any reference to singular expressions, following Soergel and Elias–Williamson
("Introduction to Soergel bimodules", Def. 5.13 / §4.4; paper main.tex l. 746 for the
Bott–Samelson bimodules):

> the full subcategory of graded `(R, R)`-bimodules (`R = k[x_1, …, x_m]`) whose objects are the
> graded direct summands of finite direct sums of grading shifts of Bott–Samelson bimodules
> `BS(s_1, …, s_r) = R ⊗_{R^{s_1}} R ⊗_{R^{s_2}} ⋯ ⊗_{R^{s_r}} R`.

Morphisms are bimodule maps of all degrees (as for `^J𝓑^K` in the paper); "graded direct summand"
means a retract with degree-`0` inclusion and projection (`GrBimod.IsGradedSummand`).

## Main declarations

* `classicalSum k m w t = ⨁_j BS(w_j){t_j}`;
* `IsSoergel k m : ObjectProperty (RR k m ⟶ RR k m)` and `SoergelCat k m`, the ordinary
  category of Soergel bimodules (morphisms of all degrees); it is a monoidal subcategory
  (`instance : (IsSoergel k m).IsMonoidal`), proved directly from the definition;
* `classicalBSListAppendIso : BS(w ++ w') ≅ BS(w) ⊗_R BS(w')` (degree `0`);
* `IsSoergel.isSingSoergel` (`k` a field): every Soergel bimodule is an object of `^∅𝓑^∅`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory GrBimod

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Concatenation of classical Bott–Samelson bimodules -/

section Append

variable (m) in
lemma classicalExpr_append (w w' : List (Fin (m - 1))) :
    classicalExpr m (w ++ w') = (classicalExpr m w).append (classicalExpr m w') := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [classicalExpr, ih]

/-- A degree-`0` "isomorphism" given by an equality of bimodules. -/
lemma eqToIso_hom_isHomogeneous₀ {A B : GrAlg k} {M N : GrBimod A B} (h : M = N) :
    (eqToIso h).hom.IsHomogeneous 0 := by
  subst h
  exact Hom.isHomogeneous_id M

variable (k m) in
/-- `BS(w ++ w') ≅ BS(w) ⊗_R BS(w')` for classical Bott–Samelson bimodules. -/
noncomputable def classicalBSListAppendIso (w w' : List (Fin (m - 1))) :
    classicalBSList k m (w ++ w') ≅ classicalBSList k m w ≫ classicalBSList k m w' :=
  (classicalExprIso (w ++ w')).symm ≪≫
    eqToIso (congrArg (BS k) (classicalExpr_append m w w')) ≪≫
    BSAppendIso _ _ ≪≫ GrBimod.tensorIso (classicalExprIso w) (classicalExprIso w')

lemma classicalBSListAppendIso_hom_isHomogeneous (w w' : List (Fin (m - 1))) :
    (classicalBSListAppendIso k m w w').hom.IsHomogeneous 0 :=
  Iso.trans_hom_isHomogeneous₀
    (Iso.symm_hom_isHomogeneous₀ (classicalExprIso_hom_isHomogeneous _))
    (Iso.trans_hom_isHomogeneous₀ (eqToIso_hom_isHomogeneous₀ _)
      (Iso.trans_hom_isHomogeneous₀ (BSAppendIso_hom_isHomogeneous _ _)
        (tensorIso_hom_isHomogeneous (classicalExprIso_hom_isHomogeneous _)
          (classicalExprIso_hom_isHomogeneous _))))

/-- If `A` is a graded summand of `BS(w){t}` and `B` of `BS(w'){t'}`, then `A ⊗_R B` is a graded
summand of `BS(w ++ w'){t + t'}`. -/
lemma isGradedSummand_classical_tensor {A B : RR k m ⟶ RR k m} {w w' : List (Fin (m - 1))}
    {t t' : ℤ} (hA : IsGradedSummand A ((classicalBSList k m w).shift t))
    (hB : IsGradedSummand B ((classicalBSList k m w').shift t')) :
    IsGradedSummand (A ≫ B) ((classicalBSList k m (w ++ w')).shift (t + t')) :=
  (hA.tensor hB).iso_right
    (tensorShiftShiftIso _ _ t t' ≪≫ shiftIsoMap (classicalBSListAppendIso k m w w').symm _)
    (Iso.trans_hom_isHomogeneous₀ (tensorShiftShiftIso_hom_isHomogeneous _ _ _ _)
      (shiftIsoMap_hom_isHomogeneous
        (Iso.symm_hom_isHomogeneous₀ (classicalBSListAppendIso_hom_isHomogeneous w w')) _))

end Append

/-! ### The ordinary category of Soergel bimodules -/

variable (k m) in
/-- The finite direct sum `⨁_{j ∈ ι} BS(w_j){t_j}` of grading shifts of classical Bott–Samelson
bimodules `BS(w_j) = R ⊗_{R^{s_1}} ⋯ ⊗_{R^{s_r}} R` (`w_j = s_1 ⋯ s_r`). -/
noncomputable abbrev classicalSum {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → List (Fin (m - 1))) (t : ι → ℤ) : RR k m ⟶ RR k m :=
  GrBimod.directSum fun j => (classicalBSList k m (w j)).shift (t j)

variable (k m) in
/-- **Soergel bimodules** (ordinary, non-singular; Soergel, Elias–Williamson): a graded
`(R, R)`-bimodule is a Soergel bimodule if it is a graded direct summand of a finite direct sum of
grading shifts of Bott–Samelson bimodules `R ⊗_{R^{s_1}} R ⊗ ⋯ ⊗_{R^{s_r}} R`. -/
def IsSoergel : ObjectProperty (RR k m ⟶ RR k m) := fun M =>
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → List (Fin (m - 1))) (t : ι → ℤ),
    IsGradedSummand M (classicalSum k m w t)

variable (k m) in
/-- The ordinary category of Soergel bimodules of `S_m` over `k`: a full subcategory of graded
`(R, R)`-bimodules (bimodule maps of all degrees). -/
abbrev SoergelCat : Type (u + 1) := (IsSoergel k m).FullSubcategory

namespace IsSoergel

variable {M N : RR k m ⟶ RR k m}

/-- Closure under graded direct summands (immediate from the definition). -/
lemma of_isGradedSummand (hM : IsSoergel k m M) (h : IsGradedSummand N M) :
    IsSoergel k m N := by
  obtain ⟨ι, _, _, w, t, hM⟩ := hM
  exact ⟨ι, _, _, w, t, h.trans hM⟩

/-- Closure under degree-`0` isomorphisms. -/
lemma of_iso (hM : IsSoergel k m M) (e : N ≅ M) (he : e.hom.IsHomogeneous 0) :
    IsSoergel k m N :=
  hM.of_isGradedSummand (IsGradedSummand.of_iso e he)

/-- Finite direct sums of shifts of classical Bott–Samelson bimodules are Soergel bimodules. -/
lemma of_classicalSum {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → List (Fin (m - 1)))
    (t : ι → ℤ) : IsSoergel k m (classicalSum k m w t) :=
  ⟨ι, _, _, w, t, IsGradedSummand.refl _⟩

/-- A graded summand of a single shifted classical Bott–Samelson bimodule is Soergel. -/
lemma of_isGradedSummand_shift {w : List (Fin (m - 1))} {t : ℤ}
    (h : IsGradedSummand M ((classicalBSList k m w).shift t)) : IsSoergel k m M :=
  (IsSoergel.of_classicalSum (k := k) (fun _ : Unit => w) (fun _ => t)).of_isGradedSummand
    (h.iso_right (directSumUniqueIso (fun _ : Unit => (classicalBSList k m w).shift t)).symm
      (Iso.symm_hom_isHomogeneous₀ (directSumUniqueIso_hom_isHomogeneous _)))

/-- Classical Bott–Samelson bimodules are Soergel bimodules. -/
lemma of_classicalBSList (w : List (Fin (m - 1))) : IsSoergel k m (classicalBSList k m w) :=
  of_isGradedSummand_shift (t := 0)
    (IsGradedSummand.of_iso (classicalBSList k m w).shiftZeroIso.symm
      (Iso.symm_hom_isHomogeneous₀ (shiftZeroIso_hom_isHomogeneous _)))

/-- The unit `R` is a Soergel bimodule (`BS(∅)`). -/
lemma id : IsSoergel k m (𝟙 (RR k m)) := of_classicalBSList []

/-- Closure under tensor products `⊗_R`. -/
lemma comp (hM : IsSoergel k m M) (hN : IsSoergel k m N) : IsSoergel k m (M ≫ N) := by
  obtain ⟨ι, _, _, w, t, hM⟩ := hM
  obtain ⟨κ, _, _, w', t', hN⟩ := hN
  refine ⟨ι × κ, inferInstance, inferInstance, fun q => w q.1 ++ w' q.2, fun q => t q.1 + t' q.2,
    (hM.tensor hN).iso_right
      (tensorDirectSumLeftIso _ _ ≪≫ directSumIso (fun j => tensorDirectSumRightIso _ _) ≪≫
        directSumIso (fun j => directSumIso (fun l =>
          tensorShiftShiftIso _ _ (t j) (t' l) ≪≫
            shiftIsoMap (classicalBSListAppendIso k m (w j) (w' l)).symm _)) ≪≫
        directSumProdIso (fun j l => (classicalBSList k m (w j ++ w' l)).shift (t j + t' l)))
      ?_⟩
  refine Iso.trans_hom_isHomogeneous₀ (tensorDirectSumLeftIso_hom_isHomogeneous _ _)
    (Iso.trans_hom_isHomogeneous₀
      (directSumIso_hom_isHomogeneous _ fun j => tensorDirectSumRightIso_hom_isHomogeneous _ _)
    (Iso.trans_hom_isHomogeneous₀
      (directSumIso_hom_isHomogeneous _ fun j => directSumIso_hom_isHomogeneous _ fun l =>
        Iso.trans_hom_isHomogeneous₀ (tensorShiftShiftIso_hom_isHomogeneous _ _ _ _)
          (shiftIsoMap_hom_isHomogeneous (Iso.symm_hom_isHomogeneous₀
            (classicalBSListAppendIso_hom_isHomogeneous _ _)) _))
      (directSumProdIso_hom_isHomogeneous _)))

end IsSoergel

/-- The ordinary Soergel bimodules form a monoidal subcategory (`⊗ = ⊗_R`, unit `R`). -/
instance instIsMonoidalIsSoergel : (IsSoergel k m).IsMonoidal where
  prop_unit := IsSoergel.id
  prop_tensor _ _ h₁ h₂ := IsSoergel.comp h₁ h₂

/-! ### Ordinary Soergel bimodules are singular Soergel bimodules -/

/-- Classical Bott–Samelson bimodules lie in `^∅𝓑^∅` (Remark 3.1: `classicalExprIso`). -/
lemma isSingSoergel_classicalBSList (w : List (Fin (m - 1))) :
    IsSingSoergel k m ∅ ∅ (classicalBSList k m w) :=
  IsSingSoergel.of_iso (IsSingSoergel.of_BS (classicalExpr m w)) (classicalExprIso w).symm
    (Iso.symm_hom_isHomogeneous₀ (classicalExprIso_hom_isHomogeneous w))

/-- **Soergel bimodules are objects of `^∅𝓑^∅`** (`k` a field).  Finite sums of shifts of
classical Bott–Samelson bimodules are singular Soergel bimodules, and over a field `^∅𝓑^∅` is
closed under graded direct summands (`IsSingSoergel.of_isGradedSummand'`, Krull–Schmidt). -/
theorem IsSoergel.isSingSoergel {k : Type u} [Field k] {M : RR k m ⟶ RR k m}
    (hM : IsSoergel k m M) : IsSingSoergel k m ∅ ∅ M := by
  obtain ⟨ι, _, _, w, t, hM⟩ := hM
  exact IsSingSoergel.of_isGradedSummand'
    (IsSingSoergel.directSum fun j => (isSingSoergel_classicalBSList (w j)).shift (t j)) hM

/-- `IsSoergel ≤ Pℬ` (`k` a field). -/
lemma isSoergel_le_Pℬ {k : Type u} [Field k] : IsSoergel k m ≤ Pℬ k m :=
  fun _ h => h.isSingSoergel

end CatSW
