/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Obj

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence, part 2: the bimodule maps realizing a formal
2-morphism

For a formal 2-morphism `p : W 1_λ ⇒ W' 1_λ` of `𝒜_{n+1}` (`TwoKM.Pre`, Definition 4.1) and a
weight `λ = ofComp μ` in the support, `TwoKM.interp` (for the 2-representation `DKL` of
Theorem 5.2 on `𝒱_{m,n}`, `theorem_5_2`) gives a family of morphisms `W(M) ⟶ W'(M)`,
`M ∈ 𝒱_λ`.  By Theorem 6.9's machinery (`realizes_of_diag`, T2b) this family is
`M ↦ H ⊗_{R^{L(μ)}} 1_{M_μ}` (`real H M`) for a bimodule map
`H = Hof p μ : 𝕍(W) 1_μ ⟶ 𝕍(W') 1_μ` of `(AA, R^{L(μ)})`-bimodules, and `H` is unique
(`real_Rmu_injective`: evaluation at `R_μ` is injective).

* `Hof p μ` (`0` if `ofComp μ ≠ λ`), `Hofo p o` (its extension to `o : Option`);
* `Hof_congr` : `Hof` respects the relations `TwoKM.Rel` (because `TwoKM.interp` does, i.e.
  because `DKL` satisfies the relations of Definition 4.2, `theorem_5_2`);
* the values of `Hof` on the structural constructors of `TwoKM.Pre` (`Hof_id`, `Hof_vcomp`,
  whiskerings, associators, unitors, linear operations).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "τ₀" => τKL k n m

variable (k n) in
/-- Formal 2-morphisms of `𝒜_{n+1}` (with the weights of `𝒱_{m,n}`). -/
abbrev PreV (a : Wt n) (W W' : Word (Fin n)) :=
  TwoKM.Pre k Vmn.α Vmn.pairing a W W'

/-- The family of morphisms of `𝒱_{m,n}` attached to a formal 2-morphism (`TwoKM.interp` for the
2-representation `DKL` of Theorem 5.2). -/
noncomputable abbrev fam {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') :
    WtFamily (D τ₀) a W W' :=
  TwoKM.interp (theorem_5_2 k n m) p

/-- `H` realizes the family of `p` on the objects of weight `ofComp μ`. -/
def Rz {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (μ : WeakComp n m)
    (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ) : Prop :=
  ∀ (M : Vcat k n m) (hM : (D τ₀).wt a M), cj τ₀ (fam p M hM) = real H M.obj

lemma exists_rz {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (μ : WeakComp n m)
    (e : ofComp μ = a) : ∃ H, Rz p μ H := by
  have hd := Diag.mono (Z' := Zsys τ₀) (fun _ => Set.empty_subset _)
    (TwoKM.interp_diag (theorem_5_2 k n m) p)
  obtain ⟨H, -, hr⟩ := realizes_of_diag hd μ e
  exact ⟨H, hr⟩

/-- The unique bimodule map `𝕍(W) 1_μ ⟶ 𝕍(W') 1_μ` realizing the formal 2-morphism `p` on the
objects of weight `ofComp μ` (`0` if `ofComp μ` is not the weight of `p`). -/
noncomputable def Hof {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (μ : WeakComp n m) :
    wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ :=
  if e : ofComp μ = a then Classical.choose (exists_rz p μ e) else 0

lemma Hof_spec {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (μ : WeakComp n m)
    (e : ofComp μ = a) : Rz p μ (Hof p μ) := by
  unfold Hof; rw [dite_eq_left e]; exact Classical.choose_spec (exists_rz p μ e)

lemma Hof_of_ne {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (μ : WeakComp n m)
    (e : ofComp μ ≠ a) : Hof p μ = 0 := by
  unfold Hof; rw [dite_eq_right e]

lemma wt_RV' {a : Wt n} {μ : WeakComp n m} (e : ofComp μ = a) : (D τ₀).wt a (RV k μ) :=
  e ▸ wt_RV μ

/-- Uniqueness: `Hof p μ` is the only bimodule map whose evaluation at `R_μ` is the family of
`p` at `R_μ`. -/
lemma Hof_eq {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (μ : WeakComp n m)
    (e : ofComp μ = a) (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ)
    (h : real H ((RV k μ).obj) = cj τ₀ (fam p (RV k μ) (wt_RV' e))) : Hof p μ = H :=
  real_Rmu_injective (by rw [h]; exact (Hof_spec p μ e (RV k μ) (wt_RV' e)).symm)

/-- **`Hof` respects the relations of Definition 4.1** (because the 2-representation `DKL`
satisfies them, `TwoKM.interp_congr`). -/
lemma Hof_congr {a : Wt n} {W W' : Word (Fin n)} {p q : PreV k n a W W'}
    (r : TwoKM.Rel k Vmn.α Vmn.pairing p q) (μ : WeakComp n m) : Hof p μ = Hof q μ := by
  by_cases e : ofComp μ = a
  · refine Hof_eq p μ e _ ?_
    rw [← Hof_spec q μ e (RV k μ) (wt_RV' e)]
    simp only [fam, TwoKM.interp_congr (theorem_5_2 k n m) r]
  · rw [Hof_of_ne p μ e, Hof_of_ne q μ e]

variable (k) in
/-- `Hof`, extended to `o : Option (WeakComp n m)` (`0` for the zero object). -/
noncomputable def Hofo {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') :
    (o : Option (WeakComp n m)) → (wordB k m W ≫ Pwo k o ⟶ wordB k m W' ≫ Pwo k o)
  | some μ => Hof p μ
  | none => 0

lemma Hofo_congr {a : Wt n} {W W' : Word (Fin n)} {p q : PreV k n a W W'}
    (r : TwoKM.Rel k Vmn.α Vmn.pairing p q) (o : Option (WeakComp n m)) :
    Hofo k p o = Hofo k q o := by
  cases o with
  | none => rfl
  | some μ => exact Hof_congr r μ

/-! ### Values on the structural constructors -/

section Structural

variable {a : Wt n}

omit [IsDomain k] in
lemma wl_zero {A B C : GrAlg k} (f : A ⟶ B) {g h : B ⟶ C} : f ◁ (0 : g ⟶ h) = 0 :=
  GrBimod.whiskerLeft_zero f

omit [IsDomain k] in
lemma zero_wr {A B C : GrAlg k} {f g : A ⟶ B} (h : B ⟶ C) : (0 : f ⟶ g) ▷ h = 0 :=
  GrBimod.whiskerRight_zero _

lemma real_gcell_Rmu {W W' : Word (Fin n)} (c : wordB k m W ⟶ wordB k m W') (μ : WeakComp n m) :
    real (gcell c μ) ((RV k μ).obj) = c ▷ (RV k μ).obj :=
  real_whiskerRight_of_isZero _ _ (isZero_of_wt (wt_RV (k := k) μ))

lemma Hof_id (W : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.id a W : PreV k n a W W) μ = 𝟙 _ := by
  refine Hof_eq _ μ e _ ?_
  simp only [fam, TwoKM.interp_id]
  exact (real_id_wt (wt_RV μ)).trans (cj_id W _).symm

lemma Hof_vcomp {W₁ W₂ W₃ : Word (Fin n)} (p : PreV k n a W₁ W₂) (q : PreV k n a W₂ W₃)
    (μ : WeakComp n m) : Hof (p.vcomp q) μ = Hof p μ ≫ Hof q μ := by
  by_cases e : ofComp μ = a
  · refine Hof_eq _ μ e _ ?_
    rw [real_comp, ← Hof_spec p μ e (RV k μ) (wt_RV' e), ← Hof_spec q μ e (RV k μ) (wt_RV' e)]
    simp only [fam, TwoKM.interp_vcomp]
    exact (cj_comp _ _).symm
  · rw [Hof_of_ne _ μ e, Hof_of_ne p μ e, zero_comp]

lemma Hof_zero (W W' : Word (Fin n)) (μ : WeakComp n m) :
    Hof (TwoKM.Pre.zero a W W' : PreV k n a W W') μ = 0 := by
  by_cases e : ofComp μ = a
  · refine Hof_eq _ μ e _ ?_
    simp only [fam, TwoKM.interp_zero]
    rw [real_zero, cj_zero]
  · exact Hof_of_ne _ μ e

lemma Hof_add {W W' : Word (Fin n)} (p q : PreV k n a W W') (μ : WeakComp n m) :
    Hof (p.add q) μ = Hof p μ + Hof q μ := by
  by_cases e : ofComp μ = a
  · refine Hof_eq _ μ e _ ?_
    rw [real_add, ← Hof_spec p μ e (RV k μ) (wt_RV' e), ← Hof_spec q μ e (RV k μ) (wt_RV' e)]
    simp only [fam, TwoKM.interp_add]
    exact (cj_add _ _).symm
  · rw [Hof_of_ne _ μ e, Hof_of_ne p μ e, Hof_of_ne q μ e, add_zero]

lemma Hof_smul {W W' : Word (Fin n)} (c : k) (p : PreV k n a W W') (μ : WeakComp n m) :
    Hof (p.smul c) μ = c • Hof p μ := by
  by_cases e : ofComp μ = a
  · refine Hof_eq _ μ e _ ?_
    rw [real_smul, ← Hof_spec p μ e (RV k μ) (wt_RV' e)]
    simp only [fam, TwoKM.interp_smul]
    exact (cj_smul _ _).symm
  · rw [Hof_of_ne _ μ e, Hof_of_ne p μ e, smul_zero]

lemma Hof_whiskerRight {W W' : Word (Fin n)} (U : Word (Fin n)) (p : PreV k n a W W')
    (μ : WeakComp n m) :
    Hof (TwoKM.Pre.whiskerRight U p) μ =
      (α_ (wordB k m U) (wordB k m W) (Pw k μ)).hom ≫ wordB k m U ◁ Hof p μ ≫
        (α_ (wordB k m U) (wordB k m W') (Pw k μ)).inv := by
  by_cases e : ofComp μ = a
  · refine Hof_eq _ μ e _ ?_
    refine (real_whiskerLeft (wordB k m U) (Hof p μ) ((RV k μ).obj)).trans ?_
    rw [← Hof_spec p μ e (RV k μ) (wt_RV' e)]
    simp only [fam, TwoKM.interp_whiskerRight]
    rw [cj_whiskerLeft]
  · rw [Hof_of_ne _ μ e, Hof_of_ne p μ e, wl_zero, zero_comp, comp_zero]; rfl

lemma Hof_whiskerLeft {b : Wt n} {W W' : Word (Fin n)} (U : Word (Fin n))
    (hU : a + U.shift Vmn.α = b) (p : PreV k n b W W') (μ ν : WeakComp n m) (e : ofComp μ = a)
    (e' : ofComp ν = b) :
    Hof (TwoKM.Pre.whiskerLeft U hU p) μ =
      (α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ real (Hof p ν) (wordB k m U ≫ Pw k μ) ≫
        (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv := by
  refine Hof_eq _ μ e _ ?_
  have hM := wt_RV' (k := k) e
  have hUM : (D τ₀).wt b ((U.functor (D τ₀)).obj (RV k μ)) :=
    hU ▸ TwoKM.wt_shift (theorem_5_2 k n m) U hM
  change _ = cj (W := .comp W U) (W' := .comp W' U) (M := RV k μ) τ₀
    (fam p ((U.functor (D τ₀)).obj (RV k μ)) hUM)
  refine Eq.trans ?_ (cj_whiskerRight U _).symm
  have key : wordB k m W ◁ (ω τ₀ U (RV k μ)).inv ≫
      real (Hof p ν) ((U.functor (D τ₀)).obj (RV k μ)).obj ≫
        wordB k m W' ◁ (ω τ₀ U (RV k μ)).hom = real (Hof p ν) (wordB k m U ≫ (RV k μ).obj) := by
    rw [← Category.assoc, ← real_naturality, Category.assoc, ← Bicategory.whiskerLeft_comp,
      Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id]
  rw [Hof_spec p ν e' _ hUM]
  refine (real_real (Hof p ν) (wordB k m U) μ ((RV k μ).obj) (pπ_pι_of_wt (wt_RV μ))).trans ?_
  rw [← key]
  simp only [Category.assoc]

lemma Hof_assoc (f g h : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.assoc a f g h : PreV k n a _ _) μ =
      gcell (W := .comp h (.comp g f)) (W' := .comp (.comp h g) f)
        (α_ (wordB k m h) (wordB k m g) (wordB k m f)).inv μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp h (.comp g f)) (W' := .comp (.comp h g) f) _ μ).trans ?_
  exact (cj_assoc_inv h g f (RV k μ)).symm

lemma Hof_assocInv (f g h : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.assocInv a f g h : PreV k n a _ _) μ =
      gcell (W := .comp (.comp h g) f) (W' := .comp h (.comp g f))
        (α_ (wordB k m h) (wordB k m g) (wordB k m f)).hom μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp (.comp h g) f) (W' := .comp h (.comp g f)) _ μ).trans ?_
  exact (cj_assoc_hom h g f (RV k μ)).symm

lemma Hof_leftUnitor (f : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.leftUnitor a f : PreV k n a _ _) μ =
      gcell (W := .comp f .one) (W' := f) (ρ_ (wordB k m f)).hom μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp f .one) (W' := f) _ μ).trans ?_
  exact (cj_rightUnit_hom f (RV k μ)).symm

lemma Hof_leftUnitorInv (f : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.leftUnitorInv a f : PreV k n a _ _) μ =
      gcell (W := f) (W' := .comp f .one) (ρ_ (wordB k m f)).inv μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := f) (W' := .comp f .one) _ μ).trans ?_
  exact (cj_rightUnit_inv f (RV k μ)).symm

lemma Hof_rightUnitor (f : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.rightUnitor a f : PreV k n a _ _) μ =
      gcell (W := .comp .one f) (W' := f) (λ_ (wordB k m f)).hom μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp .one f) (W' := f) _ μ).trans ?_
  exact (cj_leftUnit_hom f (RV k μ)).symm

lemma Hof_rightUnitorInv (f : Word (Fin n)) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (TwoKM.Pre.rightUnitorInv a f : PreV k n a _ _) μ =
      gcell (W := f) (W' := .comp .one f) (λ_ (wordB k m f)).inv μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := f) (W' := .comp .one f) _ μ).trans ?_
  exact (cj_leftUnit_inv f (RV k μ)).symm

end Structural

/-! ### Realization through an arbitrary decomposition -/

omit [IsDomain k] in
lemma real_via {B : GrAlg k} {S S' : AA k n m ⟶ AA k n m} {ν : WeakComp n m}
    (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) {X : AA k n m ⟶ B} {P : Rinv k m (L ν) ⟶ B}
    (e : X ≅ Pw k ν ≫ P) :
    real H X = S ◁ e.hom ≫ (α_ S (Pw k ν) P).inv ≫ H ▷ P ≫ (α_ S' (Pw k ν) P).hom ≫
      S' ◁ e.inv := by
  have h1 := real_naturality H e.hom
  have h2 : real H X = S ◁ e.hom ≫ real H (Pw k ν ≫ P) ≫ S' ◁ e.inv := by
    rw [← reassoc_of% h1, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  rw [h2, real_tensor, real_Pw]
  simp only [Category.assoc]

omit [IsDomain k] in
/-- A bimodule map between bimodules concentrated in different weights vanishes. -/
lemma hom_eq_zero_of_conc {B : GrAlg k} {X Y : AA k n m ⟶ B} {o o' : Option (WeakComp n m)}
    (hX : ConcO X o) (hY : ConcO Y o') (hne : o ≠ o' ∨ o = none) (f : X ⟶ Y) : f = 0 := by
  cases o with
  | none => exact (ConcO.isZero hX).eq_of_src _ _
  | some ν =>
    have hne' : some ν ≠ o' := by
      rcases hne with h | h
      · exact h
      · exact absurd h (Option.some_ne_none ν)
    have h1 := pπ_pι_of_isZero X ν hX.concAt
    have h2 := pι_naturality f ν
    have hz : pieceMap f ν = 0 := (hY ν hne').eq_of_tgt _ _
    rw [hz] at h2
    calc f = (pπ X ν ≫ pι X ν) ≫ f := by rw [h1, Category.id_comp]
      _ = 0 := by
        rw [Category.assoc, h2]
        change pπ X ν ≫ GrBimod.whiskerLeft _ 0 ≫ _ = 0
        rw [GrBimod.whiskerLeft_zero, zero_comp, comp_zero]

end Thm52

end CatSW
