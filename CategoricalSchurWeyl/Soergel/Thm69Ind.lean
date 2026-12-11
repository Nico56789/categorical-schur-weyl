/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Gen
public import CategoricalSchurWeyl.Soergel.Thm69Dsc

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 6: every diagram family is realized by a `PolyDiag` map

Step 3 of the proof: by induction on `Diag` (the paper's class of diagrams, Definition 4.1, with
central elements `Zsys` = polynomials), every diagram family `a` on the objects of weight
`λ = ofComp μ` of `𝒱_{m,n}` is, up to the canonical isomorphisms `ω`, of the form
`M ↦ H ⊗_{R^{L(μ)}} 1_{M_μ}` (`real H M`) for a bimodule map `H : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` all of whose
weight pieces are in `PolyDiag`.

The inverse constructors (`sigmaInv`, `rhoPosInv(Dot)`, `rhoNegInv(Dot)`) are handled through the
left inverse `Dsc` of the evaluation at `R_μ` (Thm69Dsc.lean): it produces bimodule maps that are
two-sided inverses of the images of `σ_ij`, `ρ_{i,λ}`, and the uniqueness of two-sided inverses
shows that they realize the given inverse families.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "τ₀" => τKL k n m

/-- `a` (a family on the objects of weight `lam`) is realized by bimodule maps in `PolyDiag`. -/
def Realizes (lam : Wt n) (W W' : Word (Fin n)) (a : WtFamily (D τ₀) lam W W') : Prop :=
  ∀ μ : WeakComp n m, ofComp μ = lam → ∃ H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ,
    (∀ μ', PolyDiag k m μ μ' W W' (pieceMap H μ')) ∧
    ∀ (M : Vcat k n m) (h : (D τ₀).wt lam M), cj τ₀ (a M h) = real H M.obj

lemma isZero_of_wt {μ : WeakComp n m} {M : Vcat k n m} (h : (D τ₀).wt (ofComp μ) M) :
    ∀ ρ, ρ ≠ μ → IsZero (piece M.obj ρ) :=
  fun ρ hρ => h ρ (ofComp_injective.ne hρ)

lemma pπ_pι_of_wt {μ : WeakComp n m} {M : Vcat k n m} (h : (D τ₀).wt (ofComp μ) M) :
    pπ M.obj μ ≫ pι M.obj μ = 𝟙 _ :=
  pπ_pι_of_isZero _ μ (isZero_of_wt h)

/-! ### Closure of "all pieces are in `PolyDiag`" -/

section Good

variable {μ : WeakComp n m} {W W' : Word (Fin n)}

lemma good_whiskerLeft (U : Word (Fin n)) (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ)
    (hH : ∀ ν, PolyDiag k m μ ν W W' (pieceMap H ν)) (μ' : WeakComp n m) :
    PolyDiag k m μ μ' (.comp U W) (.comp U W')
      (pieceMap ((α_ (wordB k m U) _ _).hom ≫ wordB k m U ◁ H ≫ (α_ _ _ _).inv) μ') := by
  rw [eq_sum_liftP H]
  rw [whiskerLeft_sum₂, Preadditive.sum_comp, Preadditive.comp_sum, pieceMap_sum]
  exact PolyDiag.sum _ fun ν _ => PolyDiag.whiskerLeft U μ' (hH ν)

lemma good_whiskerRight (U : Word (Fin n)) {ν : WeakComp n m}
    (H : wordB k m W ≫ Pw k ν ⟶ wordB k m W' ≫ Pw k ν)
    (hH : ∀ ρ, PolyDiag k m ν ρ W W' (pieceMap H ρ)) (μ' : WeakComp n m) :
    PolyDiag k m μ μ' (.comp W U) (.comp W' U)
      (pieceMap ((α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ real H (wordB k m U ≫ Pw k μ) ≫
        (α_ _ _ _).inv) μ') := by
  rw [eq_sum_liftP H]
  rw [real_sum, Preadditive.sum_comp, Preadditive.comp_sum, pieceMap_sum]
  exact PolyDiag.sum _ fun ρ _ => PolyDiag.whiskerRight U μ' (hH ρ)

end Good

/-! ### Uniqueness of two-sided inverses (matrix form) -/

section Uniq

variable {C : Type*} [Category C] [Preadditive C]

omit [Preadditive C] in
lemma inv_unique_left {X Y : C} {f : X ⟶ Y} {g g' : Y ⟶ X} (h₁ : f ≫ g = 𝟙 _)
    (h₂ : g' ≫ f = 𝟙 _) : g' = g := by
  rw [← Category.comp_id g', ← h₁, ← Category.assoc, h₂, Category.id_comp]

lemma rhoPos_unique {X Y Z : C} {c : ℕ} (σ : X ⟶ Y) (cap : Fin c → (X ⟶ Z))
    (s₁ s₂ : Y ⟶ X) (γ₁ γ₂ : Fin c → (Z ⟶ X))
    (h₂ : σ ≫ s₂ + ∑ r, cap r ≫ γ₂ r = 𝟙 _)
    (a₁ : s₁ ≫ σ = 𝟙 _) (a₂ : ∀ r, s₁ ≫ cap r = 0) (a₃ : ∀ r, γ₁ r ≫ σ = 0)
    (a₄ : ∀ r r', γ₁ r ≫ cap r' = if r = r' then 𝟙 _ else 0) :
    s₁ = s₂ ∧ ∀ r, γ₁ r = γ₂ r := by
  constructor
  · calc s₁ = s₁ ≫ (σ ≫ s₂ + ∑ r, cap r ≫ γ₂ r) := by rw [h₂, Category.comp_id]
      _ = s₂ := by
        simp only [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, a₁, a₂,
          Category.id_comp, zero_comp, Finset.sum_const_zero, add_zero]
  · intro r
    calc γ₁ r = γ₁ r ≫ (σ ≫ s₂ + ∑ r, cap r ≫ γ₂ r) := by rw [h₂, Category.comp_id]
      _ = γ₂ r := by
        simp only [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, a₃, a₄,
          zero_comp, zero_add]
        rw [Finset.sum_eq_single r (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), zero_comp])
          (by simp), ite_eq_left rfl, Category.id_comp]

lemma rhoNeg_unique {X Y Z : C} {c : ℕ} (σ : X ⟶ Y) (cup : Fin c → (Z ⟶ Y))
    (s₁ s₂ : Y ⟶ X) (δ₁ δ₂ : Fin c → (Y ⟶ Z))
    (h₂ : s₂ ≫ σ + ∑ r, δ₂ r ≫ cup r = 𝟙 _)
    (a₁ : σ ≫ s₁ = 𝟙 _) (a₂ : ∀ r, σ ≫ δ₁ r = 0) (a₃ : ∀ r, cup r ≫ s₁ = 0)
    (a₄ : ∀ r r', cup r ≫ δ₁ r' = if r = r' then 𝟙 _ else 0) :
    s₁ = s₂ ∧ ∀ r, δ₁ r = δ₂ r := by
  constructor
  · calc s₁ = (s₂ ≫ σ + ∑ r, δ₂ r ≫ cup r) ≫ s₁ := by rw [h₂, Category.id_comp]
      _ = s₂ := by
        simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, a₁, a₃,
          Category.comp_id, comp_zero, Finset.sum_const_zero, add_zero]
  · intro r
    calc δ₁ r = (s₂ ≫ σ + ∑ r, δ₂ r ≫ cup r) ≫ δ₁ r := by rw [h₂, Category.id_comp]
      _ = δ₂ r := by
        simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, a₂, a₄,
          comp_zero, zero_add]
        rw [Finset.sum_eq_single r (fun b _ hb => by rw [ite_eq_right hb, comp_zero])
          (by simp), ite_eq_left rfl, Category.comp_id]

end Uniq

/-! ### The inverses of `σ_ij` -/

section Inverses

variable {μ : WeakComp n m}

variable (k) in
/-- `R_μ` as an object of `𝒱_{m,n}`. -/
noncomputable abbrev RV (μ : WeakComp n m) : Vcat k n m := ⟨Rmu k μ, PV_Rmu μ⟩

lemma wt_RV (μ : WeakComp n m) : (D τ₀).wt (ofComp μ) (RV k μ) := wtZ_Rmu μ

lemma real_id_wt {W : Word (Fin n)} {M : Vcat k n m} (h : (D τ₀).wt (ofComp μ) M) :
    real (𝟙 (wordB k m W ≫ Pw k μ)) M.obj = 𝟙 _ :=
  real_id _ (isZero_of_wt h)

/-- If a family `f` is realized by `Hf` and has a two-sided inverse family `g`, then `Hf` has a
two-sided inverse `H` (constructed through `Dsc` at `R_μ`) and `H` realizes `g`. -/
lemma inv_real {W W' : Word (Fin n)} (f : WtFamily (D τ₀) (ofComp μ) W' W)
    (Hf : wordB k m W' ≫ Pw k μ ⟶ wordB k m W ≫ Pw k μ)
    (hf : ∀ M h, cj τ₀ (f M h) = real Hf M.obj) (g : WtFamily (D τ₀) (ofComp μ) W W')
    (h₁ : ∀ M h, f M h ≫ g M h = 𝟙 _) (h₂ : ∀ M h, g M h ≫ f M h = 𝟙 _) :
    ∃ H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ,
      Hf ≫ H = 𝟙 _ ∧ H ≫ Hf = 𝟙 _ ∧ ∀ M h, cj τ₀ (g M h) = real H M.obj := by
  have hR := wt_RV (k := k) μ
  have e1 : Hf ≫ Dsc (cj τ₀ (g (RV k μ) hR)) = 𝟙 _ := by
    rw [← Dsc_real_comp, ← hf _ hR, ← cj_comp, h₁, cj_id, Dsc_id]
  have e2 : Dsc (cj τ₀ (g (RV k μ) hR)) ≫ Hf = 𝟙 _ := by
    rw [← Dsc_comp_real, ← hf _ hR, ← cj_comp, h₂, cj_id, Dsc_id]
  refine ⟨_, e1, e2, fun M h => inv_unique_left (f := cj τ₀ (f M h)) ?_ ?_⟩
  · rw [hf M h, ← real_comp, e1, real_id_wt h]
  · rw [← cj_comp, h₂, cj_id]

lemma sigma_real (i j : Fin n)
    (σ' : WtFamily (D τ₀) (ofComp μ) (.comp (.F i) (.E j)) (.comp (.E j) (.F i)))
    (h₁ : ∀ M h, ((D τ₀).σ i j).app M ≫ σ' M h = 𝟙 _)
    (h₂ : ∀ M h, σ' M h ≫ ((D τ₀).σ i j).app M = 𝟙 _) :
    ∃ H : wordB k m (.comp (.F i) (.E j)) ≫ Pw k μ ⟶ wordB k m (.comp (.E j) (.F i)) ≫ Pw k μ,
      (∀ μ', sigmaV μ μ' i j ≫ pieceMap H μ' = 𝟙 _ ∧ pieceMap H μ' ≫ sigmaV μ μ' i j = 𝟙 _) ∧
      ∀ M h, cj τ₀ (σ' M h) = real H M.obj := by
  obtain ⟨H, e1, e2, hH⟩ := inv_real (W := .comp (.F i) (.E j)) (W' := .comp (.E j) (.F i))
    (fun M _ => ((D τ₀).σ i j).app M)
    (gcell (W := .comp (.E j) (.F i)) (W' := .comp (.F i) (.E j)) (sigmaB k n m i j) μ)
    (fun M h => by rw [cj_σ]; exact (real_whiskerRight_of_isZero _ _ (isZero_of_wt h)).symm)
    σ' h₁ h₂
  refine ⟨H, fun μ' => ⟨?_, ?_⟩, hH⟩
  · exact (pieceMap_comp _ _).symm.trans ((congrArg (fun x => pieceMap x μ') e1).trans
      pieceMap_id)
  · exact (pieceMap_comp _ _).symm.trans ((congrArg (fun x => pieceMap x μ') e2).trans
      pieceMap_id)

omit [IsDomain k] in
lemma real_sum_wt {W W' : Word (Fin n)} {ι : Type*} (t : Finset ι)
    (H : ι → (wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ)) (M : Vcat k n m) :
    real (∑ r ∈ t, H r) M.obj = ∑ r ∈ t, real (H r) M.obj := real_sum _ _ _

set_option maxHeartbeats 1600000 in
lemma rhoPos_real_gen {W0 W1 W2 : Word (Fin n)} {c : ℕ} (σ : WtFamily (D τ₀) (ofComp μ) W1 W2)
    (cap : Fin c → WtFamily (D τ₀) (ofComp μ) W1 W0)
    (Hσ : wordB k m W1 ≫ Pw k μ ⟶ wordB k m W2 ≫ Pw k μ)
    (Hc : Fin c → (wordB k m W1 ≫ Pw k μ ⟶ wordB k m W0 ≫ Pw k μ))
    (hσ : ∀ M h, cj τ₀ (σ M h) = real Hσ M.obj) (hc : ∀ r M h, cj τ₀ (cap r M h) = real (Hc r) M.obj)
    (s : WtFamily (D τ₀) (ofComp μ) W2 W1) (γ : Fin c → WtFamily (D τ₀) (ofComp μ) W0 W1)
    (i1 : ∀ M h, σ M h ≫ s M h + ∑ r, cap r M h ≫ γ r M h = 𝟙 _)
    (i2 : ∀ M h, s M h ≫ σ M h = 𝟙 _) (i3 : ∀ r M h, s M h ≫ cap r M h = 0)
    (i4 : ∀ r M h, γ r M h ≫ σ M h = 0)
    (i5 : ∀ r r' M h, γ r M h ≫ cap r' M h = if r = r' then 𝟙 _ else 0) :
    ∃ (Hs : wordB k m W2 ≫ Pw k μ ⟶ wordB k m W1 ≫ Pw k μ)
      (Hγ : Fin c → (wordB k m W0 ≫ Pw k μ ⟶ wordB k m W1 ≫ Pw k μ)),
      (Hσ ≫ Hs + ∑ r, Hc r ≫ Hγ r = 𝟙 _ ∧ Hs ≫ Hσ = 𝟙 _ ∧ (∀ r, Hs ≫ Hc r = 0) ∧
        (∀ r, Hγ r ≫ Hσ = 0) ∧ (∀ r r', Hγ r ≫ Hc r' = if r = r' then 𝟙 _ else 0)) ∧
      (∀ M h, cj τ₀ (s M h) = real Hs M.obj) ∧ ∀ r M h, cj τ₀ (γ r M h) = real (Hγ r) M.obj := by
  have hR := wt_RV (k := k) μ
  have G1 : Hσ ≫ Dsc (cj τ₀ (s (RV k μ) hR)) + ∑ r, Hc r ≫ Dsc (cj τ₀ (γ r (RV k μ) hR)) = 𝟙 _ := by
    have e : 𝟙 (wordB k m W1 ≫ Pw k μ) =
        Dsc (cj τ₀ (σ (RV k μ) hR ≫ s (RV k μ) hR + ∑ r, cap r (RV k μ) hR ≫ γ r (RV k μ) hR)) := by
      rw [i1, cj_id, Dsc_id]
    rw [e, cj_add, cj_sum, Dsc_add, Dsc_sum, cj_comp, hσ _ hR, Dsc_real_comp]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cj_comp, hc r _ hR, Dsc_real_comp]
  have G2 : Dsc (cj τ₀ (s (RV k μ) hR)) ≫ Hσ = 𝟙 _ := by
    rw [← Dsc_comp_real, ← hσ _ hR, ← cj_comp, i2, cj_id, Dsc_id]
  have G3 : ∀ r, Dsc (cj τ₀ (s (RV k μ) hR)) ≫ Hc r = 0 := fun r => by
    rw [← Dsc_comp_real, ← hc r _ hR, ← cj_comp, i3, cj_zero, Dsc_zero]
  have G4 : ∀ r, Dsc (cj τ₀ (γ r (RV k μ) hR)) ≫ Hσ = 0 := fun r => by
    rw [← Dsc_comp_real, ← hσ _ hR, ← cj_comp, i4, cj_zero, Dsc_zero]
  have G5 : ∀ r r', Dsc (cj τ₀ (γ r (RV k μ) hR)) ≫ Hc r' = if r = r' then 𝟙 _ else 0 := fun r r' => by
    rw [← Dsc_comp_real, ← hc r' _ hR, ← cj_comp, i5]
    split_ifs
    · rw [cj_id, Dsc_id]
    · rw [cj_zero, Dsc_zero]
  refine ⟨_, _, ⟨G1, G2, G3, G4, G5⟩, ?_⟩
  have key : ∀ M h, cj τ₀ (s M h) = real (Dsc (cj τ₀ (s (RV k μ) hR))) M.obj ∧
      ∀ r, cj τ₀ (γ r M h) = real (Dsc (cj τ₀ (γ r (RV k μ) hR))) M.obj := fun M h =>
    rhoPos_unique (real Hσ M.obj) (fun r => real (Hc r) M.obj) _ _ _ _
      (by rw [← real_comp, ← real_id_wt (W := W1) h, ← G1, real_add, real_sum_wt]
          simp only [real_comp])
      (by rw [← hσ M h, ← cj_comp, i2, cj_id])
      (fun r => by rw [← hc r M h, ← cj_comp, i3, cj_zero])
      (fun r => by rw [← hσ M h, ← cj_comp, i4, cj_zero])
      (fun r r' => by
        rw [← hc r' M h, ← cj_comp, i5]
        split_ifs
        · rw [cj_id]
        · rw [cj_zero])
  exact ⟨fun M h => (key M h).1, fun r M h => (key M h).2 r⟩

set_option maxHeartbeats 1600000 in
lemma rhoNeg_real_gen {W0 W1 W2 : Word (Fin n)} {c : ℕ} (σ : WtFamily (D τ₀) (ofComp μ) W1 W2)
    (cup : Fin c → WtFamily (D τ₀) (ofComp μ) W0 W2)
    (Hσ : wordB k m W1 ≫ Pw k μ ⟶ wordB k m W2 ≫ Pw k μ)
    (Hc : Fin c → (wordB k m W0 ≫ Pw k μ ⟶ wordB k m W2 ≫ Pw k μ))
    (hσ : ∀ M h, cj τ₀ (σ M h) = real Hσ M.obj) (hc : ∀ r M h, cj τ₀ (cup r M h) = real (Hc r) M.obj)
    (s : WtFamily (D τ₀) (ofComp μ) W2 W1) (δ : Fin c → WtFamily (D τ₀) (ofComp μ) W2 W0)
    (i1 : ∀ M h, s M h ≫ σ M h + ∑ r, δ r M h ≫ cup r M h = 𝟙 _)
    (i2 : ∀ M h, σ M h ≫ s M h = 𝟙 _) (i3 : ∀ r M h, σ M h ≫ δ r M h = 0)
    (i4 : ∀ r M h, cup r M h ≫ s M h = 0)
    (i5 : ∀ r r' M h, cup r M h ≫ δ r' M h = if r = r' then 𝟙 _ else 0) :
    ∃ (Hs : wordB k m W2 ≫ Pw k μ ⟶ wordB k m W1 ≫ Pw k μ)
      (Hδ : Fin c → (wordB k m W2 ≫ Pw k μ ⟶ wordB k m W0 ≫ Pw k μ)),
      (Hs ≫ Hσ + ∑ r, Hδ r ≫ Hc r = 𝟙 _ ∧ Hσ ≫ Hs = 𝟙 _ ∧ (∀ r, Hσ ≫ Hδ r = 0) ∧
        (∀ r, Hc r ≫ Hs = 0) ∧ (∀ r r', Hc r ≫ Hδ r' = if r = r' then 𝟙 _ else 0)) ∧
      (∀ M h, cj τ₀ (s M h) = real Hs M.obj) ∧ ∀ r M h, cj τ₀ (δ r M h) = real (Hδ r) M.obj := by
  have hR := wt_RV (k := k) μ
  have G1 : Dsc (cj τ₀ (s (RV k μ) hR)) ≫ Hσ + ∑ r, Dsc (cj τ₀ (δ r (RV k μ) hR)) ≫ Hc r = 𝟙 _ := by
    have e : 𝟙 (wordB k m W2 ≫ Pw k μ) =
        Dsc (cj τ₀ (s (RV k μ) hR ≫ σ (RV k μ) hR + ∑ r, δ r (RV k μ) hR ≫ cup r (RV k μ) hR)) := by
      rw [i1, cj_id, Dsc_id]
    rw [e, cj_add, cj_sum, Dsc_add, Dsc_sum, cj_comp, hσ _ hR, Dsc_comp_real]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cj_comp, hc r _ hR, Dsc_comp_real]
  have G2 : Hσ ≫ Dsc (cj τ₀ (s (RV k μ) hR)) = 𝟙 _ := by
    rw [← Dsc_real_comp, ← hσ _ hR, ← cj_comp, i2, cj_id, Dsc_id]
  have G3 : ∀ r, Hσ ≫ Dsc (cj τ₀ (δ r (RV k μ) hR)) = 0 := fun r => by
    rw [← Dsc_real_comp, ← hσ _ hR, ← cj_comp, i3, cj_zero, Dsc_zero]
  have G4 : ∀ r, Hc r ≫ Dsc (cj τ₀ (s (RV k μ) hR)) = 0 := fun r => by
    rw [← Dsc_real_comp, ← hc r _ hR, ← cj_comp, i4, cj_zero, Dsc_zero]
  have G5 : ∀ r r', Hc r ≫ Dsc (cj τ₀ (δ r' (RV k μ) hR)) = if r = r' then 𝟙 _ else 0 := fun r r' => by
    rw [← Dsc_real_comp, ← hc r _ hR, ← cj_comp, i5]
    split_ifs
    · rw [cj_id, Dsc_id]
    · rw [cj_zero, Dsc_zero]
  refine ⟨_, _, ⟨G1, G2, G3, G4, G5⟩, ?_⟩
  have key : ∀ M h, cj τ₀ (s M h) = real (Dsc (cj τ₀ (s (RV k μ) hR))) M.obj ∧
      ∀ r, cj τ₀ (δ r M h) = real (Dsc (cj τ₀ (δ r (RV k μ) hR))) M.obj := fun M h =>
    rhoNeg_unique (real Hσ M.obj) (fun r => real (Hc r) M.obj) _ _ _ _
      (by rw [← real_comp, ← real_id_wt (W := W2) h, ← G1, real_add, real_sum_wt]
          simp only [real_comp])
      (by rw [← hσ M h, ← cj_comp, i2, cj_id])
      (fun r => by rw [← hσ M h, ← cj_comp, i3, cj_zero])
      (fun r => by rw [← hc r M h, ← cj_comp, i4, cj_zero])
      (fun r r' => by
        rw [← hc r M h, ← cj_comp, i5]
        split_ifs
        · rw [cj_id]
        · rw [cj_zero])
  exact ⟨fun M h => (key M h).1, fun r M h => (key M h).2 r⟩

end Inverses

end Vmn

end CatSW
