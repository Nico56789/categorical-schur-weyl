/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Basic

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 9: `𝕍(W)1_λ` is the iterated tensor product

The bimodule `VW k m μ μ' W = 1_{μ'} 𝕍_{m,n}(W) 1_μ` (Thm69Basic.lean) is the paper's
`𝕍_{m,n}(W)1_λ` (Section 5.2, `sec:KL-action`, l. 2047–2100; `λ = ofComp μ`, target `μ'`): all the
isomorphisms below are of degree `0`.

* `VW_one_iso`: `𝕍(1)1_μ = R^{L(μ)}` (target `μ`), and `VW_one_isZero`: zero for `μ' ≠ μ`;
* `VW_E_iso`: `𝕍(E_i)1_μ = E_i(μ){μ_{i+1} - 1}` if `μ + α_i` is in the support (target
  `μ' = μ + α_i`), and `VW_E_isZero`: zero otherwise ("`𝕍(E_i 1_λ) = 0` otherwise");
* `VW_F_iso`, `VW_F_isZero`: the same for `F_i(μ){μ_i - 1}`;
* `VW_conc`: for every `μ`, `W` there is at most one target weight `ν` with `VW μ ν W ≠ 0`;
* `VW_comp_iso`: `𝕍(U W)1_μ ≅ 𝕍(U)1_ν ⊗_{R^{L(ν)}} 𝕍(W)1_μ` when `ν` is that target
  (the compositor of the 2-functor `𝕍_{m,n}`, `𝒮Bim_0` convention: if the path leaves the support
  then `VW` is zero, `VW_conc`).

Hence, by induction on `W`, `VW μ μ' W` is the iterated tensor product of the shifted local
bimodules `E_i(ν){…}`, `F_i(ν){…}` along the path of weights of `W` starting at `μ` (and zero if
this path leaves the support or does not end at `μ'`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

section General

variable {B : GrAlg k}

/-- `X` is concentrated in the weight `ν`. -/
def ConcAt (X : AA k n m ⟶ B) (ν : WeakComp n m) : Prop := ∀ ρ, ρ ≠ ν → IsZero (piece X ρ)

lemma isZero_tensor_of_isZero {A' C D : GrAlg k} (X : A' ⟶ C) {Z : C ⟶ D} (hZ : IsZero Z) :
    IsZero (tensor X Z) := by
  rw [IsZero.iff_id_eq_zero] at hZ ⊢
  change 𝟙 (X ≫ Z) = 0
  rw [← Bicategory.whiskerLeft_id, hZ]
  exact GrBimod.whiskerLeft_zero X

lemma ConcAt.of_iso {X Y : AA k n m ⟶ B} {ν : WeakComp n m} (h : ConcAt X ν) (e : X ≅ Y) :
    ConcAt Y ν := fun ρ hρ =>
  IsZero.of_iso (h ρ hρ) ((pieceFunctor (fun ν : WeakComp n m => Rinv k m (L ν)) B ρ).mapIso e.symm)

lemma isZero_piece_Ew (i : Fin n) (X : AA k n m ⟶ B) (ρ : WeakComp n m)
    (h : ∀ s : Step n m i, s.1.2 = ρ → IsZero (piece X s.1.1)) :
    IsZero (piece (Ebimod k m i ≫ X) ρ) := by
  refine IsZero.of_iso (isZero_directSum_of_isZero _ fun s => ?_)
    (pieceSumPinchDecomp (A := fun μ : WeakComp n m => Rinv k m (L μ))
      (fun p : Step n m i => p.1.2) (fun p => p.1.1)
      (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1)) X ρ)
  by_cases hs : s.1.2 = ρ
  · subst hs
    exact IsZero.of_iso (isZero_tensor_of_isZero _ (h s rfl)) (piecePinchTensorIso _ X)
  · exact isZero_piece_tensor_pinch (Ne.symm hs) _ _

lemma isZero_piece_Fw (i : Fin n) (X : AA k n m ⟶ B) (ρ : WeakComp n m)
    (h : ∀ s : Step n m i, s.1.1 = ρ → IsZero (piece X s.1.2)) :
    IsZero (piece (Fbimod k m i ≫ X) ρ) := by
  refine IsZero.of_iso (isZero_directSum_of_isZero _ fun s => ?_)
    (pieceSumPinchDecomp (A := fun μ : WeakComp n m => Rinv k m (L μ))
      (fun p : Step n m i => p.1.1) (fun p => p.1.2)
      (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1)) X ρ)
  by_cases hs : s.1.1 = ρ
  · subst hs
    exact IsZero.of_iso (isZero_tensor_of_isZero _ (h s rfl)) (piecePinchTensorIso _ X)
  · exact isZero_piece_tensor_pinch (Ne.symm hs) _ _

lemma ConcAt.E {X : AA k n m ⟶ B} {ν : WeakComp n m} (h : ConcAt X ν) (i : Fin n) :
    ∃ ν', ConcAt (Ebimod k m i ≫ X) ν' := by
  classical
  by_cases hex : ∃ ν', StepRel i ν ν'
  · obtain ⟨ν', hν'⟩ := hex
    refine ⟨ν', fun ρ hρ => isZero_piece_Ew i X ρ fun s hs => h _ fun hb => hρ ?_⟩
    have := s.2
    rw [hs, hb] at this
    exact StepRel.right_unique this hν'
  · refine ⟨ν, fun ρ _ => isZero_piece_Ew i X ρ fun s hs => h _ fun hb => hex ⟨ρ, ?_⟩⟩
    have := s.2
    rwa [hs, hb] at this

lemma ConcAt.F {X : AA k n m ⟶ B} {ν : WeakComp n m} (h : ConcAt X ν) (i : Fin n) :
    ∃ ν', ConcAt (Fbimod k m i ≫ X) ν' := by
  classical
  by_cases hex : ∃ ν', StepRel i ν' ν
  · obtain ⟨ν', hν'⟩ := hex
    refine ⟨ν', fun ρ hρ => isZero_piece_Fw i X ρ fun s hs => h _ fun hb => hρ ?_⟩
    have := s.2
    rw [hs, hb] at this
    exact StepRel.left_unique this hν'
  · refine ⟨ν, fun ρ _ => isZero_piece_Fw i X ρ fun s hs => h _ fun hb => hex ⟨ρ, ?_⟩⟩
    have := s.2
    rwa [hs, hb] at this

lemma ConcAt.word (W : Word (Fin n)) {X : AA k n m ⟶ B} {ν : WeakComp n m} (h : ConcAt X ν) :
    ∃ ν', ConcAt (wordB k m W ≫ X) ν' := by
  induction W generalizing X ν with
  | one => exact ⟨ν, h.of_iso (λ_ X).symm⟩
  | E i => exact h.E i
  | F i => exact h.F i
  | comp U W ihU ihW =>
    obtain ⟨ν₁, h₁⟩ := ihW h
    obtain ⟨ν₂, h₂⟩ := ihU h₁
    exact ⟨ν₂, h₂.of_iso (α_ _ _ _).symm⟩

end General

lemma concAt_Pw (μ : WeakComp n m) : ConcAt (Pw k μ) μ := fun ρ hρ => isZero_piece_Pw μ ρ hρ

/-- For every source `μ` and word `W` there is a weight `ν` such that `𝕍(W)1_μ` is zero in every
target weight `≠ ν`. -/
lemma VW_conc (μ : WeakComp n m) (W : Word (Fin n)) :
    ∃ ν, ∀ ρ, ρ ≠ ν → IsZero (VW k m μ ρ W) :=
  (concAt_Pw μ).word W

/-! ### Degree-zero identifications -/

section Isos

/-- (Auxiliary) the right unitor, with explicit objects. -/
noncomputable abbrev ruIso {A' B' : GrAlg k} (X : GrBimod A' B') : tensor X (regular' B') ≅ X :=
  rightUnitorIso X

/-- (Auxiliary) the isomorphism of weight pieces induced by an isomorphism. -/
noncomputable def pieceIsoOf {B : GrAlg k} {X Y : AA k n m ⟶ B} (e : X ≅ Y) (ν : WeakComp n m) :
    piece X ν ≅ piece Y ν where
  hom := pieceMap e.hom ν
  inv := pieceMap e.inv ν
  hom_inv_id := (pieceMap_comp e.hom e.inv).symm.trans
    ((congrArg (fun f => pieceMap f ν) e.hom_inv_id).trans pieceMap_id)
  inv_hom_id := (pieceMap_comp e.inv e.hom).symm.trans
    ((congrArg (fun f => pieceMap f ν) e.inv_hom_id).trans pieceMap_id)

/-- (Auxiliary) left whiskering of an isomorphism, with explicit objects. -/
noncomputable abbrev wlIso {A' B' C' : GrAlg k} (X : GrBimod A' B') {Y Z : GrBimod B' C'}
    (e : Y ≅ Z) : tensor X Y ≅ tensor X Z :=
  whiskerLeftIso (B := GrAlg k) (a := A') (b := B') (c := C') X (g := Y) (h := Z) e

lemma pπ_isHomogeneous {B : GrAlg k} (X : AA k n m ⟶ B) (ν : WeakComp n m) :
    (pπ X ν).IsHomogeneous 0 := by
  unfold pπ PwIso
  exact ((pieceIso_hom_isHomogeneous X).comp₀ (directSumπ_isHomogeneous
    (fun i => inflate (fun ν : WeakComp n m => Rinv k m (L ν)) i (piece X i)) ν)).comp₀
    (inflateMap_isHomogeneous (GrAlg.leftUnitor_inv_isHomogeneous (piece X ν)))

lemma pι_isHomogeneous {B : GrAlg k} (X : AA k n m ⟶ B) (ν : WeakComp n m) :
    (pι X ν).IsHomogeneous 0 := by
  unfold pι PwIso
  refine Hom.IsHomogeneous.comp₀ ?_ (Hom.IsHomogeneous.comp₀ ?_ ?_)
  · exact inflateMap_isHomogeneous (GrAlg.leftUnitor_hom_isHomogeneous (piece X ν))
  · exact directSumι_isHomogeneous
      (fun i => inflate (fun ν : WeakComp n m => Rinv k m (L ν)) i (piece X i)) ν
  · exact pieceIso_inv_isHomogeneous X

/-- `𝕍(1)1_μ = R^{L(μ)}` (degree `0`). -/
noncomputable def VW_one_iso (μ : WeakComp n m) : VW k m μ μ .one ≅ 𝟙 (Rinv k m (L μ)) :=
  pieceIsoOf (λ_ (Pw k μ) : wordB k m .one ≫ Pw k μ ≅ Pw k μ) μ ≪≫
    pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (𝟙 (Rinv k m (L μ)))

lemma VW_one_iso_hom_isHomogeneous (μ : WeakComp n m) :
    (VW_one_iso (k := k) μ).hom.IsHomogeneous 0 := by
  refine Hom.IsHomogeneous.comp₀ (f := pieceMap (λ_ (Pw k μ)).hom μ) ?_ ?_
  · exact pieceMap_isHomogeneous (GrAlg.leftUnitor_hom_isHomogeneous (Pw k μ))
  · exact pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν))
      (𝟙 (Rinv k m (L μ)))

lemma VW_one_isZero {μ μ' : WeakComp n m} (h : μ' ≠ μ) : IsZero (VW k m μ μ' .one) :=
  IsZero.of_iso (isZero_piece_Pw μ μ' h)
    (pieceIsoOf (λ_ (Pw k μ) : wordB k m .one ≫ Pw k μ ≅ Pw k μ) μ')

/-- `𝕍(E_i)1_μ = E_i(μ){μ_{i+1} - 1}` when `μ + α_i = μ'` is in the support (degree `0`). -/
noncomputable def VW_E_iso {i : Fin n} {μ μ' : WeakComp n m} (hs : StepRel i μ μ') :
    VW k m μ μ' (.E i) ≅ GrBimod.shift (Bim k μ μ') ((μ.1 i.succ : ℤ) - 1) :=
  pieceSumPinchIso (A := fun μ : WeakComp n m => Rinv k m (L μ)) (fun p : Step n m i => p.1.2)
    (fun p => p.1.1) (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1))
    (Pw k μ) ⟨(μ, μ'), hs⟩ (fun s h => Subtype.ext (Prod.ext (StepRel.left_unique s.2 (h ▸ hs)) h)) ≪≫
    (wlIso (GrBimod.shift (Bim k μ μ') ((μ.1 i.succ : ℤ) - 1))
      (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (𝟙 (Rinv k m (L μ)))) :
      GrBimod.shift (Bim k μ μ') ((μ.1 i.succ : ℤ) - 1) ≫ piece (Pw k μ) μ ≅
        GrBimod.shift (Bim k μ μ') ((μ.1 i.succ : ℤ) - 1) ≫ 𝟙 (Rinv k m (L μ))) ≪≫
    ruIso _

lemma VW_E_iso_hom_isHomogeneous {i : Fin n} {μ μ' : WeakComp n m} (hs : StepRel i μ μ') :
    (VW_E_iso (k := k) hs).hom.IsHomogeneous 0 := by
  refine Hom.IsHomogeneous.comp₀ ?_ (Hom.IsHomogeneous.comp₀ ?_ ?_)
  · exact pieceSumPinchIso_hom_isHomogeneous (A := fun μ : WeakComp n m => Rinv k m (L μ))
      (fun p : Step n m i => p.1.2) (fun p => p.1.1)
      (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1)) (Pw k μ)
      ⟨(μ, μ'), hs⟩ _
  · exact GrAlg.whiskerLeft_isHomogeneous (GrBimod.shift (Bim k μ μ') ((μ.1 i.succ : ℤ) - 1))
      (pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν))
        (𝟙 (Rinv k m (L μ))))
  · exact GrAlg.rightUnitor_hom_isHomogeneous (GrBimod.shift (Bim k μ μ') ((μ.1 i.succ : ℤ) - 1))

lemma VW_E_isZero {i : Fin n} {μ μ' : WeakComp n m} (h : ¬ StepRel i μ μ') :
    IsZero (VW k m μ μ' (.E i)) :=
  isZero_piece_Ew i (Pw k μ) μ' fun s hs => isZero_piece_Pw μ _ fun hb => h (by
    have := s.2; rwa [hs, hb] at this)

/-- `𝕍(F_i)1_μ = F_i(μ){μ_i - 1}` when `μ - α_i = μ'` is in the support (degree `0`). -/
noncomputable def VW_F_iso {i : Fin n} {μ μ' : WeakComp n m} (hs : StepRel i μ' μ) :
    VW k m μ μ' (.F i) ≅ GrBimod.shift (Bim k μ μ') ((μ.1 i.castSucc : ℤ) - 1) :=
  pieceSumPinchIso (A := fun μ : WeakComp n m => Rinv k m (L μ)) (fun p : Step n m i => p.1.1)
    (fun p => p.1.2) (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1))
    (Pw k μ) ⟨(μ', μ), hs⟩
    (fun s h => Subtype.ext (Prod.ext h (StepRel.right_unique s.2 (h ▸ hs)))) ≪≫
    (wlIso (GrBimod.shift (Bim k μ μ') ((μ.1 i.castSucc : ℤ) - 1))
      (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (𝟙 (Rinv k m (L μ)))) :
      GrBimod.shift (Bim k μ μ') ((μ.1 i.castSucc : ℤ) - 1) ≫ piece (Pw k μ) μ ≅
        GrBimod.shift (Bim k μ μ') ((μ.1 i.castSucc : ℤ) - 1) ≫ 𝟙 (Rinv k m (L μ))) ≪≫
    ruIso _

lemma VW_F_iso_hom_isHomogeneous {i : Fin n} {μ μ' : WeakComp n m} (hs : StepRel i μ' μ) :
    (VW_F_iso (k := k) hs).hom.IsHomogeneous 0 := by
  refine Hom.IsHomogeneous.comp₀ ?_ (Hom.IsHomogeneous.comp₀ ?_ ?_)
  · exact pieceSumPinchIso_hom_isHomogeneous (A := fun μ : WeakComp n m => Rinv k m (L μ))
      (fun p : Step n m i => p.1.1) (fun p => p.1.2)
      (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1)) (Pw k μ)
      ⟨(μ', μ), hs⟩ _
  · exact GrAlg.whiskerLeft_isHomogeneous (GrBimod.shift (Bim k μ μ') ((μ.1 i.castSucc : ℤ) - 1))
      (pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν))
        (𝟙 (Rinv k m (L μ))))
  · exact GrAlg.rightUnitor_hom_isHomogeneous
      (GrBimod.shift (Bim k μ μ') ((μ.1 i.castSucc : ℤ) - 1))

lemma VW_F_isZero {i : Fin n} {μ μ' : WeakComp n m} (h : ¬ StepRel i μ' μ) :
    IsZero (VW k m μ μ' (.F i)) :=
  isZero_piece_Fw i (Pw k μ) μ' fun s hs => isZero_piece_Pw μ _ fun hb => h (by
    have := s.2; rwa [hs, hb] at this)

/-- `1_ν 𝕍(W) 1_μ ≅ 1_ν ⊗ e_ν(𝕍(W)1_μ)` when `𝕍(W)1_μ` is concentrated in the target `ν`. -/
noncomputable def concIso {B : GrAlg k} {X : AA k n m ⟶ B} {ν : WeakComp n m} (h : ConcAt X ν) :
    X ≅ Pw k ν ≫ piece X ν where
  hom := pπ X ν
  inv := pι X ν
  hom_inv_id := pπ_pι_of_isZero X ν h
  inv_hom_id := pι_pπ X ν

/-- **The compositor**: `𝕍(U W)1_μ ≅ 𝕍(U)1_ν ⊗_{R^{L(ν)}} 𝕍(W)1_μ` (target `μ'`), where `ν` is
the target of `W` from `μ` (degree `0`). -/
noncomputable def VW_comp_iso (U W : Word (Fin n)) {μ ν : WeakComp n m} (μ' : WeakComp n m)
    (h : ∀ ρ, ρ ≠ ν → IsZero (VW k m μ ρ W)) :
    VW k m μ μ' (.comp U W) ≅ VW k m ν μ' U ≫ VW k m μ ν W :=
  pieceIsoOf
      ((α_ (wordB k m U) (wordB k m W) (Pw k μ)) ≪≫ whiskerLeftIso (wordB k m U) (concIso h) ≪≫
        (α_ _ _ _).symm) μ' ≪≫
    pieceTensorIso (wordB k m U ≫ Pw k ν) (VW k m μ ν W) μ'

lemma VW_comp_iso_hom_isHomogeneous (U W : Word (Fin n)) {μ ν : WeakComp n m}
    (μ' : WeakComp n m) (h : ∀ ρ, ρ ≠ ν → IsZero (VW k m μ ρ W)) :
    (VW_comp_iso U W μ' h).hom.IsHomogeneous 0 := by
  refine Hom.IsHomogeneous.comp₀ (pieceMap_isHomogeneous ?_) ?_
  · refine Hom.IsHomogeneous.comp₀ ?_ (Hom.IsHomogeneous.comp₀ ?_ ?_)
    · exact GrAlg.associator_hom_isHomogeneous (wordB k m U) (wordB k m W) (Pw k μ)
    · exact GrAlg.whiskerLeft_isHomogeneous (wordB k m U) (pπ_isHomogeneous _ ν)
    · exact GrAlg.associator_inv_isHomogeneous (wordB k m U) (Pw k ν) (VW k m μ ν W)
  · exact pieceTensorIso_hom_isHomogeneous (wordB k m U ≫ Pw k ν) (VW k m μ ν W) μ'

end Isos

end Vmn

end CatSW
