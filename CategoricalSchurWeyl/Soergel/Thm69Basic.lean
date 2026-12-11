/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.VmnObjects
public import CategoricalSchurWeyl.Soergel.CentralLocal

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 1: the bimodules `𝕍(W)1_λ`

Basic objects for the literal statement of Theorem 6.9 of the paper.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

variable (k m) in
/-- The global bimodule `𝕍_{m,n}(W) = ⨁_λ 𝕍_{m,n}(W)1_λ` of a word `W`, as an
`(AA, AA)`-bimodule: the tensor product of the global bimodules `E_i = Ebimod i`,
`F_i = Fbimod i` of its letters (`comp U W ↦ U ⊗_{AA} W`, `one ↦ AA`). -/
noncomputable def wordB : Word (Fin n) → (AA k n m ⟶ AA k n m)
  | .one => 𝟙 _
  | .E i => Ebimod k m i
  | .F i => Fbimod k m i
  | .comp U W => wordB U ≫ wordB W

@[simp] lemma wordB_one : wordB k m (.one : Word (Fin n)) = 𝟙 _ := rfl
@[simp] lemma wordB_E (i : Fin n) : wordB k m (.E i) = Ebimod k m i := rfl
@[simp] lemma wordB_F (i : Fin n) : wordB k m (.F i) = Fbimod k m i := rfl
@[simp] lemma wordB_comp (U W : Word (Fin n)) : wordB k m (.comp U W) = wordB k m U ≫ wordB k m W :=
  rfl

variable (k) in
/-- `1_μ`: the ring `R^{L(μ)}` as an `(AA, R^{L(μ)})`-bimodule (`AA` acting through the projection
onto the factor `μ`). -/
noncomputable abbrev Pw (μ : WeakComp n m) : AA k n m ⟶ Rinv k m (L μ) :=
  inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ (𝟙 (Rinv k m (L μ)))

variable (k m) in
/-- **The bimodule `𝕍_{m,n}(W)1_λ`** (target weight `μ'`, source weight `λ = ofComp μ`), as a graded
`(R^{L(μ')}, R^{L(μ)})`-bimodule: `1_{μ'} 𝕍_{m,n}(W) 1_μ`, the piece of weight `μ'` of
`𝕍_{m,n}(W) ⊗_{AA} R^{L(μ)}`. -/
noncomputable abbrev VW (μ μ' : WeakComp n m) (W : Word (Fin n)) : Rinv k m (L μ') ⟶ Rinv k m (L μ) :=
  piece (wordB k m W ≫ Pw k μ) μ'

section General

variable {B : GrAlg k}

/-- `1_ν ⊗_{R^{L(ν)}} N ≅ N` (inflated): the left unitor. -/
noncomputable def PwIso (ν : WeakComp n m) (N : Rinv k m (L ν) ⟶ B) :
    Pw k ν ≫ N ≅ inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ν N :=
  inflateMapIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (λ_ N)

/-- `X ⟶ 1_ν ⊗ e_ν X`: projection onto the weight piece `ν`. -/
noncomputable def pπ (X : AA k n m ⟶ B) (ν : WeakComp n m) : X ⟶ Pw k ν ≫ piece X ν :=
  (pieceIso X).hom ≫ directSumπ _ ν ≫ (PwIso ν (piece X ν)).inv

/-- `1_ν ⊗ e_ν X ⟶ X`: inclusion of the weight piece `ν`. -/
noncomputable def pι (X : AA k n m ⟶ B) (ν : WeakComp n m) : Pw k ν ≫ piece X ν ⟶ X :=
  (PwIso ν (piece X ν)).hom ≫
    directSumι (fun i => inflate (fun ν : WeakComp n m => Rinv k m (L ν)) i (piece X i)) ν ≫
      (pieceIso X).inv

lemma pπ_toLin (X : AA k n m ⟶ B) (ν : WeakComp n m) (x : X.carrier) :
    (pπ X ν).toLin x = tmul (M := Pw k ν) (N := piece X ν)
      (show (Rinv k m (L ν)).carrier from 1) (pieceProj X ν x) := rfl

lemma pι_toLin_tmul (X : AA k n m ⟶ B) (ν : WeakComp n m) (a : (Pw k ν).carrier)
    (p : piece X ν) :
    (pι X ν).toLin (tmul (M := Pw k ν) (N := piece X ν) a p) =
      X.lact (GrAlg.pi.single (fun ν : WeakComp n m => Rinv k m (L ν)) ν a) (pieceVal p) := by
  change ∑ i, pieceVal ((Pi.single (M := fun j => piece X j) ν ((piece X ν).lact a p)) i) = _
  rw [Finset.sum_eq_single ν]
  · rw [Pi.single_eq_same]; rfl
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero]
  · intro h; exact absurd (Finset.mem_univ ν) h

@[reassoc (attr := simp)]
lemma pι_pπ (X : AA k n m ⟶ B) (ν : WeakComp n m) : pι X ν ≫ pπ X ν = 𝟙 _ := by
  simp only [pι, pπ, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (directSumι _ ν), directSum_ι_π_self, Category.id_comp, Iso.hom_inv_id]

lemma sum_pπ_pι (X : AA k n m ⟶ B) : ∑ ν, pπ X ν ≫ pι X ν = 𝟙 X := by
  have h : ∀ ν, pπ X ν ≫ pι X ν = (pieceIso X).hom ≫
      (directSumπ (fun i => inflate (fun ν : WeakComp n m => Rinv k m (L ν)) i (piece X i)) ν ≫
        directSumι (fun i => inflate (fun ν : WeakComp n m => Rinv k m (L ν)) i (piece X i)) ν) ≫
          (pieceIso X).inv := by
    intro ν; simp [pπ, pι]
  rw [Finset.sum_congr rfl (fun ν _ => h ν), ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    directSum_total]
  simp

lemma pπ_pι_of_isZero (X : AA k n m ⟶ B) (ν : WeakComp n m)
    (h : ∀ ρ, ρ ≠ ν → IsZero (piece X ρ)) : pπ X ν ≫ pι X ν = 𝟙 X := by
  rw [← sum_pπ_pι X, Finset.sum_eq_single ν]
  · intro ρ _ hρ
    have hz : IsZero (Pw k ρ ≫ piece X ρ) :=
      IsZero.of_iso ((inflateFunctor (fun ν : WeakComp n m => Rinv k m (L ν)) B ρ).map_isZero
        (h ρ hρ)) (PwIso ρ (piece X ρ))
    rw [hz.eq_of_tgt (pπ X ρ) 0, zero_comp]
  · intro h'; exact absurd (Finset.mem_univ ν) h'

@[reassoc]
lemma pπ_naturality {X X' : AA k n m ⟶ B} (f : X ⟶ X') (ν : WeakComp n m) :
    f ≫ pπ X' ν = pπ X ν ≫ Pw k ν ◁ pieceMap f ν := by
  refine hom_ext_apply fun x => ?_
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, pπ_toLin]
  erw [GrAlg.whiskerLeft_toLin_tmul, pieceMap_toLin_pieceProj]

@[reassoc]
lemma pι_naturality {X X' : AA k n m ⟶ B} (f : X ⟶ X') (ν : WeakComp n m) :
    pι X ν ≫ f = Pw k ν ◁ pieceMap f ν ≫ pι X' ν := by
  refine GrAlg.hom₂_ext_comp fun a p => ?_
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.whiskerLeft_toLin_tmul]
  rw [pι_toLin_tmul, pι_toLin_tmul, pieceVal_pieceMap, Hom.map_lact]

@[reassoc]
lemma pπ_tensor {C : GrAlg k} (X : AA k n m ⟶ B) (N : B ⟶ C) (ν : WeakComp n m) :
    pπ (X ≫ N) ν ≫ Pw k ν ◁ (pieceTensorIso X N ν).hom = pπ X ν ▷ N ≫ (α_ _ _ _).hom := by
  refine GrAlg.hom₂_ext_comp fun x y => ?_
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, pπ_toLin, GrAlg.whiskerRight_toLin_tmul]
  erw [GrAlg.whiskerLeft_toLin_tmul, GrAlg.associator_hom_toLin_tmul]
  congr 1
  change (pieceTensorIso X N ν).hom.toLin (pieceMk (tmul (X.lact _ x) y) _) = _
  refine (pieceTensorIso_hom_tmul (i := ν) X N _ y _).trans ?_
  congr 1
  apply piece_ext
  simp only [pieceVal_pieceProj]
  rw [← lact_mul_apply, GrAlg.pi.idem_mul_idem]

@[reassoc]
lemma pι_tensor {C : GrAlg k} (X : AA k n m ⟶ B) (N : B ⟶ C) (ν : WeakComp n m) :
    Pw k ν ◁ (pieceTensorIso X N ν).inv ≫ pι (X ≫ N) ν = (α_ _ _ _).inv ≫ pι X ν ▷ N := by
  refine GrAlg.hom₂_ext_comp₃_right fun a p y => ?_
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.whiskerLeft_toLin_tmul,
    GrAlg.whiskerRight_toLin_tmul, GrAlg.associator_inv_toLin_tmul]
  rw [pι_toLin_tmul, pι_toLin_tmul, pieceVal_pieceTensorIso_inv_tmul]
  rfl

end General

/-! ### Coherence lemmas in an arbitrary bicategory -/

section Coh

variable {𝔅 : Type*} [Bicategory 𝔅]

lemma coh_tensor {a b c d e : 𝔅} {S S' : a ⟶ b} {X : b ⟶ d} {Pw : b ⟶ c} {P : c ⟶ d}
    {N : d ⟶ e} (π : X ⟶ Pw ≫ P) (H : S ≫ Pw ⟶ S' ≫ Pw) (ι : Pw ≫ P ⟶ X) :
    S ◁ π ▷ N ≫ S ◁ (α_ Pw P N).hom ≫ (((α_ S Pw (P ≫ N)).inv ≫ H ▷ (P ≫ N) ≫
      (α_ S' Pw (P ≫ N)).hom) ≫ S' ◁ (α_ Pw P N).inv) ≫ S' ◁ ι ▷ N =
    (α_ S X N).inv ≫ (S ◁ π ≫ (α_ S Pw P).inv ≫ H ▷ P ≫ (α_ S' Pw P).hom ≫ S' ◁ ι) ▷ N ≫
      (α_ S' X N).hom := by
  bicategory

lemma coh_unit {a b c : 𝔅} {S S' : a ⟶ b} {P : b ⟶ c} (H : S ≫ P ⟶ S' ≫ P) :
    S ◁ (ρ_ P).inv ≫ (α_ S P (𝟙 c)).inv ≫ H ▷ 𝟙 c ≫ (α_ S' P (𝟙 c)).hom ≫ S' ◁ (ρ_ P).hom = H := by
  rw [Bicategory.whiskerRight_id]
  bicategory

lemma coh_whiskerRight {a b e d : 𝔅} {S S' : a ⟶ b} {X : b ⟶ d} {Pw : b ⟶ e} {P : e ⟶ d}
    (π : X ⟶ Pw ≫ P) (c : S ⟶ S') (ι : Pw ≫ P ⟶ X) :
    S ◁ π ≫ (α_ S Pw P).inv ≫ (c ▷ Pw) ▷ P ≫ (α_ S' Pw P).hom ≫ S' ◁ ι =
      c ▷ X ≫ S' ◁ (π ≫ ι) := by
  rw [whiskerRight_comp_symm]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, Bicategory.whiskerLeft_comp]

lemma coh_whiskerLeft {a a' b c d : 𝔅} {U : a' ⟶ a} {S S' : a ⟶ b} {X : b ⟶ d} {Pw : b ⟶ c}
    {P : c ⟶ d} (π : X ⟶ Pw ≫ P) (H : S ≫ Pw ⟶ S' ≫ Pw) (ι : Pw ≫ P ⟶ X) :
    (U ≫ S) ◁ π ≫ (α_ (U ≫ S) Pw P).inv ≫ ((α_ U S Pw).hom ≫ U ◁ H ≫ (α_ U S' Pw).inv) ▷ P ≫
      (α_ (U ≫ S') Pw P).hom ≫ (U ≫ S') ◁ ι =
    (α_ U S X).hom ≫ U ◁ (S ◁ π ≫ (α_ S Pw P).inv ≫ H ▷ P ≫ (α_ S' Pw P).hom ≫ S' ◁ ι) ≫
      (α_ U S' X).inv := by
  bicategory

lemma coh_real_real {a b c d e : 𝔅} {S S' : a ⟶ b} {U : b ⟶ c} {M : c ⟶ e} {Pw : c ⟶ d}
    {P : d ⟶ e} (π : M ⟶ Pw ≫ P) (K : S ≫ U ≫ Pw ⟶ S' ≫ U ≫ Pw) (ι : Pw ≫ P ⟶ M) :
    (S ≫ U) ◁ π ≫ (α_ (S ≫ U) Pw P).inv ≫ ((α_ S U Pw).hom ≫ K ≫ (α_ S' U Pw).inv) ▷ P ≫
      (α_ (S' ≫ U) Pw P).hom ≫ (S' ≫ U) ◁ ι =
    (α_ S U M).hom ≫ S ◁ (U ◁ π ≫ (α_ U Pw P).inv) ≫ ((α_ S (U ≫ Pw) P).inv ≫ K ▷ P ≫
      (α_ S' (U ≫ Pw) P).hom) ≫ S' ◁ ((α_ U Pw P).hom ≫ U ◁ ι) ≫ (α_ S' U M).inv := by
  bicategory

/-- (Auxiliary) "descent" through a split monomorphism `𝟙 ⟶ T ≫ T'`. -/
def dsc {a b c : 𝔅} {F F' : a ⟶ b} {T : b ⟶ c} {T' : c ⟶ b} (ι₀ : 𝟙 b ⟶ T ≫ T')
    (π₀ : T ≫ T' ⟶ 𝟙 b) (G : F ≫ T ⟶ F' ≫ T) : F ⟶ F' :=
  (ρ_ F).inv ≫ F ◁ ι₀ ≫ (α_ F T T').inv ≫ G ▷ T' ≫ (α_ F' T T').hom ≫ F' ◁ π₀ ≫ (ρ_ F').hom

section Dsc

variable {a b c : 𝔅} {F F' F'' : a ⟶ b} {T : b ⟶ c} {T' : c ⟶ b} (ι₀ : 𝟙 b ⟶ T ≫ T')
    (π₀ : T ≫ T' ⟶ 𝟙 b)

lemma dsc_whiskerRight_comp (H : F ⟶ F') (G : F' ≫ T ⟶ F'' ≫ T) :
    dsc ι₀ π₀ (H ▷ T ≫ G) = H ≫ dsc ι₀ π₀ G := by
  simp only [dsc, comp_whiskerRight, Category.assoc]
  rw [Bicategory.rightUnitor_inv_naturality_assoc, ← Bicategory.whisker_exchange_assoc,
    Bicategory.whiskerRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma dsc_comp_whiskerRight (G : F ≫ T ⟶ F' ≫ T) (H : F' ⟶ F'') :
    dsc ι₀ π₀ (G ≫ H ▷ T) = dsc ι₀ π₀ G ≫ H := by
  simp only [dsc, comp_whiskerRight, Category.assoc]
  rw [← Bicategory.rightUnitor_naturality, Bicategory.whisker_exchange_assoc,
    Bicategory.whiskerRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma dsc_id (h : ι₀ ≫ π₀ = 𝟙 _) : dsc ι₀ π₀ (𝟙 (F ≫ T)) = 𝟙 F := by
  simp only [dsc, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, h, Bicategory.whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id]

lemma dsc_add [Preadditive (a ⟶ c)] [Preadditive (a ⟶ b)] (G G' : F ≫ T ⟶ F' ≫ T)
    (hadd : (G + G') ▷ T' = G ▷ T' + G' ▷ T') :
    dsc ι₀ π₀ (G + G') = dsc ι₀ π₀ G + dsc ι₀ π₀ G' := by
  simp only [dsc, hadd, Preadditive.add_comp, Preadditive.comp_add]

end Dsc

end Coh

/-! ### The realization `h ↦ h ⊗ 1_X` -/

section Real

variable {B C : GrAlg k}

/-- (Auxiliary) conjugating `H ▷ Q` by `1_ν ◁ T` for an isomorphism `T : Q ≅ Q'`. -/
lemma conj_whisker {S S' : AA k n m ⟶ AA k n m} {ν : WeakComp n m}
    (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) {Q Q' : Rinv k m (L ν) ⟶ B} (T : Q ≅ Q') :
    S ◁ (Pw k ν ◁ T.inv) ≫ (α_ _ _ _).inv ≫ H ▷ Q ≫ (α_ _ _ _).hom ≫ S' ◁ (Pw k ν ◁ T.hom) =
      (α_ _ _ _).inv ≫ H ▷ Q' ≫ (α_ _ _ _).hom := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← Bicategory.whiskerLeft_comp,
    ← Bicategory.whiskerLeft_comp, T.inv_hom_id, Bicategory.whiskerLeft_id,
    Bicategory.whiskerLeft_id, Category.comp_id]

/-- **The realization** of a bimodule map `H : S 1_ν ⟶ S' 1_ν` on an `(AA, B)`-bimodule `X`:
`S X ≅ S 1_ν ⊗ e_ν X → S' 1_ν ⊗ e_ν X ≅ S' X` (on the weight piece `ν` of `X`; for `X` of weight
`ν` this is `H ⊗_{R^{L(ν)}} 1_{X_ν}`). -/
noncomputable def real {S S' : AA k n m ⟶ AA k n m} {ν : WeakComp n m}
    (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (X : AA k n m ⟶ B) : S ≫ X ⟶ S' ≫ X :=
  S ◁ pπ X ν ≫ (α_ _ _ _).inv ≫ H ▷ piece X ν ≫ (α_ _ _ _).hom ≫ S' ◁ pι X ν

variable {S S' S'' : AA k n m ⟶ AA k n m} {ν : WeakComp n m}

/-- Naturality of the realization. -/
@[reassoc]
lemma real_naturality (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) {X X' : AA k n m ⟶ B} (f : X ⟶ X') :
    real H X ≫ S' ◁ f = S ◁ f ≫ real H X' := by
  simp only [real, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp, pι_naturality, Bicategory.whiskerLeft_comp,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    ← pπ_naturality, Bicategory.whiskerLeft_comp_assoc]

/-- Compatibility of the realization with right tensoring (associativity). -/
lemma real_tensor (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (X : AA k n m ⟶ B) (N : B ⟶ C) :
    real H (X ≫ N) = (α_ _ _ _).inv ≫ real H X ▷ N ≫ (α_ _ _ _).hom := by
  have hπ : pπ (X ≫ N) ν = (pπ X ν ▷ N ≫ (α_ _ _ _).hom) ≫ Pw k ν ◁ (pieceTensorIso X N ν).inv := by
    rw [← pπ_tensor, Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  have hι : pι (X ≫ N) ν = Pw k ν ◁ (pieceTensorIso X N ν).hom ≫ (α_ _ _ _).inv ≫ pι X ν ▷ N := by
    rw [← pι_tensor, ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
  have key := conj_whisker (Q := piece (X ≫ N) ν) H (pieceTensorIso X N ν)
  simp only [real, hπ, hι, Bicategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 3 7 => rw [key]
  exact coh_tensor _ _ _

/-- Realization is multiplicative. -/
lemma real_comp (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (H' : S' ≫ Pw k ν ⟶ S'' ≫ Pw k ν)
    (X : AA k n m ⟶ B) : real (H ≫ H') X = real H X ≫ real H' X := by
  simp only [real, Category.assoc, comp_whiskerRight]
  rw [← Bicategory.whiskerLeft_comp_assoc, pι_pπ, Bicategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc]

lemma real_id (X : AA k n m ⟶ B) (h : ∀ ρ, ρ ≠ ν → IsZero (piece X ρ)) :
    real (𝟙 (S ≫ Pw k ν)) X = 𝟙 _ := by
  simp only [real, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, pπ_pι_of_isZero X ν h, Bicategory.whiskerLeft_id]

lemma real_add (H H' : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (X : AA k n m ⟶ B) :
    real (H + H') X = real H X + real H' X := by
  simp only [real]
  rw [show (H + H') ▷ piece X ν = H ▷ piece X ν + H' ▷ piece X ν from
    GrBimod.whiskerRight_add _ _ _]
  simp only [Preadditive.add_comp, Preadditive.comp_add]

lemma real_smul (c : k) (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (X : AA k n m ⟶ B) :
    real (c • H) X = c • real H X := by
  simp only [real]
  rw [show (c • H) ▷ piece X ν = c • (H ▷ piece X ν) from GrBimod.whiskerRight_smul _ _ _]
  simp only [Linear.smul_comp, Linear.comp_smul]

lemma real_zero (X : AA k n m ⟶ B) : real (0 : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) X = 0 := by
  simp only [real]
  rw [show (0 : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) ▷ piece X ν = 0 from GrBimod.whiskerRight_zero _]
  simp

lemma real_sum {ι : Type*} (t : Finset ι) (H : ι → (S ≫ Pw k ν ⟶ S' ≫ Pw k ν))
    (X : AA k n m ⟶ B) : real (∑ i ∈ t, H i) X = ∑ i ∈ t, real (H i) X := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [real_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, real_add, ih]

/-- The realization of a "global" 2-morphism `c ▷ 1_ν`. -/
lemma real_whiskerRight (c : S ⟶ S') (X : AA k n m ⟶ B) :
    real (c ▷ Pw k ν) X = c ▷ X ≫ S' ◁ (pπ X ν ≫ pι X ν) :=
  coh_whiskerRight _ _ _

lemma real_whiskerRight_of_isZero (c : S ⟶ S') (X : AA k n m ⟶ B)
    (h : ∀ ρ, ρ ≠ ν → IsZero (piece X ρ)) : real (c ▷ Pw k ν) X = c ▷ X := by
  rw [real_whiskerRight, pπ_pι_of_isZero X ν h, Bicategory.whiskerLeft_id, Category.comp_id]

/-- Realization and left whiskering. -/
lemma real_whiskerLeft (U : AA k n m ⟶ AA k n m) (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν)
    (X : AA k n m ⟶ B) :
    real ((α_ U S (Pw k ν)).hom ≫ U ◁ H ≫ (α_ U S' (Pw k ν)).inv) X =
      (α_ U S X).hom ≫ U ◁ real H X ≫ (α_ U S' X).inv :=
  coh_whiskerLeft _ _ _

lemma isZero_piece_Pw (ν ρ : WeakComp n m) (h : ρ ≠ ν) : IsZero (piece (Pw k ν) ρ) :=
  isZero_piece_inflate _ h

lemma pι_Pw (ν : WeakComp n m) :
    pι (Pw k ν) ν = Pw k ν ◁ (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν))
      (𝟙 (Rinv k m (L ν)))).hom ≫ (ρ_ _).hom := by
  refine GrAlg.hom₂_ext_comp fun a p => ?_
  rw [GrAlg.comp₂_toLin_apply, GrAlg.whiskerLeft_toLin_tmul]
  erw [GrAlg.rightUnitor_hom_toLin_tmul]
  rw [pι_toLin_tmul, pieceInflateIso_hom_apply]
  change @HMul.hMul (Rinv k m (L ν)).carrier (Rinv k m (L ν)).carrier (Rinv k m (L ν)).carrier _
    (GrAlg.pi.single (fun ν : WeakComp n m => Rinv k m (L ν)) ν a ν) (pieceVal p) =
    @HMul.hMul (Rinv k m (L ν)).carrier (Rinv k m (L ν)).carrier (Rinv k m (L ν)).carrier _
      (pieceVal p) a
  have h1 := GrAlg.pi.single_apply_self (A := fun ν : WeakComp n m => Rinv k m (L ν)) ν
    (show (Rinv k m (L ν)).carrier from a)
  erw [h1]
  exact mul_comm _ _

lemma pπ_Pw (ν : WeakComp n m) :
    pπ (Pw k ν) ν = (ρ_ _).inv ≫ Pw k ν ◁ (pieceInflateIso
      (A := fun ν : WeakComp n m => Rinv k m (L ν)) (𝟙 (Rinv k m (L ν)))).inv := by
  have h1 : pπ (Pw k ν) ν ≫ pι (Pw k ν) ν = 𝟙 _ :=
    pπ_pι_of_isZero _ ν (fun ρ hρ => isZero_piece_Pw ν ρ hρ)
  calc pπ (Pw k ν) ν = pπ (Pw k ν) ν ≫ (pι (Pw k ν) ν ≫ ((ρ_ _).inv ≫ Pw k ν ◁ (pieceInflateIso
      (A := fun ν : WeakComp n m => Rinv k m (L ν)) (𝟙 (Rinv k m (L ν)))).inv)) := by
        rw [pι_Pw]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Bicategory.whiskerLeft_comp,
          Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, h1, Category.id_comp]

/-- The realization at `1_ν` itself is the identity: `real H 1_ν = H`. -/
lemma real_Pw (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) : real H (Pw k ν) = H := by
  simp only [real, pπ_Pw, pι_Pw, Bicategory.whiskerLeft_comp, Category.assoc]
  have key := conj_whisker H (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν))
    (𝟙 (Rinv k m (L ν))))
  slice_lhs 2 6 => rw [key]
  simp only [Category.assoc]
  exact coh_unit H

/-- `ρ`-realization of the (paper's) composite with `1_ν ⊗ e_ν(-)`: under the identification of
`e_ν X` this is the "lift" of a map of weight pieces. -/
noncomputable def liftP (ν : WeakComp n m) {X X' : AA k n m ⟶ B} (h : piece X ν ⟶ piece X' ν) :
    X ⟶ X' :=
  pπ X ν ≫ Pw k ν ◁ h ≫ pι X' ν

lemma pieceMap_liftP (ν : WeakComp n m) {X X' : AA k n m ⟶ B} (h : piece X ν ⟶ piece X' ν) :
    pieceMap (liftP ν h) ν = h := by
  refine hom_ext_apply fun x => piece_ext ?_
  rw [pieceVal_pieceMap]
  simp only [liftP, GrAlg.comp₂_toLin, LinearMap.comp_apply, pπ_toLin, pieceProj_pieceVal]
  erw [GrAlg.whiskerLeft_toLin_tmul, pι_toLin_tmul]
  exact pieceVal_mem _

lemma eq_sum_liftP {X X' : AA k n m ⟶ B} (H : X ⟶ X') :
    H = ∑ ν, liftP ν (pieceMap H ν) := by
  simp only [liftP]
  simp_rw [← pπ_naturality_assoc]
  rw [← Preadditive.comp_sum, sum_pπ_pι, Category.comp_id]

lemma liftP_add (ν : WeakComp n m) {X X' : AA k n m ⟶ B} (h h' : piece X ν ⟶ piece X' ν) :
    liftP ν (h + h') = liftP ν h + liftP ν h' := by
  simp only [liftP]
  rw [show Pw k ν ◁ (h + h') = Pw k ν ◁ h + Pw k ν ◁ h' from GrBimod.whiskerLeft_add _ _ _]
  simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- Realization of a realization (horizontal composition on the right): for `M` of weight `μ`,
realizing at `M` the map `S U 1_μ → S' U 1_μ` obtained by realizing `H` at `U 1_μ` is realizing `H`
at `U M`. -/
lemma real_real (H : S ≫ Pw k ν ⟶ S' ≫ Pw k ν) (U : AA k n m ⟶ AA k n m) (μ : WeakComp n m)
    (M : AA k n m ⟶ B) (hM : pπ M μ ≫ pι M μ = 𝟙 M) :
    real ((α_ S U (Pw k μ)).hom ≫ real H (U ≫ Pw k μ) ≫ (α_ S' U (Pw k μ)).inv) M =
      (α_ S U M).hom ≫ real H (U ≫ M) ≫ (α_ S' U M).inv := by
  have e : real H (U ≫ M) = S ◁ (U ◁ pπ M μ ≫ (α_ _ _ _).inv) ≫
      real H ((U ≫ Pw k μ) ≫ piece M μ) ≫ S' ◁ ((α_ _ _ _).hom ≫ U ◁ pι M μ) := by
    symm
    rw [real_naturality, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp, hM, Bicategory.whiskerLeft_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
  rw [e, real_tensor H (U ≫ Pw k μ) (piece M μ)]
  exact coh_real_real (pπ M μ) (real H (U ≫ Pw k μ)) (pι M μ)

end Real

end Vmn

end CatSW
