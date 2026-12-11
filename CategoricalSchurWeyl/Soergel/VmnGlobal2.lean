/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLAdjunction2
public import CategoricalSchurWeyl.Soergel.VmnFunctor
public import CategoricalSchurWeyl.DoubleCentralizer.LocalFullness

/-!
# The second adjunction `E_i ⊣ F_i` on `𝒱_{m,n}` (Mathlib orientation; the paper's `F_i ⊣ E_i`)

Mirror image of `CatSW.Soergel.VmnGlobal`, built from the local second adjunction
`CatSW.KLLocal.adjunction2 : E_i(μ) ⊣ F_i(ν)` (KLAdjunction2.lean).

* Local shifted maps: `adj2Shift hs : Ep k i μ ν ⊣ Fp k i μ ν`, `cup2Shift` (degree
  `1 - (ν_i - ν_{i+1})`), `cap2Shift` (degree `1 + (μ_i - μ_{i+1})`).
* Global maps: `cup2Global i : 𝟙 ⟶ E_i ≫ F_i`, `cap2Global i : F_i ≫ E_i ⟶ 𝟙`,
  `adj2Global i : E_i ⊣ F_i` (via `sumPinchAdjunction` with source and target exchanged).
* Weight-local squares: `cup2Global_piece`, `cap2Global_piece`.
* Functor level: `RegularData.leftAdjFun` (a bicategorical adjunction `f ⊣ g` gives
  `(g ≫ -) ⊣ (f ≫ -)` on `𝒱`), `adj2Fun τ i : (D τ).F i ⊣ (D τ).E i`, its unit and counit
  `η2 τ i M : M ⟶ E_i F_i M`, `ε2 τ i M : F_i E_i M ⟶ M`, the triangle identities in the form of
  the hypotheses `htri₁`, `htri₂` of `local_fullness` (`htri₁_adj2`, `htri₂_adj2`), naturality, and
  compatibility with the right action of `𝓑` (`η2W_compat`, `ε2W_compat`: `CompatWith` for the
  weight families `η2W`, `ε2W`, and the `LinFamily` membership `η2W_mem_linFamily`,
  `ε2W_mem_linFamily`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

/-! ### Functor-level adjunction from a bicategorical adjunction -/

namespace RegularData

universe w' v u' w

variable {𝔖 : Type u'} [Bicategory.{w', v} 𝔖] {T pt : 𝔖} {I : Type*} {Λ : Type*}
  (R : RegularData 𝔖 T pt I Λ)

/-- A bicategorical adjunction `f ⊣ g` (unit `𝟙 ⟶ f ≫ g`, counit `g ≫ f ⟶ 𝟙`) between
1-morphisms `T ⟶ T` preserving `𝒱` gives the adjunction `(g ≫ -) ⊣ (f ≫ -)` on `𝒱`, with unit
`M ≅ 𝟙 ≫ M ⟶ (f ≫ g) ≫ M ≅ f ≫ g ≫ M` and counit `g ≫ f ≫ M ≅ (g ≫ f) ≫ M ⟶ 𝟙 ≫ M ≅ M`.
(`RegularData.adjFun` is the case `R.adj i`.) -/
@[simps]
def leftAdjFun {f g : T ⟶ T} (hf : ∀ M, R.PV M → R.PV (f ≫ M)) (hg : ∀ M, R.PV M → R.PV (g ≫ M))
    (adj : Bicategory.Adjunction f g) : R.leftFun g hg ⊣ R.leftFun f hf where
  unit :=
    { app M := ObjectProperty.homMk
        (X := M) (Y := (R.leftFun f hf).obj ((R.leftFun g hg).obj M))
        ((λ_ M.obj).inv ≫ adj.unit ▷ M.obj ≫ (α_ _ _ _).hom)
      naturality M N φ := by
        ext
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map]
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right] }
  counit :=
    { app M := ObjectProperty.homMk
        (X := (R.leftFun g hg).obj ((R.leftFun f hf).obj M)) (Y := M)
        ((α_ _ _ _).inv ≫ adj.counit ▷ M.obj ≫ (λ_ M.obj).hom)
      naturality M N φ := by
        ext
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map]
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality] }
  left_triangle_components M := by
    ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map,
      ObjectProperty.FullSubcategory.id_hom, leftFun_obj_obj]
    have h := adj.right_triangle
    calc _ = 𝟙 _ ⊗≫ (rightZigzag adj.unit adj.counit) ▷ M.obj ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h]; bicategory
  right_triangle_components M := by
    ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map,
      ObjectProperty.FullSubcategory.id_hom, leftFun_obj_obj]
    have h := adj.left_triangle
    calc _ = 𝟙 _ ⊗≫ (leftZigzag adj.unit adj.counit) ▷ M.obj ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h]; bicategory

end RegularData

namespace Vmn

open WeakComp GrBimod

/-! ### The local second adjunction with the grading shifts -/

section Local

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}

/-- The local second adjunction `E_i(μ){μ_{i+1} - 1} ⊣ F_i(ν){ν_i - 1}` (Mathlib orientation;
the paper's `F_i ⊣ E_i`), transported from `KLLocal.adjunction2` along the grading shifts. -/
noncomputable def adj2Shift (hs : StepRel i μ ν) :
    Bicategory.Adjunction (Ep k i μ ν) (Fp k i μ ν) :=
  adjunctionOfIso (KLLocal.adjunction2 (k := k) hs) (shiftIso (Bim k μ ν) _).symm
    (shiftIso (Bim k ν μ) _).symm

/-- The (shifted) second local cup `𝟙 ⟶ E_p ≫ F_p` (at the weight `ν`). -/
noncomputable abbrev cup2Shift (hs : StepRel i μ ν) : 𝟙 _ ⟶ Ep k i μ ν ≫ Fp k i μ ν :=
  (adj2Shift hs).unit

/-- The (shifted) second local cap `F_p ≫ E_p ⟶ 𝟙` (at the weight `μ`). -/
noncomputable abbrev cap2Shift (hs : StepRel i μ ν) : Fp k i μ ν ≫ Ep k i μ ν ⟶ 𝟙 _ :=
  (adj2Shift hs).counit

lemma cup2Shift_eq (hs : StepRel i μ ν) :
    cup2Shift (k := k) hs = KLLocal.cup2Local hs ≫ (shiftIso (Bim k μ ν) _).inv ▷ Bim k ν μ ≫
      Ep k i μ ν ◁ (shiftIso (Bim k ν μ) _).inv := rfl

lemma cap2Shift_eq (hs : StepRel i μ ν) :
    cap2Shift (k := k) hs = (shiftIso (Bim k ν μ) _).hom ▷ Ep k i μ ν ≫
      Bim k ν μ ◁ (shiftIso (Bim k μ ν) _).hom ≫ KLLocal.cap2Local hs := rfl

/-- The second cup `𝟙_ν ⟶ E F` has degree `1 - ⟨ν, α_i^∨⟩ = 1 - (ν_i - ν_{i+1})`. -/
lemma cup2Shift_isHomogeneous (hs : StepRel i μ ν) :
    (cup2Shift (k := k) hs).IsHomogeneous (1 - ((ν.1 i.castSucc : ℤ) - ν.1 i.succ)) := by
  have h1 := (KLLocal.cup2Local_isHomogeneous (k := k) hs).comp
    ((GrAlg.whiskerRight_isHomogeneous
      (shiftIso_inv_isHomogeneous (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)) (Bim k ν μ)).comp
      (GrAlg.whiskerLeft_isHomogeneous (Ep k i μ ν)
        (shiftIso_inv_isHomogeneous (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1))))
  have hμ : (μ.1 i.succ : ℤ) = ν.1 i.succ + 1 := by rw [hs.2.1]; push_cast; ring
  rw [cup2Shift_eq]
  convert h1 using 1
  rw [hμ]; ring

/-- The second cap `F E 1_μ ⟶ 1_μ` has degree `1 + ⟨μ, α_i^∨⟩ = 1 + (μ_i - μ_{i+1})`. -/
lemma cap2Shift_isHomogeneous (hs : StepRel i μ ν) :
    (cap2Shift (k := k) hs).IsHomogeneous (1 + ((μ.1 i.castSucc : ℤ) - μ.1 i.succ)) := by
  have h1 := ((GrAlg.whiskerRight_isHomogeneous
      (shiftIso_hom_isHomogeneous (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)) (Ep k i μ ν)).comp
    (GrAlg.whiskerLeft_isHomogeneous (Bim k ν μ)
      (shiftIso_hom_isHomogeneous (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)))).comp
    (KLLocal.cap2Local_isHomogeneous (k := k) hs)
  have hν : (ν.1 i.castSucc : ℤ) = μ.1 i.castSucc + 1 := by rw [hs.1]; push_cast; ring
  have hμ : (μ.1 i.succ : ℤ) = ν.1 i.succ + 1 := by rw [hs.2.1]; push_cast; ring
  rw [cap2Shift_eq]
  convert h1 using 1
  rw [hν, hμ]; ring

/-- The zigzag identity for `F_p` (right adjoint of the second adjunction). -/
lemma zigzagF2_shift (hs : StepRel i μ ν) :
    (ρ_ (Fp k i μ ν)).inv ≫ Fp k i μ ν ◁ cup2Shift hs ≫ (α_ _ _ _).inv ≫
      cap2Shift hs ▷ Fp k i μ ν ≫ (λ_ (Fp k i μ ν)).hom = 𝟙 _ :=
  adj_zigzag_right (adj2Shift hs)

/-- The zigzag identity for `E_p` (left adjoint of the second adjunction). -/
lemma zigzagE2_shift (hs : StepRel i μ ν) :
    (λ_ (Ep k i μ ν)).inv ≫ cup2Shift hs ▷ Ep k i μ ν ≫ (α_ _ _ _).hom ≫
      Ep k i μ ν ◁ cap2Shift hs ≫ (ρ_ (Ep k i μ ν)).hom = 𝟙 _ :=
  adj_zigzag_left (adj2Shift hs)

end Local

/-! ### The global second adjunction -/

section Global

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-- **The second unit** `𝟙 ⟶ E_i ≫ F_i` on `AA` (Mathlib orientation `E_i ⊣ F_i`; the paper's
`1 ⇒ F_i E_i` of `F_i ⊣ E_i`): on the summand `ν` of `𝟙`, the local cup `cup2Shift` of the step
ending at `ν` (zero if there is none), followed by the inclusion of the diagonal summand. -/
noncomputable def cup2Global (i : Fin n) : 𝟙 (AA k n m) ⟶ Ebimod k m i ≫ Fbimod k m i :=
  cupSum (A := RL k n m) (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => Fp k i p.1.1 p.1.2) (fun p => Ep k i p.1.1 p.1.2) (fun p => cup2Shift p.2)

/-- **The second counit** `F_i ≫ E_i ⟶ 𝟙` on `AA`: on the diagonal summands the local cap
`cap2Shift`, followed by the inclusion of `e_μ R^{L(μ)} e_μ` into `𝟙`. -/
noncomputable def cap2Global (i : Fin n) : Fbimod k m i ≫ Ebimod k m i ⟶ 𝟙 (AA k n m) :=
  capSum (A := RL k n m) (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => Fp k i p.1.1 p.1.2) (fun p => Ep k i p.1.1 p.1.2) (fun p => cap2Shift p.2)

/-- **The second adjunction** `E_i ⊣ F_i` in `GrAlg k` (Mathlib orientation; the paper's
`F_i ⊣ E_i`), with unit `cup2Global i` and counit `cap2Global i`: `sumPinchAdjunction` with the
roles of source and target of the steps exchanged. -/
noncomputable def adj2Global (i : Fin n) :
    Bicategory.Adjunction (Ebimod k m i) (Fbimod k m i) :=
  sumPinchAdjunction (A := RL k n m) (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => Fp k i p.1.1 p.1.2) (fun p => Ep k i p.1.1 p.1.2) (step_tgt_injective i)
    (fun p => adj2Shift p.2)

@[simp] lemma adj2Global_unit (i : Fin n) :
    (adj2Global (k := k) (m := m) i).unit = cup2Global i := rfl

@[simp] lemma adj2Global_counit (i : Fin n) :
    (adj2Global (k := k) (m := m) i).counit = cap2Global i := rfl

/-- The zigzag identity for `F_i` (second adjunction). -/
lemma zigzagF2_global (i : Fin n) :
    (ρ_ (Fbimod k m i)).inv ≫ Fbimod k m i ◁ cup2Global i ≫ (α_ _ _ _).inv ≫
      cap2Global i ▷ Fbimod k m i ≫ (λ_ (Fbimod k m i)).hom = 𝟙 _ :=
  adj_zigzag_right (adj2Global i)

/-- The zigzag identity for `E_i` (second adjunction). -/
lemma zigzagE2_global (i : Fin n) :
    (λ_ (Ebimod k m i)).inv ≫ cup2Global i ▷ Ebimod k m i ≫ (α_ _ _ _).hom ≫
      Ebimod k m i ◁ cap2Global i ≫ (ρ_ (Ebimod k m i)).hom = 𝟙 _ :=
  adj_zigzag_left (adj2Global i)

end Global

/-! ### Weight-local description of the second unit and counit -/

section Pieces

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}

/-- **The second counit on weight pieces**: on the piece of weight `μ` (`(μ, ν)` a step), the
map `F_i ≫ (E_i ≫ M) ⟶ M` is, under `FpieceIso` and `EpieceIso`, the map
`F_p ⊗ (E_p ⊗ M_μ) ≅ (F_p ⊗ E_p) ⊗ M_μ ⟶ M_μ` given by `cap2_p ▷ M_μ`. -/
lemma cap2Global_piece (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    GrBimod.whiskerLeft (Fp k i μ ν) (EpieceIso hs M).inv ≫
        (FpieceIso hs (Ebimod k m i ≫ M)).inv ≫
        pieceMap ((α_ (Fbimod k m i) (Ebimod k m i) M).inv ≫ cap2Global i ▷ M ≫ (λ_ M).hom) μ =
      (α_ (Fp k i μ ν) (Ep k i μ ν) (pc M μ)).inv ≫ cap2Shift hs ▷ pc M μ ≫
        (λ_ (pc M μ)).hom := by
  apply tensor_hom_ext₃_right
  intro f e q
  apply pieceVal_injective
  have hz := pieceVal_EpieceIso_inv_tmul hs M e q
  have hF := pieceVal_FpieceIso_inv_tmul hs (Ebimod k m i ≫ M) f
    ((EpieceIso hs M).inv.toLin (tmul e q))
  simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap, whiskerLeft_toLin_tmul]
  rw [hF, hz]
  have hcap := capSum_tmul_ιs (A := RL k n m) (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => Fp k i p.1.1 p.1.2) (fun p => Ep k i p.1.1 p.1.2) (fun p => cap2Shift p.2)
    ⟨(μ, ν), hs⟩ f e
  exact congrArg (fun z => M.lact z (pieceVal q)) hcap

/-- **The second unit on weight pieces**: on the piece of weight `ν` (`(μ, ν)` a step), the map
`M ⟶ E_i ≫ (F_i ≫ M)` is, under `EpieceIso` and `FpieceIso`, the map
`M_ν ≅ 𝟙 ≫ M_ν ⟶ (E_p ⊗ F_p) ⊗ M_ν ≅ E_p ⊗ (F_p ⊗ M_ν)` given by `cup2_p ▷ M_ν`. -/
lemma cup2Global_piece (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (λ_ (pc M ν)).inv ≫ cup2Shift hs ▷ pc M ν ≫ (α_ (Ep k i μ ν) (Fp k i μ ν) (pc M ν)).hom ≫
        GrBimod.whiskerLeft (Ep k i μ ν) (FpieceIso hs M).inv ≫
        (EpieceIso hs (Fbimod k m i ≫ M)).inv =
      pieceMap ((λ_ M).inv ≫ cup2Global i ▷ M ≫ (α_ (Ebimod k m i) (Fbimod k m i) M).hom) ν :=
  cupSum_piece (A := RL k n m) (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => Fp k i p.1.1 p.1.2) (fun p => Ep k i p.1.1 p.1.2) (fun p => cup2Shift p.2) M
    ⟨(μ, ν), hs⟩ (fun _ h => step_src_injective i h) (fun _ h => step_tgt_injective i h)

end Pieces

/-! ### The second adjunction on `𝒱_{m,n}` -/

section Functor

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **The second adjunction on `𝒱_{m,n}`**: `F_i ⊣ E_i` as functors (`F_i = Fbimod i ≫ -`,
`E_i = Ebimod i ≫ -`), induced by `adj2Global i`. -/
noncomputable def adj2Fun (i : Fin n) : (D τ).F i ⊣ (D τ).E i :=
  (regularData τ).leftAdjFun (fun _ h => h.E i) (fun _ h => h.F i) (adj2Global (k := k) i)

/-- The unit `M ⟶ E_i F_i M` of the second adjunction on `𝒱_{m,n}`. -/
noncomputable def η2 (i : Fin n) (M : Vcat k n m) : M ⟶ ((D τ).E i).obj (((D τ).F i).obj M) :=
  (adj2Fun τ i).unit.app M

/-- The counit `F_i E_i M ⟶ M` of the second adjunction on `𝒱_{m,n}`. -/
noncomputable def ε2 (i : Fin n) (M : Vcat k n m) : ((D τ).F i).obj (((D τ).E i).obj M) ⟶ M :=
  (adj2Fun τ i).counit.app M

@[simp] lemma η2_hom (i : Fin n) (M : Vcat k n m) :
    (η2 τ i M).hom =
      (λ_ M.obj).inv ≫ cup2Global i ▷ M.obj ≫ (α_ (Ebimod k m i) (Fbimod k m i) M.obj).hom :=
  rfl

@[simp] lemma ε2_hom (i : Fin n) (M : Vcat k n m) :
    (ε2 τ i M).hom =
      (α_ (Fbimod k m i) (Ebimod k m i) M.obj).inv ≫ cap2Global i ▷ M.obj ≫ (λ_ M.obj).hom :=
  rfl

/-- Naturality of `η2`. -/
@[reassoc]
lemma η2_naturality (i : Fin n) {M M' : Vcat k n m} (f : M ⟶ M') :
    η2 τ i M ≫ ((D τ).E i).map (((D τ).F i).map f) = f ≫ η2 τ i M' :=
  ((adj2Fun τ i).unit.naturality f).symm

/-- Naturality of `ε2`. -/
@[reassoc]
lemma ε2_naturality (i : Fin n) {M M' : Vcat k n m} (f : M ⟶ M') :
    ((D τ).F i).map (((D τ).E i).map f) ≫ ε2 τ i M' = ε2 τ i M ≫ f :=
  (adj2Fun τ i).counit.naturality f

/-- **Triangle identity** `F_i M → F_i E_i F_i M → F_i M` (hypothesis `htri₁` of
`local_fullness`, with `η' i lam M h := η2 τ i M`, `ε' i lam M h := ε2 τ i M`). -/
lemma htri₁_adj2 (i : Fin n) (M : Vcat k n m) :
    ((D τ).F i).map (η2 τ i M) ≫ ε2 τ i (((D τ).F i).obj M) = 𝟙 _ :=
  (adj2Fun τ i).left_triangle_components M

/-- **Triangle identity** `E_i M → E_i F_i E_i M → E_i M` (hypothesis `htri₂` of
`local_fullness`). -/
lemma htri₂_adj2 (i : Fin n) (M : Vcat k n m) :
    η2 τ i (((D τ).E i).obj M) ≫ ((D τ).E i).map (ε2 τ i M) = 𝟙 _ :=
  (adj2Fun τ i).right_triangle_components M

/-- The weight family `1 ⇒ E_i F_i` of the second unit (as needed for `η'` in
`local_fullness`). -/
noncomputable def η2W (i : Fin n) (lam : Wt n) :
    WtFamily (D τ) lam .one (.comp (.E i) (.F i)) :=
  fun M _ => η2 τ i M

/-- The weight family `F_i E_i ⇒ 1` of the second counit (as needed for `ε'` in
`local_fullness`). -/
noncomputable def ε2W (i : Fin n) (lam : Wt n) :
    WtFamily (D τ) lam (.comp (.F i) (.E i)) .one :=
  fun M _ => ε2 τ i M

/-- The triangle identities in exactly the form of the hypotheses `htri₁`, `htri₂` of
`local_fullness` (for any `hE`, `hF`). -/
theorem htri_adj2 (hE : ∀ i lam M, (D τ).wt lam M → (D τ).wt (lam + α i) (((D τ).E i).obj M))
    (hF : ∀ i lam M, (D τ).wt lam M → (D τ).wt (lam - α i) (((D τ).F i).obj M)) :
    (∀ i lam M (h : (D τ).wt lam M),
      ((D τ).F i).map (η2W τ i lam M h) ≫
        ε2W τ i (lam - α i) (((D τ).F i).obj M) (hF i lam M h) = 𝟙 _) ∧
    (∀ i lam M (h : (D τ).wt lam M),
      η2W τ i (lam + α i) (((D τ).E i).obj M) (hE i lam M h) ≫
        ((D τ).E i).map (ε2W τ i lam M h) = 𝟙 _) :=
  ⟨fun i _ M _ => htri₁_adj2 τ i M, fun i _ M _ => htri₂_adj2 τ i M⟩

lemma η2W_isNatural (i : Fin n) (lam : Wt n) : (η2W τ i lam).IsNatural :=
  fun _ _ _ _ f => η2_naturality τ i f

lemma ε2W_isNatural (i : Fin n) (lam : Wt n) : (ε2W τ i lam).IsNatural :=
  fun _ _ _ _ f => (ε2_naturality τ i f).symm

/-- The isomorphism `ζ'_i` of `Φ(B)` (the inverse of the mate of `ζ_i`) is the associator. -/
lemma Φ_obj_ζ'_hom_app_hom (B : Bcat k m) (i : Fin n) (M : Vcat k n m) :
    ((((Φ τ).obj B).ζ' i).hom.app M).hom = (α_ (Fbimod k m i) M.obj B.obj).inv := by
  have h1 : (((Φ τ).obj B).ζ' i).hom.app M ≫ (((Φ τ).obj B).mate i).app M = 𝟙 _ := by
    simp only [StrEquivEnd.ζ', Iso.symm_hom, asIso_inv]
    rw [← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app]
  have h2 := ((regularData τ).commutingAction (k := k)).mate_obj_app
    (show (regularData τ).ℬ from B) i M
  have h3 := congrArg (fun f => f.hom) h1
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom] at h3
  erw [h2] at h3
  exact (Iso.comp_hom_eq_id (α_ (Fbimod k m i) M.obj B.obj)).1 h3

/-- **Compatibility of the second unit with the right action of `𝓑`**: for every `B`, the family
`η2W` commutes with `Φ(B) = (- ≫ B, ζ^B)` (`StrEquivEnd.CompatWith`). -/
theorem η2W_compat (i : Fin n) (lam : Wt n) (B : Bcat k m) :
    ((Φ τ).obj B).CompatWith (η2W τ i lam) := by
  intro M h
  rw [StrEquivEnd.ζW_one_hom_app, StrEquivEnd.ζW_comp_hom_app]
  refine (Category.id_comp _).trans ?_
  ext
  have key : (((D τ).E i).map ((((Φ τ).obj B).ζ' i).hom.app M)).hom =
      Ebimod k m i ◁ (α_ (Fbimod k m i) M.obj B.obj).inv := by
    rw [D_E_map_hom, Φ_obj_ζ'_hom_app_hom]; rfl
  change (η2 τ i M).hom ▷ B.obj = (η2 τ i (((Φ τ).obj B).G.obj M)).hom ≫
    (((D τ).E i).map ((((Φ τ).obj B).ζ' i).hom.app M)).hom ≫
      ((((Φ τ).obj B).ζ i).hom.app (((D τ).F i).obj M)).hom
  rw [key, Φ_obj_ζ_hom_app_hom, η2_hom, η2_hom]
  dsimp only [Φ_obj_G_obj_obj, D_F_obj_obj]
  bicategory

/-- **Compatibility of the second counit with the right action of `𝓑`**. -/
theorem ε2W_compat (i : Fin n) (lam : Wt n) (B : Bcat k m) :
    ((Φ τ).obj B).CompatWith (ε2W τ i lam) := by
  intro M h
  rw [StrEquivEnd.ζW_one_hom_app, StrEquivEnd.ζW_comp_hom_app]
  refine Eq.trans ?_ (Category.comp_id _)
  ext
  have key : ((((Φ τ).obj B).ζ' i).hom.app (((D τ).E i).obj M)).hom =
      (α_ (Fbimod k m i) (Ebimod k m i ≫ M.obj) B.obj).inv :=
    Φ_obj_ζ'_hom_app_hom τ B i _
  change (((D τ).F i).map ((((Φ τ).obj B).ζ i).hom.app M)).hom ≫
      ((((Φ τ).obj B).ζ' i).hom.app (((D τ).E i).obj M)).hom ≫ (ε2 τ i M).hom ▷ B.obj =
    (ε2 τ i (((Φ τ).obj B).G.obj M)).hom
  rw [key, D_F_map_hom, Φ_obj_ζ_hom_app_hom, ε2_hom, ε2_hom]
  dsimp only [Φ_obj_G_obj_obj, D_E_obj_obj]
  bicategory

/-- `η2W` is a `𝒢`-linear family for `𝒢 = range Φ`. -/
theorem η2W_mem_linFamily (i : Fin n) (lam : Wt n) :
    η2W τ i lam ∈ LinFamily (Set.range (Φ τ).obj) lam _ _ :=
  ⟨η2W_isNatural τ i lam, by rintro _ ⟨B, rfl⟩; exact η2W_compat τ i lam B⟩

/-- `ε2W` is a `𝒢`-linear family for `𝒢 = range Φ`. -/
theorem ε2W_mem_linFamily (i : Fin n) (lam : Wt n) :
    ε2W τ i lam ∈ LinFamily (Set.range (Φ τ).obj) lam _ _ :=
  ⟨ε2W_isNatural τ i lam, by rintro _ ⟨B, rfl⟩; exact ε2W_compat τ i lam B⟩

end Functor

end Vmn

end CatSW
