/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLAdjunction
public import CategoricalSchurWeyl.Soergel.VmnObjects

/-!
# The global Khovanov–Lauda 2-morphisms on `𝒱_{m,n}` (paper, §5.2)

* Generalities: `adjunctionOfIso` (transport of a bicategorical adjunction along isomorphisms),
  `adj_zigzag_left/right`, `leftTriangle_of_zigzag`, `rightTriangle_of_zigzag`.
* Sums of pinched adjunctions over `∏ A` (`sp a b X = ⨁ e_{a s} X_s e_{b s}`): `cupSum`, `capSum`,
  the zigzags `sumPinch_zigzagE/F` and `sumPinchAdjunction` (for `b` injective).
* Local shifted maps: `Ep`, `Fp` (the summands of `Ebimod`, `Fbimod`), `dotShift` (degree 2),
  `adjShift`, `cupShift` (degree `1 + μ_i - μ_{i+1}`), `capShift` (degree `1 - (ν_i - ν_{i+1})`).
* Global maps: `xGlobal i` (degree 2), `cupGlobal i`, `capGlobal i`, `adjGlobal i : F_i ⊣ E_i`.
* Weight-local description: `xGlobal_piece`, `cupGlobal_piece`, `capGlobal_piece`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

/-! ### Generalities on adjunctions in a bicategory -/

section AdjGeneral

universe w v u'

variable {B : Type u'} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- The left triangle identity of an adjunction, written out without `⊗≫`. -/
lemma adj_zigzag_left (adj : Bicategory.Adjunction f g) :
    (λ_ f).inv ≫ adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = 𝟙 f := by
  calc _ = (λ_ f).inv ≫ leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom := by
          simp [leftZigzag, bicategoricalComp]
    _ = 𝟙 f := by rw [adj.left_triangle]; simp

/-- The right triangle identity of an adjunction, written out without `⊗≫`. -/
lemma adj_zigzag_right (adj : Bicategory.Adjunction f g) :
    (ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom = 𝟙 g := by
  calc _ = (ρ_ g).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ g).hom := by
          simp [rightZigzag, bicategoricalComp]
    _ = 𝟙 g := by rw [adj.right_triangle]; simp

lemma leftTriangle_of_zigzag {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : (λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f) :
    leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv := by
  calc _ = (λ_ f).hom ≫ ((λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom) ≫
        (ρ_ f).inv := by simp [leftZigzag, bicategoricalComp]
    _ = _ := by rw [h, Category.id_comp]

lemma rightTriangle_of_zigzag {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : (ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom = 𝟙 g) :
    rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  calc _ = (ρ_ g).hom ≫ ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom) ≫
        (λ_ g).inv := by simp [rightZigzag, bicategoricalComp]
    _ = _ := by rw [h, Category.id_comp]

/-- Transport of an adjunction `f ⊣ g` along isomorphisms `f ≅ f'`, `g ≅ g'`: the unit is
`η ≫ (e₁ ⋆ e₂)`, the counit `(e₂⁻¹ ⋆ e₁⁻¹) ≫ ε`. -/
@[simps]
def adjunctionOfIso (adj : Bicategory.Adjunction f g) (e₁ : f ≅ f') (e₂ : g ≅ g') :
    Bicategory.Adjunction f' g' where
  unit := adj.unit ≫ e₁.hom ▷ g ≫ f' ◁ e₂.hom
  counit := e₂.inv ▷ f' ≫ g ◁ e₁.inv ≫ adj.counit
  left_triangle := by
    apply leftTriangle_of_zigzag
    rw [← cancel_epi e₁.hom]
    have h := adj_zigzag_left adj
    calc _ = e₁.hom ≫ (λ_ f').inv ≫ (adj.unit ≫ e₁.hom ▷ g ≫ f' ◁ e₂.hom) ▷ f' ≫
          (α_ f' g' f').hom ≫ f' ◁ (e₂.inv ▷ f' ≫ g ◁ e₁.inv ≫ adj.counit) ≫ (ρ_ f').hom := rfl
      _ = ((λ_ f).inv ≫ adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom) ≫
            e₁.hom := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
            whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
            ← whiskerLeft_comp_assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp,
            Iso.hom_inv_id, whiskerLeft_id, Category.comp_id, associator_naturality_middle_assoc,
            ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
            whiskerLeft_id, Category.id_comp, associator_naturality_left_assoc,
            ← whisker_exchange_assoc, rightUnitor_naturality]
      _ = _ := by rw [h]; simp
  right_triangle := by
    apply rightTriangle_of_zigzag
    rw [← cancel_epi e₂.hom]
    have h := adj_zigzag_right adj
    calc _ = e₂.hom ≫ (ρ_ g').inv ≫ g' ◁ (adj.unit ≫ e₁.hom ▷ g ≫ f' ◁ e₂.hom) ≫
          (α_ g' f' g').inv ≫ (e₂.inv ▷ f' ≫ g ◁ e₁.inv ≫ adj.counit) ▷ g' ≫ (λ_ g').hom := rfl
      _ = ((ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom) ≫
            e₂.hom := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            ← whisker_exchange_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, id_whiskerRight,
            Category.id_comp, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
            ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, Category.id_comp,
            whisker_exchange_assoc, leftUnitor_naturality]
      _ = _ := by rw [h]; simp

end AdjGeneral

namespace Vmn

/-! ### Linear structure on 2-morphisms, on elements -/

section Lin

variable {k : Type u} [CommRing k] {A B : GrAlg k} {M N : A ⟶ B}

@[simp] lemma sum₂_toLin {κ : Type*} (s : Finset κ) (f : κ → (M ⟶ N)) :
    (∑ i ∈ s, f i).toLin = ∑ i ∈ s, (f i).toLin :=
  GrBimod.sum_toLin' (M := M) (N := N) s f

@[simp] lemma zero₂_toLin : (0 : M ⟶ N).toLin = 0 := rfl

@[simp] lemma add₂_toLin (f g : M ⟶ N) : (f + g).toLin = f.toLin + g.toLin := rfl

@[simp] lemma smul₂_toLin (c : k) (f : M ⟶ N) : (c • f).toLin = c • f.toLin := rfl

end Lin

/-! ### Sums of pinched adjunctions -/

section SumPinch

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → GrAlg k}
  {S : Type} [Fintype S] [DecidableEq S] (a b : S → ι)
  (X : ∀ s, A (a s) ⟶ A (b s)) (Y : ∀ s, A (b s) ⟶ A (a s))

open GrBimod

variable (A) in
/-- `pinch` as a 1-morphism of the bicategory `GrAlg k`. -/
noncomputable abbrev pin (i j : ι) (Z : A i ⟶ A j) : GrAlg.pi A ⟶ GrAlg.pi A := pinch A i j Z

/-- `sumPinch` as a 1-morphism of the bicategory `GrAlg k`. -/
noncomputable abbrev sp (a b : S → ι) (X : ∀ s, A (a s) ⟶ A (b s)) :
    GrAlg.pi A ⟶ GrAlg.pi A :=
  sumPinch (A := A) a b X

/-- The projection `𝟙 (∏ A) ⟶ e_j (𝟙 A_j) e_j`. -/
noncomputable def unitOut (j : ι) : 𝟙 (GrAlg.pi A) ⟶ pin A j j (𝟙 (A j)) :=
  (regularPiIso A).hom ≫ directSumπ (fun i => pinch A i i (regular' (A i))) j

/-- The inclusion `e_j (𝟙 A_j) e_j ⟶ 𝟙 (∏ A)`. -/
noncomputable def unitIn (j : ι) : pin A j j (𝟙 (A j)) ⟶ 𝟙 (GrAlg.pi A) :=
  directSumι (fun i => pinch A i i (regular' (A i))) j ≫ (regularPiIso A).inv

@[simp] lemma unitOut_apply (j : ι) (u : GrAlg.pi A) : (unitOut (A := A) j).toLin u = u j := rfl

@[simp] lemma unitIn_apply (j : ι) (c : A j) :
    (unitIn (A := A) j).toLin c = GrAlg.pi.single A j c := rfl

/-- The inclusion of the diagonal summand `e_{b s} (Y_s ⊗ X_s) e_{b s}` into
`(⨁ e_{b s} Y_s e_{a s}) ⊗ (⨁ e_{a s} X_s e_{b s})`. -/
noncomputable def diagIn (s : S) : pin A (b s) (b s) (Y s ≫ X s) ⟶ sp b a Y ≫ sp a b X :=
  (pinchTensorIso (Y s) (X s)).inv ≫
    tensorHom (directSumι (fun s => pinch A (b s) (a s) (Y s)) s)
      (directSumι (fun s => pinch A (a s) (b s) (X s)) s)

/-- The projection of `(⨁ e_{a s} X_s e_{b s}) ⊗ (⨁ e_{b s} Y_s e_{a s})` onto the diagonal
summand `e_{a s} (X_s ⊗ Y_s) e_{a s}`. -/
noncomputable def diagOut (s : S) : sp a b X ≫ sp b a Y ⟶ pin A (a s) (a s) (X s ≫ Y s) :=
  tensorHom (directSumπ (fun s => pinch A (a s) (b s) (X s)) s)
      (directSumπ (fun s => pinch A (b s) (a s) (Y s)) s) ≫
    (pinchTensorIso (X s) (Y s)).hom

lemma diagIn_tmul (s : S) (y : Y s) (x : X s) :
    (diagIn a b X Y s).toLin (tmul y x) =
      tmul (M := sp b a Y) (N := sp a b X) (Pi.single s y) (Pi.single s x) := rfl

lemma diagOut_tmul (s : S) (x : sp a b X) (y : sp b a Y) :
    (diagOut a b X Y s).toLin (tmul (M := sp a b X) (N := sp b a Y) x y) =
      (tmul (x s) (y s) : tensor (X s) (Y s)) := rfl

/-- The global unit: the sum of the local units on the diagonal summands. -/
noncomputable def cupSum (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s) :
    𝟙 (GrAlg.pi A) ⟶ sp b a Y ≫ sp a b X :=
  ∑ s, unitOut (b s) ≫ pinchMap (η s) ≫ diagIn a b X Y s

/-- The global counit: the sum of the local counits on the diagonal summands. -/
noncomputable def capSum (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s))) :
    sp a b X ≫ sp b a Y ⟶ 𝟙 (GrAlg.pi A) :=
  ∑ s, diagOut a b X Y s ≫ pinchMap (ε s) ≫ unitIn (a s)

lemma cupSum_one (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s) :
    (cupSum a b X Y η).toLin (1 : GrAlg.pi A) =
      ∑ s, (diagIn a b X Y s).toLin ((η s).toLin (1 : A (b s))) := by
  simp only [cupSum, sum₂_toLin, LinearMap.sum_apply]
  rfl

lemma capSum_tmul (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s))) (x : sp a b X) (y : sp b a Y) :
    (capSum a b X Y ε).toLin (tmul (M := sp a b X) (N := sp b a Y) x y) =
      ∑ s, GrAlg.pi.single A (a s) ((ε s).toLin (tmul (x s) (y s))) := by
  simp only [capSum, sum₂_toLin, LinearMap.sum_apply]
  rfl

/-- The inclusion of the summand `s` into `⨁ e_{a s} X_s e_{b s}`. -/
noncomputable def ιs (a b : S → ι) (X : ∀ s, A (a s) ⟶ A (b s)) (s : S) :
    pin A (a s) (b s) (X s) ⟶ sp a b X :=
  directSumι (fun s => pinch A (a s) (b s) (X s)) s

/-- The projection of `⨁ e_{a s} X_s e_{b s}` onto the summand `s`. -/
noncomputable def πs (a b : S → ι) (X : ∀ s, A (a s) ⟶ A (b s)) (s : S) :
    sp a b X ⟶ pin A (a s) (b s) (X s) :=
  directSumπ (fun s => pinch A (a s) (b s) (X s)) s

lemma ιs_apply (s : S) (x0 : pin A (a s) (b s) (X s)) (s' : S) :
    ((ιs a b X s).toLin x0 : ∀ s, X s) s' = (Pi.single s x0 : ∀ s, X s) s' := rfl

lemma ιs_apply_self (s : S) (x0 : pin A (a s) (b s) (X s)) :
    ((ιs a b X s).toLin x0 : ∀ s, X s) s = x0 := Pi.single_eq_same _ _

lemma ιs_apply_ne {s s' : S} (h : s' ≠ s) (x0 : pin A (a s) (b s) (X s)) :
    ((ιs a b X s).toLin x0 : ∀ s, X s) s' = 0 := Pi.single_eq_of_ne h _

lemma diagIn_tmul' (s : S) (y : Y s) (x : X s) :
    (diagIn a b X Y s).toLin (tmul y x) =
      tmul (M := sp b a Y) (N := sp a b X) ((ιs b a Y s).toLin y) ((ιs a b X s).toLin x) := rfl

variable {b} in
/-- An element of the summand `s` of `⨁ e_{a s} X_s e_{b s}` is fixed by `e_{b s}` on the right. -/
lemma ιs_ract_idem (s : S) (x0 : pin A (a s) (b s) (X s)) :
    (sp a b X).ract (GrAlg.pi.idem A (b s)) ((ιs a b X s).toLin x0) = (ιs a b X s).toLin x0 := by
  rw [← Hom.map_ract]
  exact congrArg _ (pinch_ract_idem _ _)

variable {a} in
lemma ιs_lact_idem (s : S) (y0 : pin A (b s) (a s) (Y s)) :
    (sp b a Y).lact (GrAlg.pi.idem A (b s)) ((ιs b a Y s).toLin y0) = (ιs b a Y s).toLin y0 := by
  rw [← Hom.map_lact]
  exact congrArg _ (pinch_lact_idem _ _)

/-- Off-diagonal terms vanish: `ι_s x ⊗ ι_{s'}(t) = 0` for `s ≠ s'` (as `b` is injective). -/
lemma tmul_ιs_diagIn_eq_zero (hb : Function.Injective b) {s s' : S} (h : s ≠ s')
    (x0 : pin A (a s) (b s) (X s)) (t : pin A (b s') (b s') (Y s' ≫ X s')) :
    tmul (M := sp a b X) (N := sp b a Y ≫ sp a b X) ((ιs a b X s).toLin x0)
      ((diagIn a b X Y s').toLin t) = 0 := by
  rw [← ιs_ract_idem a X s x0, tmul_ract]
  have : (sp b a Y ≫ sp a b X).lact (GrAlg.pi.idem A (b s)) ((diagIn a b X Y s').toLin t) = 0 := by
    rw [← Hom.map_lact]
    have h0 : (pin A (b s') (b s') (Y s' ≫ X s')).lact (GrAlg.pi.idem A (b s)) t = 0 := by
      rw [pinch_lact_apply, GrAlg.pi.idem_apply_ne (fun e => h (hb e).symm), map_zero]
      rfl
    rw [h0]
    exact map_zero _
  rw [this, tmul_zero_right]

lemma tmul_diagIn_ιs_eq_zero (hb : Function.Injective b) {s s' : S} (h : s ≠ s')
    (y0 : pin A (b s) (a s) (Y s)) (t : pin A (b s') (b s') (Y s' ≫ X s')) :
    tmul (M := sp b a Y ≫ sp a b X) (N := sp b a Y)
      ((diagIn a b X Y s').toLin t) ((ιs b a Y s).toLin y0) = 0 := by
  rw [← ιs_lact_idem b Y s y0, ← tmul_ract]
  have : (sp b a Y ≫ sp a b X).ract (GrAlg.pi.idem A (b s)) ((diagIn a b X Y s').toLin t) = 0 := by
    rw [← Hom.map_ract]
    have h0 : (pin A (b s') (b s') (Y s' ≫ X s')).ract (GrAlg.pi.idem A (b s)) t = 0 := by
      rw [pinch_ract_apply, GrAlg.pi.idem_apply_ne (fun e => h (hb e).symm), map_zero]
      rfl
    rw [h0]
    exact map_zero _
  rw [this, tmul_zero_left]

lemma ιs_πs_self (s : S) : ιs a b X s ≫ πs a b X s = 𝟙 _ := directSum_ι_π_self _ s

lemma ιs_πs_ne {s s' : S} (h : s ≠ s') : ιs a b X s ≫ πs a b X s' = 0 := directSum_ι_π_ne _ h

lemma tensorHom_ιs_diagOut_self (s : S) :
    tensorHom (ιs a b X s) (ιs b a Y s) ≫ diagOut a b X Y s = (pinchTensorIso (X s) (Y s)).hom := by
  rw [diagOut, ← Category.assoc, ← tensorHom_comp]
  erw [ιs_πs_self a b X s, ιs_πs_self b a Y s, tensorHom_id]
  exact Category.id_comp _

lemma tensorHom_ιs_diagOut_ne {s s' : S} (h : s ≠ s') {N : GrBimod (GrAlg.pi A) (GrAlg.pi A)}
    (g : N ⟶ sp b a Y) :
    tensorHom (ιs a b X s) g ≫ diagOut a b X Y s' = 0 := by
  rw [diagOut, ← Category.assoc, ← tensorHom_comp]
  erw [ιs_πs_ne a b X h, tensorHom_zero_left]
  exact Limits.zero_comp

/-- The global counit on the diagonal summand `(s, s)` is the local counit. -/
lemma tensorHom_ιs_capSum (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s))) (s : S) :
    tensorHom (ιs a b X s) (ιs b a Y s) ≫ capSum a b X Y ε =
      (pinchTensorIso (X s) (Y s)).hom ≫ pinchMap (ε s) ≫ unitIn (a s) := by
  rw [capSum, Preadditive.comp_sum, Finset.sum_eq_single s]
  · rw [← Category.assoc, tensorHom_ιs_diagOut_self]
  · intro s' _ hs'
    rw [← Category.assoc, tensorHom_ιs_diagOut_ne a b X Y (Ne.symm hs'), Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma capSum_tmul_ιs (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s))) (s : S) (x0 : pin A (a s) (b s) (X s))
    (y0 : pin A (b s) (a s) (Y s)) :
    (capSum a b X Y ε).toLin
        (tmul (M := sp a b X) (N := sp b a Y) ((ιs a b X s).toLin x0) ((ιs b a Y s).toLin y0)) =
      GrAlg.pi.single A (a s) ((ε s).toLin (tmul (M := X s) (N := Y s) x0 y0)) :=
  congrArg (fun f => Hom.toLin f (tmul (M := pin A (a s) (b s) (X s))
    (N := pin A (b s) (a s) (Y s)) x0 y0)) (tensorHom_ιs_capSum a b X Y ε s)

variable {a b X} in
lemma lact_single_ιs (s : S) (r : A (a s)) (x1 : pin A (a s) (b s) (X s)) :
    (sp a b X).lact (GrAlg.pi.single A (a s) r) ((ιs a b X s).toLin x1) =
      (ιs a b X s).toLin ((X s).lact r x1) := by
  rw [← Hom.map_lact]
  congr 1
  show (X s).lact (GrAlg.pi.single A (a s) r (a s)) x1 = _
  rw [GrAlg.pi.single_apply_self]

/-- The global chain `α⁻¹ ≫ ε ▷ E ≫ λ` on the diagonal summand is the local one. -/
lemma chainE (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s))) (s : S) :
    tensorHom (ιs a b X s) (tensorHom (ιs b a Y s) (ιs a b X s)) ≫
        ((α_ (sp a b X) (sp b a Y) (sp a b X)).inv ≫ capSum a b X Y ε ▷ sp a b X ≫
        (λ_ (sp a b X)).hom) =
      GrBimod.whiskerLeft (pin A (a s) (b s) (X s)) (pinchTensorIso (Y s) (X s)).hom ≫
        (pinchTensorIso (X s) (Y s ≫ X s)).hom ≫
        pinchMap ((α_ (X s) (Y s) (X s)).inv ≫ ε s ▷ X s ≫ (λ_ (X s)).hom) ≫ ιs a b X s := by
  apply tensor_hom_ext₃_right
  intro x0 y x1
  have hB := capSum_tmul_ιs a b X Y ε s x0 y
  simp only [comp_toLin, LinearMap.comp_apply, tensorHom_toLin_tmul]
  rw [GrAlg.associator_inv_toLin_tmul, GrAlg.whiskerRight_toLin_tmul, hB,
    GrAlg.leftUnitor_hom_toLin_tmul, lact_single_ιs]
  rw [GrBimod.whiskerLeft_toLin_tmul]
  rfl

lemma whisker_ιs_diagIn_ne (hb : Function.Injective b) {s s' : S} (h : s ≠ s') :
    pin A (a s) (b s) (X s) ◁ diagIn a b X Y s' ≫ ιs a b X s ▷ (sp b a Y ≫ sp a b X) = 0 :=
  (tensorHom_def' _ _).symm.trans (tensor_hom_ext fun x0 t =>
    tmul_ιs_diagIn_eq_zero a b X Y hb h x0 t)

lemma whisker_ιs_diagIn_self (s : S) :
    pin A (a s) (b s) (X s) ◁ diagIn a b X Y s ≫ ιs a b X s ▷ (sp b a Y ≫ sp a b X) =
      GrBimod.whiskerLeft (pin A (a s) (b s) (X s)) (pinchTensorIso (Y s) (X s)).inv ≫
        tensorHom (ιs a b X s) (tensorHom (ιs b a Y s) (ιs a b X s)) :=
  (tensorHom_def' _ _).symm.trans (tensor_hom_ext fun _ _ => rfl)

omit [Fintype S] [DecidableEq S] in
lemma unitStepE (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s) (s : S) :
    (ρ_ (pin A (a s) (b s) (X s))).inv ≫
        pin A (a s) (b s) (X s) ◁ (unitOut (b s) ≫ pinchMap (η s)) ≫
        (pinchTensorIso (X s) (Y s ≫ X s)).hom =
      pinchMap ((ρ_ (X s)).inv ≫ X s ◁ η s) :=
  hom_ext_apply fun _ => rfl

lemma whiskerLeft_sum₂ {B C D : GrAlg k} (M : B ⟶ C) {N N' : C ⟶ D} {κ : Type*} (t : Finset κ)
    (f : κ → (N ⟶ N')) : M ◁ (∑ i ∈ t, f i) = ∑ i ∈ t, M ◁ f i :=
  GrBimod.whiskerLeft_sum M t f

lemma whiskerRight_sum₂ {B C D : GrAlg k} {M M' : B ⟶ C} (N : C ⟶ D) {κ : Type*} (t : Finset κ)
    (f : κ → (M ⟶ M')) : (∑ i ∈ t, f i) ▷ N = ∑ i ∈ t, f i ▷ N :=
  GrBimod.whiskerRight_sum N t f

/-- **Zigzag for `⨁ e_{a s} X_s e_{b s}`**, from the local zigzags (`b` injective). -/
theorem sumPinch_zigzagE (hb : Function.Injective b) (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s)
    (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s)))
    (h : ∀ s, (ρ_ (X s)).inv ≫ X s ◁ η s ≫ (α_ (X s) (Y s) (X s)).inv ≫ ε s ▷ X s ≫
      (λ_ (X s)).hom = 𝟙 (X s)) :
    (ρ_ (sp a b X)).inv ≫ sp a b X ◁ cupSum a b X Y η ≫ (α_ (sp a b X) (sp b a Y) (sp a b X)).inv ≫
      capSum a b X Y ε ▷ sp a b X ≫ (λ_ (sp a b X)).hom = 𝟙 (sp a b X) := by
  apply directSum_hom_ext
  intro s
  change ιs a b X s ≫ _ = ιs a b X s ≫ _
  rw [Category.comp_id, ← Category.assoc, rightUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (ιs a b X s ▷ 𝟙 _), ← Bicategory.whisker_exchange, Category.assoc, cupSum,
    whiskerLeft_sum₂, Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single s]
  · have hc := chainE a b X Y ε s
    have hu := unitStepE a b X Y η s
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% whisker_ιs_diagIn_self, hc]
    have hcancel : GrBimod.whiskerLeft (pin A (a s) (b s) (X s)) (pinchTensorIso (Y s) (X s)).inv ≫
        GrBimod.whiskerLeft (pin A (a s) (b s) (X s)) (pinchTensorIso (Y s) (X s)).hom = 𝟙 _ := by
      rw [← GrBimod.whiskerLeft_comp, Iso.inv_hom_id, GrBimod.whiskerLeft_id]
    rw [reassoc_of% hcancel]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc] at hu
    rw [reassoc_of% hu, ← Category.assoc, ← pinchMap_comp]
    simp only [Category.assoc]
    rw [h s, pinchMap_id, Category.id_comp]
  · intro s' _ hs'
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% whisker_ιs_diagIn_ne a b X Y hb (Ne.symm hs')]
    simp
  · intro h; exact absurd (Finset.mem_univ s) h

variable {a b Y} in
lemma ract_single_ιs (s : S) (r : A (a s)) (y1 : pin A (b s) (a s) (Y s)) :
    (sp b a Y).ract (GrAlg.pi.single A (a s) r) ((ιs b a Y s).toLin y1) =
      (ιs b a Y s).toLin ((Y s).ract r y1) := by
  rw [← Hom.map_ract]
  congr 1
  show (Y s).ract (GrAlg.pi.single A (a s) r (a s)) y1 = _
  rw [GrAlg.pi.single_apply_self]

/-- The global chain `α ≫ F ◁ ε ≫ ρ` on the diagonal summand is the local one. -/
lemma chainF (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s))) (s : S) :
    tensorHom (tensorHom (ιs b a Y s) (ιs a b X s)) (ιs b a Y s) ≫
        ((α_ (sp b a Y) (sp a b X) (sp b a Y)).hom ≫ sp b a Y ◁ capSum a b X Y ε ≫
        (ρ_ (sp b a Y)).hom) =
      GrBimod.whiskerRight (pin A (b s) (a s) (Y s)) (pinchTensorIso (Y s) (X s)).hom ≫
        (pinchTensorIso (Y s ≫ X s) (Y s)).hom ≫
        pinchMap ((α_ (Y s) (X s) (Y s)).hom ≫ Y s ◁ ε s ≫ (ρ_ (Y s)).hom) ≫ ιs b a Y s := by
  apply tensor_hom_ext₃_left
  intro y x1 y1
  have hB := capSum_tmul_ιs a b X Y ε s x1 y1
  simp only [comp_toLin, LinearMap.comp_apply, tensorHom_toLin_tmul]
  rw [GrAlg.associator_hom_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, hB,
    GrAlg.rightUnitor_hom_toLin_tmul, ract_single_ιs]
  rw [GrBimod.whiskerRight_toLin_tmul]
  rfl

lemma whisker_diagIn_ιs_ne (hb : Function.Injective b) {s s' : S} (h : s ≠ s') :
    diagIn a b X Y s' ▷ pin A (b s) (a s) (Y s) ≫ (sp b a Y ≫ sp a b X) ◁ ιs b a Y s = 0 :=
  (GrBimod.tensorHom_def _ _).symm.trans (tensor_hom_ext fun t y0 =>
    tmul_diagIn_ιs_eq_zero a b X Y hb h y0 t)

lemma whisker_diagIn_ιs_self (s : S) :
    diagIn a b X Y s ▷ pin A (b s) (a s) (Y s) ≫ (sp b a Y ≫ sp a b X) ◁ ιs b a Y s =
      GrBimod.whiskerRight (pin A (b s) (a s) (Y s)) (pinchTensorIso (Y s) (X s)).inv ≫
        tensorHom (tensorHom (ιs b a Y s) (ιs a b X s)) (ιs b a Y s) :=
  (GrBimod.tensorHom_def _ _).symm.trans (tensor_hom_ext fun _ _ => rfl)

omit [Fintype S] [DecidableEq S] in
lemma unitStepF (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s) (s : S) :
    (λ_ (pin A (b s) (a s) (Y s))).inv ≫
        (unitOut (b s) ≫ pinchMap (η s)) ▷ pin A (b s) (a s) (Y s) ≫
        (pinchTensorIso (Y s ≫ X s) (Y s)).hom =
      pinchMap ((λ_ (Y s)).inv ≫ η s ▷ Y s) :=
  hom_ext_apply fun _ => rfl

/-- **Zigzag for `⨁ e_{b s} Y_s e_{a s}`**, from the local zigzags (`b` injective). -/
theorem sumPinch_zigzagF (hb : Function.Injective b) (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s)
    (ε : ∀ s, X s ≫ Y s ⟶ 𝟙 (A (a s)))
    (h : ∀ s, (λ_ (Y s)).inv ≫ η s ▷ Y s ≫ (α_ (Y s) (X s) (Y s)).hom ≫ Y s ◁ ε s ≫
      (ρ_ (Y s)).hom = 𝟙 (Y s)) :
    (λ_ (sp b a Y)).inv ≫ cupSum a b X Y η ▷ sp b a Y ≫ (α_ (sp b a Y) (sp a b X) (sp b a Y)).hom ≫
      sp b a Y ◁ capSum a b X Y ε ≫ (ρ_ (sp b a Y)).hom = 𝟙 (sp b a Y) := by
  apply directSum_hom_ext
  intro s
  change ιs b a Y s ≫ _ = ιs b a Y s ≫ _
  rw [Category.comp_id, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (𝟙 _ ◁ ιs b a Y s), Bicategory.whisker_exchange, Category.assoc, cupSum,
    whiskerRight_sum₂, Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single s]
  · have hc := chainF a b X Y ε s
    have hu := unitStepF a b X Y η s
    simp only [Bicategory.comp_whiskerRight, Category.assoc]
    rw [reassoc_of% whisker_diagIn_ιs_self, hc]
    have hcancel : GrBimod.whiskerRight (pin A (b s) (a s) (Y s)) (pinchTensorIso (Y s) (X s)).inv ≫
        GrBimod.whiskerRight (pin A (b s) (a s) (Y s)) (pinchTensorIso (Y s) (X s)).hom = 𝟙 _ := by
      rw [← GrBimod.whiskerRight_comp, Iso.inv_hom_id, GrBimod.whiskerRight_id]
    rw [reassoc_of% hcancel]
    simp only [Bicategory.comp_whiskerRight, Category.assoc] at hu
    rw [reassoc_of% hu, ← Category.assoc, ← pinchMap_comp]
    simp only [Category.assoc]
    rw [h s, pinchMap_id, Category.id_comp]
  · intro s' _ hs'
    simp only [Bicategory.comp_whiskerRight, Category.assoc]
    rw [reassoc_of% whisker_diagIn_ιs_ne a b X Y hb (Ne.symm hs')]
    simp
  · intro h; exact absurd (Finset.mem_univ s) h

/-- **A sum of pinched adjunctions is an adjunction**: if `Y_s ⊣ X_s` for every `s` and `b` is
injective, then `⨁ e_{b s} Y_s e_{a s} ⊣ ⨁ e_{a s} X_s e_{b s}`, with unit `cupSum` and counit
`capSum` (assembled from the local units and counits on the diagonal summands). -/
noncomputable def sumPinchAdjunction (hb : Function.Injective b)
    (adj : ∀ s, Bicategory.Adjunction (Y s) (X s)) :
    Bicategory.Adjunction (sp b a Y) (sp a b X) where
  unit := cupSum a b X Y (fun s => (adj s).unit)
  counit := capSum a b X Y (fun s => (adj s).counit)
  left_triangle := leftTriangle_of_zigzag
    (sumPinch_zigzagF a b X Y hb _ _ (fun s => adj_zigzag_left (adj s)))
  right_triangle := rightTriangle_of_zigzag
    (sumPinch_zigzagE a b X Y hb _ _ (fun s => adj_zigzag_right (adj s)))

@[simp] lemma sumPinchAdjunction_unit (hb : Function.Injective b)
    (adj : ∀ s, Bicategory.Adjunction (Y s) (X s)) :
    (sumPinchAdjunction a b X Y hb adj).unit = cupSum a b X Y (fun s => (adj s).unit) := rfl

@[simp] lemma sumPinchAdjunction_counit (hb : Function.Injective b)
    (adj : ∀ s, Bicategory.Adjunction (Y s) (X s)) :
    (sumPinchAdjunction a b X Y hb adj).counit = capSum a b X Y (fun s => (adj s).counit) := rfl

/-- `ι_{(s,s)}(t) ⊗ e_j y = 0` if `j ≠ b s`. -/
lemma tmul_diagIn_lact_idem_eq_zero {C : GrAlg k} (N : GrAlg.pi A ⟶ C) (s : S)
    (t : pin A (b s) (b s) (Y s ≫ X s)) (y : N) {j : ι} (h : b s ≠ j) :
    tmul (M := sp b a Y ≫ sp a b X) (N := N) ((diagIn a b X Y s).toLin t)
      (N.lact (GrAlg.pi.idem A j) y) = 0 := by
  rw [← tmul_ract]
  have : (sp b a Y ≫ sp a b X).ract (GrAlg.pi.idem A j) ((diagIn a b X Y s).toLin t) = 0 := by
    rw [← Hom.map_ract]
    have h0 : (pin A (b s) (b s) (Y s ≫ X s)).ract (GrAlg.pi.idem A j) t = 0 := by
      rw [pinch_ract_apply, GrAlg.pi.idem_apply_ne h, map_zero]
      rfl
    rw [h0]
    exact map_zero _
  rw [this, tmul_zero_left]

variable {C : GrAlg k}

/-- **The unit of `sumPinchAdjunction` on weight pieces**: on the piece of weight `b s` of
`N : ∏ A ⟶ C`, the map `N ⟶ F ≫ (E ≫ N)` (`F = ⨁ e_{b s} Y_s e_{a s}`, `E = ⨁ e_{a s} X_s e_{b s}`)
is `η_s ▷ N_{b s}` followed by the associator, under `pieceSumPinchIso`. -/
lemma cupSum_piece (η : ∀ s, 𝟙 (A (b s)) ⟶ Y s ≫ X s) (N : GrAlg.pi A ⟶ C) (s : S)
    (hua : ∀ s', a s' = a s → s' = s) (hub : ∀ s', b s' = b s → s' = s) :
    (λ_ (piece N (b s) : A (b s) ⟶ C)).inv ≫ η s ▷ (piece N (b s) : A (b s) ⟶ C) ≫
        (α_ (Y s) (X s) (piece N (b s) : A (b s) ⟶ C)).hom ≫
        GrBimod.whiskerLeft (Y s) (pieceSumPinchIso a b X N s hua).inv ≫
        (pieceSumPinchIso b a Y (sp a b X ≫ N) s hub).inv =
      pieceMap ((λ_ N).inv ≫ cupSum a b X Y η ▷ N ≫ (α_ (sp b a Y) (sp a b X) N).hom) (b s) := by
  apply hom_ext_apply
  intro q
  apply pieceVal_injective
  simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap]
  rw [GrAlg.leftUnitor_inv_toLin, GrAlg.whiskerRight_toLin_tmul, cupSum, sum₂_toLin,
    LinearMap.sum_apply, tmul_sum_left, map_sum, Finset.sum_eq_single s]
  · simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.leftUnitor_inv_toLin,
      GrAlg.whiskerRight_toLin_tmul]
    have key : ∀ c : tensor (Y s) (X s),
        pieceVal ((pieceSumPinchIso b a Y (sp a b X ≫ N) s hub).inv.toLin
          ((GrBimod.whiskerLeft (Y s) (pieceSumPinchIso a b X N s hua).inv).toLin
            ((α_ (Y s) (X s) (piece N (b s))).hom.toLin (tmul c q)))) =
        (α_ (sp b a Y) (sp a b X) N).hom.toLin
          (tmul (M := sp b a Y ≫ sp a b X) (N := N) ((diagIn a b X Y s).toLin c) (pieceVal q)) := by
      intro c
      induction c using GrBimod.tensor_induction with
      | tmul y x =>
        rw [GrAlg.associator_hom_toLin_tmul, GrBimod.whiskerLeft_toLin_tmul,
          pieceVal_pieceSumPinchIso_inv_tmul, pieceVal_pieceSumPinchIso_inv_tmul]
        rfl
      | add c c' hc hc' =>
        rw [tmul_add_left, map_add, map_add, map_add, map_add, hc, hc']
        exact ((congrArg _ ((congrArg (fun z => tmul (M := sp b a Y ≫ sp a b X) (N := N) z
          (pieceVal q)) (map_add (diagIn a b X Y s).toLin c c')).trans
            (tmul_add_left _ _ _))).trans (map_add _ _ _)).symm
      | zero =>
        rw [tmul_zero_left, map_zero, map_zero, map_zero, map_zero]
        exact ((congrArg _ ((congrArg (fun z => tmul (M := sp b a Y ≫ sp a b X) (N := N) z
          (pieceVal q)) (map_zero (diagIn a b X Y s).toLin)).trans
            (tmul_zero_left _))).trans (map_zero _)).symm
    exact key _
  · intro s' _ hs'
    have hq : N.lact (GrAlg.pi.idem A (b s)) (pieceVal q) = pieceVal q := pieceVal_mem q
    rw [← hq]
    refine (congrArg _ (tmul_diagIn_lact_idem_eq_zero a b X Y N s' _ (pieceVal q) ?_)).trans
      (map_zero _)
    intro h
    exact hs' (hub s' h)
  · intro h; exact absurd (Finset.mem_univ _) h

end SumPinch

end Vmn

end CatSW

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod

/-! ### The local 2-morphisms with their grading shifts (paper §5.2) -/

section Local

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}

/-- `Vmn.StepRel` and `CatSW.StepRel` (KLLocal.lean) are the same relation. -/
theorem stepRel_iff_kl : StepRel i μ ν ↔ CatSW.StepRel i μ ν := Iff.rfl

/-- `Vmn.Bim` and `CatSW.Bim` (KLLocal.lean) are the same bimodule. -/
theorem bim_eq_kl (μ ν : WeakComp n m) : Vmn.Bim k μ ν = CatSW.Bim k μ ν := rfl

variable (k) in
/-- The summand `E_i(μ){μ_{i+1} - 1}` of `Ebimod i` (for a step `(μ, ν)` of colour `i`). -/
noncomputable abbrev Ep (i : Fin n) (μ ν : WeakComp n m) : Rinv k m (L ν) ⟶ Rinv k m (L μ) :=
  GrBimod.shift (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)

variable (k) in
/-- The summand `F_i(ν){ν_i - 1}` of `Fbimod i` (for a step `(μ, ν)` of colour `i`). -/
noncomputable abbrev Fp (i : Fin n) (μ ν : WeakComp n m) : Rinv k m (L μ) ⟶ Rinv k m (L ν) :=
  GrBimod.shift (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)

/-- The dot on `E_i(μ){μ_{i+1}-1}`: multiplication by the distinguished variable `ξ_i`. -/
noncomputable def dotShift (hs : StepRel i μ ν) : Ep k i μ ν ⟶ Ep k i μ ν :=
  (shiftIso (Bim k μ ν) _).hom ≫ KLLocal.dotE hs ≫ (shiftIso (Bim k μ ν) _).inv

@[simp] lemma dotShift_toLin (hs : StepRel i μ ν) :
    (dotShift (k := k) hs).toLin = (KLLocal.dotE (k := k) hs).toLin := rfl

/-- The dot has degree `2` (`deg x_i = 2`). -/
lemma dotShift_isHomogeneous (hs : StepRel i μ ν) : (dotShift (k := k) hs).IsHomogeneous 2 := by
  have := ((shiftIso_hom_isHomogeneous (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)).comp
    (KLLocal.dotE_isHomogeneous (k := k) hs)).comp
    (shiftIso_inv_isHomogeneous (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1))
  rwa [show (μ.1 i.succ : ℤ) - 1 + 2 + -((μ.1 i.succ : ℤ) - 1) = 2 by ring] at this

variable [IsDomain k]

/-- The local adjunction `F_i(ν){ν_i - 1} ⊣ E_i(μ){μ_{i+1} - 1}` (Mathlib orientation; the
paper's `E_i ⊣ F_i`), transported from `KLLocal.adjunction` along the grading shifts. -/
noncomputable def adjShift (hs : StepRel i μ ν) :
    Bicategory.Adjunction (Fp k i μ ν) (Ep k i μ ν) :=
  adjunctionOfIso (KLLocal.adjunction (k := k) hs) (shiftIso (Bim k ν μ) _).symm
    (shiftIso (Bim k μ ν) _).symm

/-- The (shifted) local cup `𝟙 ⟶ F_p ≫ E_p`, the image of `η_i 1_μ`. -/
noncomputable abbrev cupShift (hs : StepRel i μ ν) : 𝟙 _ ⟶ Fp k i μ ν ≫ Ep k i μ ν :=
  (adjShift hs).unit

/-- The (shifted) local cap `E_p ≫ F_p ⟶ 𝟙`, the image of `ε_i 1_ν`. -/
noncomputable abbrev capShift (hs : StepRel i μ ν) : Ep k i μ ν ≫ Fp k i μ ν ⟶ 𝟙 _ :=
  (adjShift hs).counit

lemma cupShift_eq (hs : StepRel i μ ν) :
    cupShift (k := k) hs = KLLocal.cupLocal hs ≫ (shiftIso (Bim k ν μ) _).inv ▷ Bim k μ ν ≫
      Fp k i μ ν ◁ (shiftIso (Bim k μ ν) _).inv := rfl

lemma capShift_eq (hs : StepRel i μ ν) :
    capShift (k := k) hs = (shiftIso (Bim k μ ν) _).hom ▷ Fp k i μ ν ≫
      Bim k μ ν ◁ (shiftIso (Bim k ν μ) _).hom ≫ KLLocal.capLocal hs := rfl

/-- The cup has degree `1 + ⟨λ, α_i^∨⟩ = 1 + μ_i - μ_{i+1}` (paper §7.1). -/
lemma cupShift_isHomogeneous (hs : StepRel i μ ν) :
    (cupShift (k := k) hs).IsHomogeneous
      (1 + ((μ.1 i.castSucc : ℤ) - μ.1 i.succ)) := by
  have h1 := (KLLocal.cupLocal_isHomogeneous (k := k) hs).comp
    ((GrAlg.whiskerRight_isHomogeneous
      (shiftIso_inv_isHomogeneous (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)) (Bim k μ ν)).comp
      (GrAlg.whiskerLeft_isHomogeneous (Fp k i μ ν)
        (shiftIso_inv_isHomogeneous (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1))))
  have hν : (ν.1 i.castSucc : ℤ) = μ.1 i.castSucc + 1 := by rw [hs.1]; push_cast; ring
  rw [cupShift_eq]
  convert h1 using 1
  rw [hν]; ring

/-- The cap has degree `1 - ⟨λ, α_i^∨⟩ = 1 - (ν_i - ν_{i+1})` at the weight `ν` (paper §7.1). -/
lemma capShift_isHomogeneous (hs : StepRel i μ ν) :
    (capShift (k := k) hs).IsHomogeneous
      (1 - ((ν.1 i.castSucc : ℤ) - ν.1 i.succ)) := by
  have h1 := ((GrAlg.whiskerRight_isHomogeneous
      (shiftIso_hom_isHomogeneous (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)) (Fp k i μ ν)).comp
    (GrAlg.whiskerLeft_isHomogeneous (Bim k μ ν)
      (shiftIso_hom_isHomogeneous (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)))).comp
    (KLLocal.capLocal_isHomogeneous (k := k) hs)
  have hν : (ν.1 i.castSucc : ℤ) = μ.1 i.castSucc + 1 := by rw [hs.1]; push_cast; ring
  have hμ : (μ.1 i.succ : ℤ) = ν.1 i.succ + 1 := by rw [hs.2.1]; push_cast; ring
  rw [capShift_eq]
  convert h1 using 1
  rw [hν, hμ]; ring

/-- The zigzag identity for `E_p = E_i(μ){μ_{i+1}-1}`. -/
lemma zigzagE_shift (hs : StepRel i μ ν) :
    (ρ_ (Ep k i μ ν)).inv ≫ Ep k i μ ν ◁ cupShift hs ≫ (α_ _ _ _).inv ≫
      capShift hs ▷ Ep k i μ ν ≫ (λ_ (Ep k i μ ν)).hom = 𝟙 _ :=
  adj_zigzag_right (adjShift hs)

/-- The zigzag identity for `F_p = F_i(ν){ν_i-1}`. -/
lemma zigzagF_shift (hs : StepRel i μ ν) :
    (λ_ (Fp k i μ ν)).inv ≫ cupShift hs ▷ Fp k i μ ν ≫ (α_ _ _ _).hom ≫
      Fp k i μ ν ◁ capShift hs ≫ (ρ_ (Fp k i μ ν)).hom = 𝟙 _ :=
  adj_zigzag_left (adjShift hs)

end Local

/-! ### The global 2-morphisms `x_i`, `η_i`, `ε_i` (paper §5.2) -/

section Global

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The weights, as a family of graded algebras indexed by weak compositions. -/
noncomputable abbrev RL (k : Type u) [CommRing k] (n m : ℕ) : WeakComp n m → GrAlg k :=
  fun μ => Rinv k m (L μ)

/-- A step is determined by its source. -/
lemma step_src_injective (i : Fin n) : Function.Injective (fun p : Step n m i => p.1.1) := by
  intro p q h
  have h' : p.1.1 = q.1.1 := h
  have hq : StepRel i p.1.1 q.1.2 := by rw [h']; exact q.2
  exact Subtype.ext (Prod.ext h' (StepRel.right_unique p.2 hq))

/-- A step is determined by its target. -/
lemma step_tgt_injective (i : Fin n) : Function.Injective (fun p : Step n m i => p.1.2) := by
  intro p q h
  have h' : p.1.2 = q.1.2 := h
  have hq : StepRel i q.1.1 p.1.2 := by rw [h']; exact q.2
  exact Subtype.ext (Prod.ext (StepRel.left_unique p.2 hq) h')

lemma Ebimod_eq (i : Fin n) :
    Ebimod k m i = sp (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
      (fun p => Ep k i p.1.1 p.1.2) := rfl

lemma Fbimod_eq (i : Fin n) :
    Fbimod k m i = sp (A := RL k n m) (fun p : Step n m i => p.1.1) (fun p => p.1.2)
      (fun p => Fp k i p.1.1 p.1.2) := rfl

/-- **The dot** `x_i : E_i ⟶ E_i` (the image `𝕍_{m,n}(x_i)`): on each summand
`E_i(μ){μ_{i+1}-1}`, multiplication by the distinguished variable `ξ_i`. -/
noncomputable def xGlobal (i : Fin n) : Ebimod k m i ⟶ Ebimod k m i :=
  directSumMap (fun p : Step n m i => pinchMap (A := RL k n m) (dotShift (k := k) p.2))

/-- `x_i` is homogeneous of degree `2`. -/
lemma xGlobal_isHomogeneous (i : Fin n) : (xGlobal (k := k) (m := m) i).IsHomogeneous 2 :=
  directSumMap_isHomogeneous fun p : Step n m i =>
    pinchMap_isHomogeneous (A := RL k n m) (dotShift_isHomogeneous p.2)

lemma xGlobal_toLin_apply (i : Fin n) (x : Ebimod k m i) (p : Step n m i) :
    ((xGlobal (k := k) i).toLin x : ∀ p : Step n m i, Ep k i p.1.1 p.1.2) p =
      (dotShift (k := k) p.2).toLin ((x : ∀ p : Step n m i, Ep k i p.1.1 p.1.2) p) :=
  directSumMap_toLin_apply _ x p

variable [IsDomain k]

/-- **The unit** `η_i : 𝟙 ⟶ F_i ≫ E_i` (the image `𝕍_{m,n}(η_i)`; in the paper's right-to-left
notation `𝟙 ⟶ E_i F_i`... in Mathlib's orientation `F_i ⊣ E_i`): on the summand `μ` of
`𝟙 = ⨁_μ e_μ R^{L(μ)} e_μ`, the local cup `cupShift` of the step starting at `μ` (zero if there
is none), followed by the inclusion of the diagonal summand. -/
noncomputable def cupGlobal (i : Fin n) : 𝟙 (AA k n m) ⟶ Fbimod k m i ≫ Ebimod k m i :=
  cupSum (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) (fun p => Fp k i p.1.1 p.1.2) (fun p => cupShift p.2)

/-- **The counit** `ε_i : E_i ≫ F_i ⟶ 𝟙` (the image `𝕍_{m,n}(ε_i)`): zero on the off-diagonal
summands, the local cap `capShift` on the diagonal summands, followed by the inclusion of
`e_ν R^{L(ν)} e_ν` into `𝟙`. -/
noncomputable def capGlobal (i : Fin n) : Ebimod k m i ≫ Fbimod k m i ⟶ 𝟙 (AA k n m) :=
  capSum (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) (fun p => Fp k i p.1.1 p.1.2) (fun p => capShift p.2)

/-- **The adjunction** `F_i ⊣ E_i` in `GrAlg k` (Mathlib orientation; the paper's `E_i ⊣ F_i`)
with unit `cupGlobal i` and counit `capGlobal i`. -/
noncomputable def adjGlobal (i : Fin n) :
    Bicategory.Adjunction (Fbimod k m i) (Ebimod k m i) :=
  sumPinchAdjunction (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) (fun p => Fp k i p.1.1 p.1.2) (step_src_injective i)
    (fun p => adjShift p.2)

@[simp] lemma adjGlobal_unit (i : Fin n) : (adjGlobal (k := k) (m := m) i).unit = cupGlobal i :=
  rfl

@[simp] lemma adjGlobal_counit (i : Fin n) :
    (adjGlobal (k := k) (m := m) i).counit = capGlobal i := rfl

/-- The zigzag identity for `E_i`. -/
lemma zigzagE_global (i : Fin n) :
    (ρ_ (Ebimod k m i)).inv ≫ Ebimod k m i ◁ cupGlobal i ≫ (α_ _ _ _).inv ≫
      capGlobal i ▷ Ebimod k m i ≫ (λ_ (Ebimod k m i)).hom = 𝟙 _ :=
  adj_zigzag_right (adjGlobal i)

/-- The zigzag identity for `F_i`. -/
lemma zigzagF_global (i : Fin n) :
    (λ_ (Fbimod k m i)).inv ≫ cupGlobal i ▷ Fbimod k m i ≫ (α_ _ _ _).hom ≫
      Fbimod k m i ◁ capGlobal i ≫ (ρ_ (Fbimod k m i)).hom = 𝟙 _ :=
  adj_zigzag_left (adjGlobal i)

end Global

/-! ### Weight-local description of `x_i`, `η_i`, `ε_i` acting on `𝒱_{m,n}` -/

section Pieces

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}

lemma xGlobal_toLin_single (hs : StepRel i μ ν) (e : Ep k i μ ν) :
    (xGlobal (k := k) (m := m) i).toLin
        (Pi.single (⟨(μ, ν), hs⟩ : Step n m i) e : ∀ p : Step n m i, Ep k i p.1.1 p.1.2) =
      (Pi.single (⟨(μ, ν), hs⟩ : Step n m i) ((dotShift (k := k) hs).toLin e) :
        ∀ p : Step n m i, Ep k i p.1.1 p.1.2) := by
  funext p
  refine (xGlobal_toLin_apply i _ p).trans ?_
  by_cases h : p = ⟨(μ, ν), hs⟩
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    exact map_zero _

/-- The dot on weight pieces (inverse form): under `EpieceIso`,
`x_i ▷ M` is `dot_p ▷ M_μ` on the piece of weight `ν`. -/
lemma EpieceIso_inv_xGlobal (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (EpieceIso hs M).inv ≫ pieceMap (xGlobal i ▷ M) ν =
      whiskerRight (piece M μ) (dotShift hs) ≫ (EpieceIso hs M).inv := by
  apply tensor_hom_ext
  intro e q
  apply pieceVal_injective
  simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap, whiskerRight_toLin_tmul]
  have h1 := pieceVal_EpieceIso_inv_tmul hs M e q
  have h2 := pieceVal_EpieceIso_inv_tmul hs M ((dotShift hs).toLin e) q
  refine (congrArg (xGlobal i ▷ M).toLin h1).trans (Eq.trans ?_ h2.symm)
  exact congrArg (fun z => tmul (M := Ebimod k m i) (N := M) z (pieceVal q))
    (xGlobal_toLin_single hs e)

/-- **The dot on weight pieces**: the square
`piece (E_i ≫ M) ν ⟶ piece (E_i ≫ M) ν` (`x_i ▷ M`) / `E_p ⊗ M_μ ⟶ E_p ⊗ M_μ` (`dot_p ▷ M_μ`)
commutes with `EpieceIso`. -/
lemma xGlobal_piece (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    pieceMap (xGlobal i ▷ M) ν ≫ (EpieceIso hs M).hom =
      (EpieceIso hs M).hom ≫ whiskerRight (piece M μ) (dotShift hs) := by
  rw [← cancel_epi (EpieceIso hs M).inv, reassoc_of% (EpieceIso_inv_xGlobal hs M)]
  simp

/-- The weight piece `M_μ`, as a 1-morphism `R^{L(μ)} ⟶ R` of `GrAlg k`. -/
noncomputable abbrev pc (M : AA k n m ⟶ RR k m) (μ : WeakComp n m) : Rinv k m (L μ) ⟶ RR k m :=
  piece M μ

variable [IsDomain k]

/-- **The counit on weight pieces**: on the piece of weight `ν` (`(μ, ν)` a step), the counit
`E_i ≫ (F_i ≫ M) ⟶ M` of `E_i ⊣ F_i` on `𝒱_{m,n}` is, under `EpieceIso` and `FpieceIso`, the map
`E_p ⊗ (F_p ⊗ M_ν) ≅ (E_p ⊗ F_p) ⊗ M_ν ⟶ M_ν` given by `cap_p ▷ M_ν`. -/
lemma capGlobal_piece (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    GrBimod.whiskerLeft (Ep k i μ ν) (FpieceIso hs M).inv ≫
        (EpieceIso hs (Fbimod k m i ≫ M)).inv ≫
        pieceMap ((α_ (Ebimod k m i) (Fbimod k m i) M).inv ≫ capGlobal i ▷ M ≫ (λ_ M).hom) ν =
      (α_ (Ep k i μ ν) (Fp k i μ ν) (pc M ν)).inv ≫ capShift hs ▷ pc M ν ≫
        (λ_ (pc M ν)).hom := by
  apply tensor_hom_ext₃_right
  intro e f q
  apply pieceVal_injective
  have hz := pieceVal_FpieceIso_inv_tmul hs M f q
  have hE := pieceVal_EpieceIso_inv_tmul hs (Fbimod k m i ≫ M) e
    ((FpieceIso hs M).inv.toLin (tmul f q))
  simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap, whiskerLeft_toLin_tmul]
  rw [hE, hz]
  have hcap := capSum_tmul_ιs (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) (fun p => Fp k i p.1.1 p.1.2) (fun p => capShift p.2)
    ⟨(μ, ν), hs⟩ e f
  exact congrArg (fun z => M.lact z (pieceVal q)) hcap

/-- **The unit on weight pieces**: on the piece of weight `μ` (`(μ, ν)` a step), the unit
`M ⟶ F_i ≫ (E_i ≫ M)` of `E_i ⊣ F_i` on `𝒱_{m,n}` is, under `EpieceIso` and `FpieceIso`, the map
`M_μ ≅ 𝟙 ≫ M_μ ⟶ (F_p ⊗ E_p) ⊗ M_μ ≅ F_p ⊗ (E_p ⊗ M_μ)` given by `cup_p ▷ M_μ`. -/
lemma cupGlobal_piece (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (λ_ (pc M μ)).inv ≫ cupShift hs ▷ pc M μ ≫ (α_ (Fp k i μ ν) (Ep k i μ ν) (pc M μ)).hom ≫
        GrBimod.whiskerLeft (Fp k i μ ν) (EpieceIso hs M).inv ≫
        (FpieceIso hs (Ebimod k m i ≫ M)).inv =
      pieceMap ((λ_ M).inv ≫ cupGlobal i ▷ M ≫ (α_ (Fbimod k m i) (Ebimod k m i) M).hom) μ :=
  cupSum_piece (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) (fun p => Fp k i p.1.1 p.1.2) (fun p => cupShift p.2) M
    ⟨(μ, ν), hs⟩ (fun _ h => step_tgt_injective i h) (fun _ h => step_src_injective i h)

end Pieces

end Vmn

end CatSW
