/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69
public import CategoricalSchurWeyl.Soergel.Thm69Whisk
public import CategoricalSchurWeyl.Soergel.Thm52SBim
public import CategoricalSchurWeyl.TwoKM.LiftBicatOp
public import CategoricalSchurWeyl.TwoKM.Sl

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence, part 1: objects and weight bookkeeping

Paper, `paper/main.tex` l. 2047–2100 (§5.2, `sec:KL-action`): the 2-functor
`𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0` sends a weight `λ` to `R^{L(μ)}` if `λ = ofComp μ` is in the
support (`μ` a weak composition of `m`), and to the zero object `0` otherwise.

* `cw m a : Option (WeakComp n m)` : the weak composition `μ` with `ofComp μ = a`, if any
  (`cw_eq_some`, `cw_ofComp`);
* `Ob o` : the graded algebra `R^{L(μ)}` (`o = some μ`) or the zero algebra (`o = none`);
* `Pwo o` : `1_μ = R^{L(μ)}` as an `(AA, R^{L(μ)})`-bimodule (zero bimodule for `none`);
* `VWo oa oc W` : the bimodule `1_{μ'} 𝕍(W) 1_μ` (`VW`, Thm69Basic.lean) for `oa = some μ`,
  `oc = some μ'`, the zero bimodule otherwise;
* `ConcO X o` : "`X` is concentrated in the weight `o`" (all other weight pieces vanish), and
  `concO_word` : `𝕍(W) ⊗ X` is concentrated in the weight `act W b` if `X` is in `b`;
* `ΨWo` : `𝕍(W) ⊗ 1_μ ≅ 1_{μ'} ⊗ 𝕍(W)1_μ` (degree `0`, from `concIso`);
* `descO` : the inverse of `f ↦ 1_ν ⊗ f` (`whisker_descO`, `whisker_injective`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Weights in the support -/

variable (m) in
/-- The weak composition `μ` with `ofComp μ = a`, if it exists. -/
noncomputable def cw (a : Wt n) : Option (WeakComp n m) := by
  classical
  exact if h : (∀ l, 0 ≤ a l) ∧ ∑ l, (a l).toNat = m then some ⟨fun l => (a l).toNat, h.2⟩
    else none

lemma cw_eq_some {a : Wt n} {μ : WeakComp n m} : cw m a = some μ ↔ ofComp μ = a := by
  classical
  unfold cw
  split_ifs with h
  · constructor
    · intro e
      have e' := Option.some.inj e
      subst e'
      funext l
      simp only [ofComp_apply]
      exact Int.toNat_of_nonneg (h.1 l)
    · intro e
      subst e
      congr 1
  · constructor
    · intro e; exact absurd e (by simp)
    · intro e
      subst e
      exact absurd ⟨fun l => by simp [ofComp_apply], by simpa [ofComp_apply] using μ.2⟩ h

@[simp] lemma cw_ofComp (μ : WeakComp n m) : cw m (ofComp μ) = some μ := cw_eq_some.2 rfl

lemma cw_eq_none {a : Wt n} : cw m a = none ↔ ∀ μ : WeakComp n m, ofComp μ ≠ a := by
  constructor
  · intro h μ e
    rw [← e, cw_ofComp] at h
    simp at h
  · intro h
    cases e : cw m a with
    | none => rfl
    | some μ => exact absurd (cw_eq_some.1 e) (h μ)

/-! ### Objects -/

variable (k m) in
/-- The object of `𝒮Bim_0` attached to `o`: `R^{L(μ)}` for `o = some μ`, `0` for `none`. -/
noncomputable abbrev Ob (o : Option (WeakComp n m)) : GrAlg k := SBim0.obj k m (o.map L)

variable (k) in
/-- `1_μ = R^{L(μ)}` as an `(AA, R^{L(μ)})`-bimodule; the zero bimodule for `none`. -/
noncomputable def Pwo : (o : Option (WeakComp n m)) → (AA k n m ⟶ Ob k m o)
  | some μ => Pw k μ
  | none => GrBimod.zeroObj _ _

@[simp] lemma Pwo_some (μ : WeakComp n m) : Pwo k (some μ) = Pw k μ := rfl

variable (k m) in
/-- `1_{μ'} 𝕍(W) 1_μ` for `oa = some μ`, `oc = some μ'`; the zero bimodule otherwise. -/
noncomputable def VWo : (oa oc : Option (WeakComp n m)) → Word (Fin n) → (Ob k m oc ⟶ Ob k m oa)
  | some μ, some μ', W => VW k m μ μ' W
  | some _, none, _ => GrBimod.zeroObj _ _
  | none, _, _ => GrBimod.zeroObj _ _

@[simp] lemma VWo_some (μ μ' : WeakComp n m) (W : Word (Fin n)) :
    VWo k m (some μ) (some μ') W = VW k m μ μ' W := rfl

lemma isZero_of_none_left {B : GrAlg k} (X : Ob k m (none : Option (WeakComp n m)) ⟶ B) : IsZero X :=
  SBim0.isZero_of_left X

lemma isZero_of_none_right {B : GrAlg k} (X : B ⟶ Ob k m (none : Option (WeakComp n m))) : IsZero X :=
  SBim0.isZero_of_right X

lemma isZero_VWo_none_left (oc : Option (WeakComp n m)) (W : Word (Fin n)) :
    IsZero (VWo k m none oc W) := isZero_of_none_right _

lemma isZero_VWo_none_right (oa : Option (WeakComp n m)) (W : Word (Fin n)) :
    IsZero (VWo k m oa none W) := isZero_of_none_left _

/-! ### Concentration in a weight -/

/-- `X` is concentrated in the weight `o` (for `o = none`: `X` is zero in every weight). -/
def ConcO {B : GrAlg k} (X : AA k n m ⟶ B) (o : Option (WeakComp n m)) : Prop :=
  ∀ ρ, some ρ ≠ o → IsZero (piece X ρ)

lemma ConcO.of_iso {B : GrAlg k} {X Y : AA k n m ⟶ B} {o : Option (WeakComp n m)}
    (h : ConcO X o) (e : X ≅ Y) : ConcO Y o := fun ρ hρ =>
  IsZero.of_iso (h ρ hρ)
    ((pieceFunctor (fun ν : WeakComp n m => Rinv k m (L ν)) B ρ).mapIso e.symm)

lemma ConcO.isZero {B : GrAlg k} {X : AA k n m ⟶ B} (h : ConcO X none) : IsZero X :=
  (isZero_iff_piece (M := X)).2 fun ρ => h ρ (Option.some_ne_none ρ)

lemma ConcO.concAt {B : GrAlg k} {X : AA k n m ⟶ B} {ν : WeakComp n m} (h : ConcO X (some ν)) :
    ConcAt X ν := fun ρ hρ => h ρ (fun e => hρ (Option.some.inj e))

lemma concO_Pwo (o : Option (WeakComp n m)) : ConcO (Pwo k o) o := by
  intro ρ hρ
  cases o with
  | none =>
    exact (pieceFunctor (fun ν : WeakComp n m => Rinv k m (L ν)) _ ρ).map_isZero
      (GrBimod.isZero_zeroObj _ _)
  | some μ => exact isZero_piece_Pw μ ρ (fun e => hρ (by rw [e]))

/-- The action of a word on weights (`TwoKM.act` with the roots `Vmn.α`). -/
abbrev actW (W : Word (Fin n)) (a : Wt n) : Wt n := TwoKM.act Vmn.α W a

lemma concO_word (W : Word (Fin n)) {B : GrAlg k} {X : AA k n m ⟶ B} {b : Wt n}
    (h : ConcO X (cw m b)) : ConcO (wordB k m W ≫ X) (cw m (actW W b)) := by
  induction W generalizing X b with
  | one => exact h.of_iso (λ_ X).symm
  | E i =>
    intro ρ hρ
    refine isZero_piece_Ew i X ρ fun s hs => h _ fun e => hρ ?_
    have h1 := stepRel_iff_ofComp.1 s.2
    rw [hs] at h1
    have hb := cw_eq_some.1 e.symm
    exact (cw_eq_some.2 (by rw [h1, hb]; rfl)).symm
  | F i =>
    intro ρ hρ
    refine isZero_piece_Fw i X ρ fun s hs => h _ fun e => hρ ?_
    have h1 := stepRel_iff_ofComp.1 s.2
    rw [hs] at h1
    have hb := cw_eq_some.1 e.symm
    refine (cw_eq_some.2 ?_).symm
    change ofComp ρ = b + -Vmn.α i
    rw [← hb, h1]; abel
  | comp U W ihU ihW => exact (ihU (ihW h)).of_iso (α_ _ _ _).symm

lemma concO_word_Pwo (W : Word (Fin n)) {a c : Wt n} (h : actW W a = c) :
    ConcO (wordB k m W ≫ Pwo k (cw m a)) (cw m c) :=
  h ▸ concO_word W (concO_Pwo (cw m a))

/-! ### `𝕍(W) ⊗ 1_μ ≅ 1_{μ'} ⊗ 𝕍(W)1_μ` -/

lemma isZero_comp_zeroObj {A B C : GrAlg k} (X : A ⟶ B) : IsZero (X ≫ GrBimod.zeroObj B C) :=
  SBim0.isZero_comp_right X (GrBimod.isZero_zeroObj B C)

/-- `𝕍(W) ⊗ 1_μ ≅ 1_{μ'} ⊗ 𝕍(W)1_μ` (when `𝕍(W)1_μ` is concentrated in `μ'`), extended to the
zero object. -/
noncomputable def ΨWo (W : Word (Fin n)) :
    (oa ob : Option (WeakComp n m)) → ConcO (wordB k m W ≫ Pwo k oa) ob →
      (wordB k m W ≫ Pwo k oa ≅ Pwo k ob ≫ VWo k m oa ob W)
  | some _, some _, h => concIso h.concAt
  | some _, none, h => (ConcO.isZero h).iso (SBim0.isZero_comp_right _ (isZero_of_none_left _))
  | none, _, _ => (isZero_comp_zeroObj _).iso (SBim0.isZero_comp_right _ (isZero_of_none_right _))

lemma ΨWo_some_hom (W : Word (Fin n)) (μ ν : WeakComp n m) (h) :
    (ΨWo (k := k) W (some μ) (some ν) h).hom = pπ (wordB k m W ≫ Pw k μ) ν := rfl

/-! ### Descending along `1_ν ⊗ -` -/

section Desc

variable {B : GrAlg k}

/-- `P ≅ e_ν(1_ν ⊗ P)`. -/
noncomputable def eP (ν : WeakComp n m) (P : Rinv k m (L ν) ⟶ B) : P ≅ piece (Pw k ν ≫ P) ν :=
  (λ_ P).symm ≪≫ whiskerRightIso (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν))
    (𝟙 (Rinv k m (L ν)))).symm P ≪≫ (pieceTensorIso (Pw k ν) P ν).symm

lemma pπ_Pw_comp (ν : WeakComp n m) (P : Rinv k m (L ν) ⟶ B) :
    pπ (Pw k ν ≫ P) ν = Pw k ν ◁ (eP ν P).hom := by
  have h := pπ_tensor (Pw k ν) P ν
  have h' : pπ (Pw k ν ≫ P) ν = (pπ (Pw k ν) ν ▷ P ≫ (α_ _ _ _).hom) ≫
      Pw k ν ◁ (pieceTensorIso (Pw k ν) P ν).inv := by
    rw [← h, Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  rw [h', pπ_Pw]
  simp only [eP, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp]
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  erw [associator_naturality_middle_assoc, triangle_assoc_comp_right_inv_assoc]

lemma concAt_Pw_comp (ν : WeakComp n m) (P : Rinv k m (L ν) ⟶ B) :
    ∀ ρ, ρ ≠ ν → IsZero (piece (Pw k ν ≫ P) ρ) := fun ρ hρ =>
  IsZero.of_iso (SBim0.isZero_comp_left (isZero_piece_Pw ν ρ hρ) P) (pieceTensorIso (Pw k ν) P ρ)

lemma pι_Pw_comp (ν : WeakComp n m) (P : Rinv k m (L ν) ⟶ B) :
    pι (Pw k ν ≫ P) ν = Pw k ν ◁ (eP ν P).inv := by
  have h1 := pπ_pι_of_isZero (Pw k ν ≫ P) ν (concAt_Pw_comp ν P)
  rw [pπ_Pw_comp] at h1
  calc pι (Pw k ν ≫ P) ν = (Pw k ν ◁ (eP ν P).inv ≫ Pw k ν ◁ (eP ν P).hom) ≫ pι (Pw k ν ≫ P) ν := by
        rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
          Category.id_comp]
    _ = _ := by rw [Category.assoc, h1, Category.comp_id]

/-- The inverse of `f ↦ 1_ν ⊗ f`. -/
noncomputable def desc (ν : WeakComp n m) {P Q : Rinv k m (L ν) ⟶ B}
    (f : Pw k ν ≫ P ⟶ Pw k ν ≫ Q) : P ⟶ Q :=
  (eP ν P).hom ≫ pieceMap f ν ≫ (eP ν Q).inv

lemma whisker_desc (ν : WeakComp n m) {P Q : Rinv k m (L ν) ⟶ B}
    (f : Pw k ν ≫ P ⟶ Pw k ν ≫ Q) : Pw k ν ◁ desc ν f = f := by
  have h1 := pπ_pι_of_isZero (Pw k ν ≫ P) ν (concAt_Pw_comp ν P)
  have hn := pπ_naturality f ν
  simp only [desc, Bicategory.whiskerLeft_comp, ← pπ_Pw_comp, ← pι_Pw_comp]
  rw [← reassoc_of% hn]
  rw [pπ_pι_of_isZero (Pw k ν ≫ Q) ν (concAt_Pw_comp ν Q), Category.comp_id]

lemma desc_whisker (ν : WeakComp n m) {P Q : Rinv k m (L ν) ⟶ B} (g : P ⟶ Q) :
    desc ν (Pw k ν ◁ g) = g := by
  have hn := pieceTensorIso_naturality (𝟙 (Pw k ν)) g ν
  rw [pieceMap_id] at hn
  change pieceMap (Pw k ν ◁ g) ν ≫ _ = _ ≫ (piece (Pw k ν) ν ◁ g) at hn
  simp only [desc, eP, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [reassoc_of% hn, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse of `f ↦ 1_o ⊗ f`, extended to the zero object. -/
noncomputable def descO : (o : Option (WeakComp n m)) → {P Q : Ob k m o ⟶ B} →
    (Pwo k o ≫ P ⟶ Pwo k o ≫ Q) → (P ⟶ Q)
  | some ν, _, _, f => desc ν f
  | none, _, _, _ => 0

lemma whisker_descO (o : Option (WeakComp n m)) {P Q : Ob k m o ⟶ B}
    (f : Pwo k o ≫ P ⟶ Pwo k o ≫ Q) : Pwo k o ◁ descO o f = f := by
  cases o with
  | some ν => exact whisker_desc ν f
  | none => exact (SBim0.isZero_comp_left (GrBimod.isZero_zeroObj _ _) P).eq_of_src _ _

lemma whisker_injective (o : Option (WeakComp n m)) {P Q : Ob k m o ⟶ B} {f g : P ⟶ Q}
    (h : Pwo k o ◁ f = Pwo k o ◁ g) : f = g := by
  cases o with
  | some ν => rw [← desc_whisker ν f, ← desc_whisker ν g]; exact congrArg _ h
  | none => exact (isZero_of_none_left P).eq_of_src _ _

end Desc

end Thm52

end CatSW
