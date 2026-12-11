/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Poly
public import CategoricalSchurWeyl.Soergel.TheoremAES2

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 4: words acting on `𝒱_{m,n}` versus word bimodules

For an object `M` of `𝒱_{m,n}` and a word `W`, the canonical isomorphism (of degree `0`, built from
unitors and associators) `ω W M : W(M) ≅ 𝕍(W) ⊗_{AA} M`, natural in `M`; conjugation `cj` by these
isomorphisms; and the values of `cj` on the generating 2-morphisms of the 2-representation.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- `W(M) ≅ 𝕍(W) ⊗_{AA} M` (unitors and associators). -/
noncomputable def ω : (W : Word (Fin n)) → (M : Vcat k n m) →
    (((W.functor (D τ)).obj M).obj ≅ wordB k m W ≫ M.obj)
  | .one, M => (λ_ M.obj).symm
  | .E _, _ => Iso.refl _
  | .F _, _ => Iso.refl _
  | .comp U W, M => ω U ((W.functor (D τ)).obj M) ≪≫ whiskerLeftIso (wordB k m U) (ω W M) ≪≫
      (α_ _ _ _).symm

lemma ω_one (M : Vcat k n m) : ω τ .one M = (λ_ M.obj).symm := rfl
lemma ω_E (i : Fin n) (M : Vcat k n m) : ω τ (.E i) M = Iso.refl _ := rfl
lemma ω_F (i : Fin n) (M : Vcat k n m) : ω τ (.F i) M = Iso.refl _ := rfl
lemma ω_comp (U W : Word (Fin n)) (M : Vcat k n m) :
    ω τ (.comp U W) M = ω τ U ((W.functor (D τ)).obj M) ≪≫
      whiskerLeftIso (wordB k m U) (ω τ W M) ≪≫ (α_ _ _ _).symm := rfl

@[reassoc]
lemma ω_naturality (W : Word (Fin n)) {M M' : Vcat k n m} (f : M ⟶ M') :
    ((W.functor (D τ)).map f).hom ≫ (ω τ W M').hom = (ω τ W M).hom ≫ wordB k m W ◁ f.hom := by
  induction W generalizing M M' with
  | one =>
    simp only [ω_one, Iso.symm_hom, Word.functor_one, Functor.id_map]
    exact (leftUnitor_inv_naturality f.hom).symm
  | E i => simp [ω_E]
  | F i => simp [ω_F]
  | comp U W ihU ihW =>
    have h1 := ihU ((W.functor (D τ)).map f)
    have h2 := ihW f
    change ((U.functor (D τ)).map ((W.functor (D τ)).map f)).hom ≫ ((ω τ U _).hom ≫
        wordB k m U ◁ (ω τ W M').hom ≫ (α_ _ _ _).inv) = ((ω τ U _).hom ≫
        wordB k m U ◁ (ω τ W M).hom ≫ (α_ _ _ _).inv) ≫ (wordB k m U ≫ wordB k m W) ◁ f.hom
    rw [reassoc_of% h1, ← Bicategory.whiskerLeft_comp_assoc, h2, Bicategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right]
    simp only [Category.assoc]

/-- Conjugation of a morphism `W(M) ⟶ W'(M)` by `ω`. -/
noncomputable def cj {W W' : Word (Fin n)} {M : Vcat k n m}
    (g : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M) : wordB k m W ≫ M.obj ⟶ wordB k m W' ≫ M.obj :=
  (ω τ W M).inv ≫ g.hom ≫ (ω τ W' M).hom

variable {τ}

omit [IsDomain k] in
lemma Vcat_add_hom' {X Y : Vcat k n m} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
omit [IsDomain k] in
lemma Vcat_smul_hom' {X Y : Vcat k n m} (c : k) (f : X ⟶ Y) : (c • f).hom = c • f.hom := rfl
omit [IsDomain k] in
lemma Vcat_zero_hom' {X Y : Vcat k n m} : (0 : X ⟶ Y).hom = 0 := rfl

lemma cj_comp {W W' W'' : Word (Fin n)} {M : Vcat k n m}
    (g : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M)
    (g' : (W'.functor (D τ)).obj M ⟶ (W''.functor (D τ)).obj M) :
    cj τ (g ≫ g') = cj τ g ≫ cj τ g' := by
  simp [cj]

lemma cj_id (W : Word (Fin n)) (M : Vcat k n m) : cj τ (𝟙 ((W.functor (D τ)).obj M)) = 𝟙 _ := by
  simp [cj]

lemma cj_add {W W' : Word (Fin n)} {M : Vcat k n m}
    (g g' : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M) :
    cj τ (g + g') = cj τ g + cj τ g' := by
  simp [cj, Vcat_add_hom', Preadditive.add_comp, Preadditive.comp_add]

lemma cj_smul {W W' : Word (Fin n)} {M : Vcat k n m} (c : k)
    (g : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M) :
    cj τ (c • g) = c • cj τ g := by
  simp [cj, Vcat_smul_hom']

lemma cj_zero {W W' : Word (Fin n)} {M : Vcat k n m} :
    cj τ (0 : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M) = 0 := by
  simp [cj]

lemma cj_sum {W W' : Word (Fin n)} {M : Vcat k n m} {ι : Type*} (t : Finset ι)
    (g : ι → ((W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M)) :
    cj τ (∑ i ∈ t, g i) = ∑ i ∈ t, cj τ (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cj_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cj_add, ih]

lemma cj_injective {W W' : Word (Fin n)} {M : Vcat k n m}
    {g g' : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M} (h : cj τ g = cj τ g') : g = g' := by
  ext
  have := congrArg (fun x => (ω τ W M).hom ≫ x ≫ (ω τ W' M).inv) h
  simpa [cj] using this

/-! ### Generators -/

lemma cj_x (i : Fin n) (M : Vcat k n m) :
    cj (W := .E i) (W' := .E i) τ (((D τ).x i).app M) = xGlobal i ▷ M.obj := by
  simp [cj, ω_E]

lemma cj_τ (i j : Fin n) (M : Vcat k n m) :
    cj (W := .comp (.E i) (.E j)) (W' := .comp (.E j) (.E i)) τ (((D τ).τ i j).app M) =
      τ i j ▷ M.obj := by
  simp [cj, ω_comp, ω_E]

lemma cj_η (i : Fin n) (M : Vcat k n m) :
    cj (W := .one) (W' := .comp (.F i) (.E i)) τ (((D τ).η i).app M) = cupGlobal i ▷ M.obj := by
  simp [cj, ω_comp, ω_E, ω_F, ω_one]

lemma cj_ε (i : Fin n) (M : Vcat k n m) :
    cj (W := .comp (.E i) (.F i)) (W' := .one) τ (((D τ).ε i).app M) = capGlobal i ▷ M.obj := by
  simp [cj, ω_comp, ω_E, ω_F, ω_one]

lemma cj_lampV {μ : WeakComp n m} (p : Rinv k m (L μ)) (M : Vcat k n m) :
    cj (W := .one) (W' := .one) τ (lampV p M) = polyG k m μ p ▷ M.obj := by
  simp only [cj, ω_one, Iso.symm_inv, Iso.symm_hom]
  rw [polyG, ← GrAlg.lmul_comp]
  change (λ_ M.obj).hom ≫ lamp p M.obj ≫ (λ_ M.obj).inv = _
  rw [lamp, ← lmul_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

lemma cj_whiskerLeft (U : Word (Fin n)) {W W' : Word (Fin n)} {M : Vcat k n m}
    (g : (W.functor (D τ)).obj M ⟶ (W'.functor (D τ)).obj M) :
    cj (W := .comp U W) (W' := .comp U W') τ ((U.functor (D τ)).map g) =
      (α_ _ _ _).hom ≫ wordB k m U ◁ cj τ g ≫ (α_ _ _ _).inv := by
  simp only [cj, ω_comp, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    Iso.symm_inv, Iso.symm_hom, Category.assoc]
  erw [ω_naturality_assoc]
  simp only [Bicategory.whiskerLeft_comp]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

lemma cj_whiskerRight (U : Word (Fin n)) {W W' : Word (Fin n)} {M : Vcat k n m}
    (g : (W.functor (D τ)).obj ((U.functor (D τ)).obj M) ⟶
      (W'.functor (D τ)).obj ((U.functor (D τ)).obj M)) :
    cj (W := .comp W U) (W' := .comp W' U) (M := M) τ g =
      (α_ _ _ _).hom ≫ wordB k m W ◁ (ω τ U M).inv ≫ cj τ g ≫ wordB k m W' ◁ (ω τ U M).hom ≫
        (α_ _ _ _).inv := by
  simp [cj, ω_comp]

end Vmn

end CatSW
