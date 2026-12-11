/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Ind3
public import CategoricalSchurWeyl.Soergel.MainTheorems
public import CategoricalSchurWeyl.Soergel.VmnGlobal2

/-!
# Theorem 6.9 (`thm_fullness_Web`): local fullness, literal form

Paper, `paper/main.tex` l. 3053–3110:

> Allow a polynomial `p ∈ R^{L(ν)}` in any region of a diagram labelled by a weight `ν` in the
> support. [...]
> **Theorem 6.9.** Let `W, W' : λ → μ` be words in the `E_i` and `F_i`, with both weights in the
> support. Every bimodule map from `𝕍_{m,n}(W)` to `𝕍_{m,n}(W')` is a linear combination of
> images of diagrams with polynomials allowed in their regions.

`theorem_6_9 μ μ' W W' g : PolyDiag k m μ μ' W W' g` for every bimodule map (of any degree)
`g : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` between the `(R^{L(μ')}, R^{L(μ)})`-bimodules `VW k m μ μ' W`,
`VW k m μ μ' W'` (Thm69Basic.lean); `PolyDiag` is the class of Thm69Poly.lean.

## Proof

1. `g` defines the family `M ↦ g ⊗_{R^{L(μ)}} 1_{M_μ}` (`famOf g`) on the objects of weight `μ`
   of `𝒱_{m,n}`; it is natural and compatible with every `Φ(B) = - ⊗_R B` (`famOf_mem_linFamily`).
2. By `local_fullness` (for the Khovanov–Lauda datum, with the inputs of `externalKL`), it is a
   diagram family (`Diag`).
3. By induction on `Diag` (`realizes_of_diag`), every diagram family is `H ⊗ 1` for a bimodule
   map `H` all of whose weight pieces are in `PolyDiag`.
4. Evaluation at `R_μ` is injective (`real_Rmu_injective`), so `g = H` (on the piece `μ'`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "τ₀" => τKL k n m

/-! ### `ζ_{Φ(B), W}` in terms of `ω` -/

lemma coh_ζ {𝔅 : Type*} [Bicategory 𝔅] {a b : 𝔅} {U W : a ⟶ a} {M : a ⟶ b} {B : b ⟶ b}
    {S P Q R : a ⟶ b} (o : S ⟶ U ≫ P) (x : P ⟶ W ≫ M ≫ B) (y : W ≫ M ⟶ Q) (z : U ≫ Q ⟶ R) :
    o ≫ U ◁ (x ≫ (α_ W M B).inv ≫ y ▷ B) ≫ (α_ U Q B).inv ≫ z ▷ B =
      (o ≫ U ◁ x ≫ (α_ U W (M ≫ B)).inv) ≫ (α_ (U ≫ W) M B).inv ≫
        ((α_ U W M).hom ≫ U ◁ y ≫ z) ▷ B := by
  bicategory

lemma Φ_ζW_hom_app_hom (B : Bcat k m) (W : Word (Fin n)) (M : Vcat k n m) :
    ((((Φ τ₀).obj B).ζW W).hom.app M).hom =
      (ω τ₀ W (((Φ τ₀).obj B).G.obj M)).hom ≫ (α_ (wordB k m W) M.obj B.obj).inv ≫
        (ω τ₀ W M).inv ▷ B.obj := by
  induction W generalizing M with
  | one =>
    rw [StrEquivEnd.ζW_one_hom_app]
    simp only [ω_one, Iso.symm_hom, Iso.symm_inv]
    change 𝟙 (M.obj ≫ B.obj) = _
    bicategory
  | E i =>
    rw [StrEquivEnd.ζW_E, Φ_obj_ζ_hom_app_hom]
    simp [ω_E]
  | F i =>
    rw [StrEquivEnd.ζW_F, Φ_obj_ζ'_hom_app_hom]
    simp [ω_F]
  | comp U W ihU ihW =>
    rw [StrEquivEnd.ζW_comp_hom_app, ObjectProperty.FullSubcategory.comp_hom, ihU]
    erw [ω_naturality_assoc]
    rw [ihW]
    simp only [ω_comp, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Iso.symm_hom, Iso.symm_inv, Category.assoc]
    exact coh_ζ _ _ _ _

/-! ### Step 1: a bimodule map defines a `𝓑`-linear family -/

lemma coh_compat {𝔅 : Type*} [Bicategory 𝔅] {a b c : 𝔅} {W W' : a ⟶ a} {M : a ⟶ b} {B : b ⟶ c}
    {P P' : a ⟶ b} {Q Q' : a ⟶ c} (oW : P ≅ W ≫ M) (oW' : P' ≅ W' ≫ M) (o1 : Q ⟶ W ≫ M ≫ B)
    (o2 : Q' ≅ W' ≫ M ≫ B) (r : W ≫ M ⟶ W' ≫ M) (R : W ≫ M ≫ B ⟶ W' ≫ M ≫ B)
    (hR : R = (α_ W M B).inv ≫ r ▷ B ≫ (α_ W' M B).hom) :
    (o1 ≫ (α_ W M B).inv ≫ oW.inv ▷ B) ≫ (oW.hom ≫ r ≫ oW'.inv) ▷ B =
      (o1 ≫ R ≫ o2.inv) ≫ o2.hom ≫ (α_ W' M B).inv ≫ oW'.inv ▷ B := by
  subst hR
  simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

section Step1

variable {μ : WeakComp n m} {W W' : Word (Fin n)}

/-- The family `M ↦ H ⊗_{R^{L(μ)}} 1_{M_μ} : W(M) ⟶ W'(M)` on the objects of weight `μ`. -/
noncomputable def famH (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ) :
    WtFamily (D τ₀) (ofComp μ) W W' :=
  fun M _ => ObjectProperty.homMk ((ω τ₀ W M).hom ≫ real H M.obj ≫ (ω τ₀ W' M).inv)

lemma cj_famH (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ) (M : Vcat k n m)
    (h : (D τ₀).wt (ofComp μ) M) : cj τ₀ (famH H M h) = real H M.obj := by
  simp [cj, famH]

lemma famH_isNatural (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ) :
    (famH H).IsNatural := by
  intro M M' h h' f
  ext
  simp only [famH, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    Category.assoc]
  rw [← cancel_mono (ω τ₀ W' M').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ω_naturality, Iso.inv_hom_id_assoc, real_naturality, ← ω_naturality_assoc]

lemma famH_compat (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ) (B : Bcat k m) :
    ((Φ τ₀).obj B).CompatWith (famH H) := by
  intro M h
  ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Φ_ζW_hom_app_hom, Φ_ζW_hom_app_hom]
  exact coh_compat (ω τ₀ W M) (ω τ₀ W' M) (ω τ₀ W (((Φ τ₀).obj B).G.obj M)).hom
    (ω τ₀ W' (((Φ τ₀).obj B).G.obj M)) (real H M.obj) (real H (M.obj ≫ B.obj))
    (real_tensor H M.obj B.obj)

lemma famH_mem_linFamily (H : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ) :
    famH H ∈ LinFamily (Set.range (Φ τ₀).obj) (ofComp μ) W W' :=
  ⟨famH_isNatural H, by rintro _ ⟨B, rfl⟩; exact famH_compat H B⟩

end Step1

/-! ### Step 2: `local_fullness` -/

/-- Every `Φ(B)` respects the central elements `Zsys` (`- ⊗_R B` commutes with left
multiplications; no hypothesis on `n` is needed here, unlike Lemma 6.10 for arbitrary strongly
equivariant functors). -/
lemma Φ_respectsCentral (B : Bcat k m) : ((Φ τ₀).obj B).RespectsCentral (Zsys τ₀) := by
  intro lam z hz M h
  by_cases hex : ∃ μ : WeakComp n m, ofComp μ = lam
  · obtain ⟨μ, rfl⟩ := hex
    obtain ⟨p, hp⟩ := hz μ rfl
    rw [hp M h, hp _ (((Φ τ₀).obj B).map_wt _ M h)]
    ext
    simp only [lampV_hom, Φ_obj_G_obj_obj]
    exact (lamp_comp p M.obj B.obj).symm
  · have hz : IsZero M := D_hzero τ₀ lam (fun ⟨ν, hν⟩ => hex ⟨ν, hν⟩) M h
    exact (((Φ τ₀).obj B).G.map_isZero hz).eq_of_src _ _

/-- **Step 2**: every `𝓑`-linear family is a diagram (`local_fullness` for the Khovanov–Lauda
datum). -/
theorem diag_of_linFamily (lam : Wt n) (W W' : Word (Fin n)) :
    LinFamily (Set.range (Φ τ₀).obj) lam W W' ⊆ {a | Diag (D τ₀) pairing (Zsys τ₀) lam W W' a} := by
  have hext := externalKL k n m
  obtain ⟨η', ε', hη', hε', htri₁, htri₂⟩ := hext.second_adj
  exact local_fullness (D τ₀) (Zsys τ₀) α pairing (D_hE τ₀) (D_hF τ₀) (D_horth τ₀) ht ht_α'
    (Supp n m) (n * m) D_hN (D_hzero τ₀) (Zsys_isNatural τ₀) (Set.range (Φ τ₀).obj)
    (by rintro _ ⟨B, rfl⟩; exact Φ_respectsCentral B) (hbase τ₀) hext.hσ hext.hρpos hext.hρneg
    η' ε' hη' hε' htri₁ htri₂ lam W W'

/-! ### Theorem 6.9 -/

/-- **Theorem 6.9** (`thm_fullness_Web`, paper l. 3058–3062). Let `W, W'` be words in the `E_i`
and `F_i`, starting at the weight `μ` and seen in the target weight `μ'` (both in the support,
i.e. weak compositions). Every bimodule map (of any degree)
`g : 𝕍_{m,n}(W)1_μ ⟶ 𝕍_{m,n}(W')1_μ` of graded `(R^{L(μ')}, R^{L(μ)})`-bimodules is a linear
combination of images of diagrams with polynomials allowed in their regions (`PolyDiag`). -/
theorem theorem_6_9 (μ μ' : WeakComp n m) (W W' : Word (Fin n))
    (g : VW k m μ μ' W ⟶ VW k m μ μ' W') : PolyDiag k m μ μ' W W' g := by
  have hdiag := diag_of_linFamily (ofComp μ) W W' (famH_mem_linFamily (liftP μ' g))
  obtain ⟨H, hp, hr⟩ := realizes_of_diag hdiag μ rfl
  have e : liftP μ' g = H := by
    apply real_Rmu_injective
    have := hr (RV k μ) (wt_RV μ)
    rw [cj_famH] at this
    exact this
  have := hp μ'
  rwa [← e, pieceMap_liftP] at this

end Vmn

end CatSW
