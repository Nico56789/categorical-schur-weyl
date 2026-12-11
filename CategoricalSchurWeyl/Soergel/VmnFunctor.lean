/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.VmnGlobal

/-!
# The 2-representation `𝒱_{m,n}` and the functor `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` (paper, §6)

We feed the bimodules `E_i = Ebimod i`, `F_i = Fbimod i`, the adjunction `adjGlobal i`
(`F_i ⊣ E_i` in Mathlib's orientation, i.e. the paper's `E_i ⊣ F_i`) and the dots `xGlobal i`
(VmnGlobal.lean), together with an arbitrary family of crossings
`τ i j : E_i ≫ E_j ⟶ E_j ≫ E_i`, into the abstract bicategorical machinery of
`DoubleCentralizer/Bicategory.lean`:

* `regularData τ : RegularData (GrAlg k) (AA k n m) (RR k m) (Fin n) (Wt n)`;
* `Vcat = 𝒱_{m,n}` (the objects `PV`), `Bcat = 𝓑` (singular Soergel bimodules `Pℬ k m`);
* `D τ : KMData k (Fin n) (Wt n) Vcat`, with `E_i = Ebimod i ≫ -`, `F_i = Fbimod i ≫ -`;
* `Φ τ : Bcat ⥤ StrEquivEnd (D τ)` (`B ↦ (- ≫ B, ζ^B)`), a monoidal functor: Lemma 6.2,
  Lemma 6.3 and Proposition 6.4 of the paper (`lemma_6_2`, `lemma_6_3`, `prop_6_4`).

Nothing here depends on the form of the crossings `τ`.

We also check the weight hypotheses of Definition 4.2 used by Theorem 6.9 / 6.12
(`hE`, `hF`, `horth`, `ht`, `hht`, `Supp`, `N`, `hN`, `hzero` of `RelHyp`,
DoubleCentralizer/MainRelations.lean): `D_hE`, `D_hF`, `D_horth`, `ht_α'`, `Supp`, `D_hN`,
`D_hzero`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-- The 2-representation datum of `𝒱_{m,n}` in the bicategory `GrAlg k`, for an arbitrary family of
crossings `τ`: `T = AA k n m`, `pt = RR k m`, `𝒱 = PV`, `𝓑 = Pℬ k m`, weights `wtZ`,
`E_i = Ebimod i`, `F_i = Fbimod i`, the adjunction `adjGlobal i`, the dots `xGlobal i`. -/
noncomputable def regularData (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶
    Ebimod k m j ≫ Ebimod k m i) :
    RegularData (GrAlg k) (AA k n m) (RR k m) (Fin n) (Wt n) where
  PV := PV k n m
  Pℬ := Pℬ k m
  Pℬ_monoidal := inferInstance
  wt lam := wtZ k m lam
  wt_iso _ := inferInstance
  E i := Ebimod k m i
  F i := Fbimod k m i
  adj i := adjGlobal i
  x i := xGlobal i
  τ := τ
  PV_E i _ h := h.E i
  PV_F i _ h := h.F i
  PV_action _ _ h hB := h.comp_right hB
  wt_action _ _ B h _ := h.comp_right B

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

variable (k n m) in
/-- The category `𝒱_{m,n}` (a full subcategory of `(AA, RR)`-bimodules). -/
abbrev Vcat := (PV k n m).FullSubcategory

variable (k m) in
/-- The monoidal category `𝓑 = ^∅𝓑^∅` of singular Soergel bimodules. -/
abbrev Bcat := (Pℬ k m).FullSubcategory

/-- The 2-representation data `(E_i, F_i, x_i, τ_ij)` on `𝒱_{m,n}`. -/
noncomputable abbrev D : KMData k (Fin n) (Wt n) (Vcat k n m) := (regularData τ).kmData (k := k)

/-- The functor `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ (- ⊗_R B, ζ^B)` (paper, Section 6). -/
noncomputable abbrev Φ : Bcat k m ⥤ StrEquivEnd (D τ) := (regularData τ).functor k

/-- **Proposition 6.4**: `Φ` is monoidal. -/
noncomputable instance : (Φ τ).Monoidal := inferInstanceAs ((regularData τ).functor k).Monoidal

/-! ### Lemma 6.2, Lemma 6.3, Proposition 6.4 -/

/-- **Lemma 6.2** (`StrEq`): for `B ∈ 𝓑`, the functor `- ⊗_R B : 𝒱_{m,n} → 𝒱_{m,n}` together
with the isomorphisms `ζ^B_i : E_i(- ⊗ B) ≅ (E_i -) ⊗ B` given by associativity is strongly
equivariant ("both proofs boil down to the fact that `𝒜` acts by tensoring on the left while
`𝓑` acts by tensoring on the right").  Concretely, `(Φ τ).obj B : StrEquivEnd (D τ)` (whose
existence is the content of the lemma) has underlying functor `- ≫ B` and `ζ` the associators. -/
theorem lemma_6_2 (B : Bcat k m) :
    (∀ M : Vcat k n m, (((Φ τ).obj B).G.obj M).obj = M.obj ≫ B.obj) ∧
      (∀ {M N : Vcat k n m} (f : M ⟶ N), (((Φ τ).obj B).G.map f).hom = f.hom ▷ B.obj) ∧
      ∀ (i : Fin n) (M : Vcat k n m),
        ((((Φ τ).obj B).ζ i).hom.app M).hom = (α_ (Ebimod k m i) M.obj B.obj).inv :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Lemma 6.3** (`NatStrEq`): a morphism `f : B ⟶ B'` in `𝓑` gives a morphism of strongly
equivariant functors `(- ⊗ B, ζ^B) ⟶ (- ⊗ B', ζ^{B'})` with components `M ⊗ f`. -/
theorem lemma_6_3 {B B' : Bcat k m} (f : B ⟶ B') :
    ∃ θ : (Φ τ).obj B ⟶ (Φ τ).obj B', ∀ M : Vcat k n m, (θ.nat.app M).hom = M.obj ◁ f.hom :=
  ⟨(Φ τ).map f, fun _ => rfl⟩

open Functor.LaxMonoidal in
/-- **Proposition 6.4** (`prop:right-monoidal`): `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`,
`B ↦ (- ⊗_R B, ζ^B)`, is a monoidal functor; its structure isomorphisms are given by the
associator `(M ⊗ B) ⊗ B' ≅ M ⊗ (B ⊗ B')` and the right unitor `M ≅ M ⊗ R`. -/
theorem prop_6_4 : Nonempty (Φ τ).Monoidal ∧
    (∀ (B B' : Bcat k m) (M : Vcat k n m),
      ((μ (Φ τ) B B').nat.app M).hom = (α_ M.obj B.obj B'.obj).hom) ∧
    ∀ M : Vcat k n m, ((ε (Φ τ)).nat.app M).hom = (ρ_ M.obj).inv :=
  ⟨⟨inferInstance⟩, fun _ _ _ => rfl, fun _ => rfl⟩

/-! ### Unfolding lemmas -/

section Unfold

variable (B B' : Bcat k m) (M N : Vcat k n m) (i j : Fin n) (lam : Wt n)

@[simp] lemma Φ_obj_G_obj_obj : (((Φ τ).obj B).G.obj M).obj = M.obj ≫ B.obj := rfl

@[simp] lemma Φ_obj_G_map_hom {M N : Vcat k n m} (f : M ⟶ N) :
    (((Φ τ).obj B).G.map f).hom = f.hom ▷ B.obj := rfl

@[simp] lemma Φ_map_nat_app_hom {B B' : Bcat k m} (f : B ⟶ B') :
    (((Φ τ).map f).nat.app M).hom = M.obj ◁ f.hom := rfl

@[simp] lemma Φ_obj_ζ_hom_app_hom :
    ((((Φ τ).obj B).ζ i).hom.app M).hom = (α_ (Ebimod k m i) M.obj B.obj).inv := rfl

@[simp] lemma Φ_obj_ζ_inv_app_hom :
    ((((Φ τ).obj B).ζ i).inv.app M).hom = (α_ (Ebimod k m i) M.obj B.obj).hom := rfl

@[simp] lemma D_wt : (D τ).wt lam M ↔ wtZ k m lam M.obj := Iff.rfl

@[simp] lemma D_E_obj_obj : (((D τ).E i).obj M).obj = Ebimod k m i ≫ M.obj := rfl

@[simp] lemma D_F_obj_obj : (((D τ).F i).obj M).obj = Fbimod k m i ≫ M.obj := rfl

@[simp] lemma D_E_map_hom {M N : Vcat k n m} (f : M ⟶ N) :
    (((D τ).E i).map f).hom = Ebimod k m i ◁ f.hom := rfl

@[simp] lemma D_F_map_hom {M N : Vcat k n m} (f : M ⟶ N) :
    (((D τ).F i).map f).hom = Fbimod k m i ◁ f.hom := rfl

@[simp] lemma D_x_app_hom : (((D τ).x i).app M).hom = xGlobal i ▷ M.obj := rfl

@[simp] lemma D_τ_app_hom : (((D τ).τ i j).app M).hom =
    (α_ (Ebimod k m i) (Ebimod k m j) M.obj).inv ≫ τ i j ▷ M.obj ≫
      (α_ (Ebimod k m j) (Ebimod k m i) M.obj).hom := rfl

/-- The unit of `E_i ⊣ F_i` on `𝒱_{m,n}`: `M ≅ 𝟙 ≫ M ⟶ (F_i ≫ E_i) ≫ M ≅ F_i ≫ (E_i ≫ M)`. -/
@[simp] lemma D_η_app_hom : (((D τ).η i).app M).hom =
    (λ_ M.obj).inv ≫ cupGlobal i ▷ M.obj ≫ (α_ (Fbimod k m i) (Ebimod k m i) M.obj).hom := rfl

/-- The counit of `E_i ⊣ F_i` on `𝒱_{m,n}`: `E_i ≫ (F_i ≫ M) ≅ (E_i ≫ F_i) ≫ M ⟶ 𝟙 ≫ M ≅ M`. -/
@[simp] lemma D_ε_app_hom : (((D τ).ε i).app M).hom =
    (α_ (Ebimod k m i) (Fbimod k m i) M.obj).inv ≫ capGlobal i ▷ M.obj ≫ (λ_ M.obj).hom := rfl

end Unfold

/-! ### The weight conditions of Definition 4.2 (hypotheses of `RelHyp`) -/

/-- `E_i` maps `𝒱_λ` to `𝒱_{λ + α_i}` (hypothesis `hE`). -/
theorem D_hE : ∀ (i : Fin n) (lam : Wt n) (M : Vcat k n m), (D τ).wt lam M →
    (D τ).wt (lam + α i) (((D τ).E i).obj M) :=
  fun i _ _ h => wtZ.E h i

/-- `F_i` maps `𝒱_λ` to `𝒱_{λ - α_i}` (hypothesis `hF`). -/
theorem D_hF : ∀ (i : Fin n) (lam : Wt n) (M : Vcat k n m), (D τ).wt lam M →
    (D τ).wt (lam - α i) (((D τ).F i).obj M) :=
  fun i _ _ h => wtZ.F h i

/-- Objects of different weights have no nonzero morphisms (hypothesis `horth`). -/
theorem D_horth : ∀ (lam mu : Wt n) (M M' : Vcat k n m), lam ≠ mu → (D τ).wt lam M →
    (D τ).wt mu M' → ∀ f : M ⟶ M', f = 0 :=
  fun _ _ _ _ hne h h' f => ObjectProperty.hom_ext _ (wtZ.hom_eq_zero h h' hne f.hom)

/-- The height function satisfies `ht (α i) = 1` (hypothesis `hht`, with `ht := Vmn.ht`). -/
theorem ht_α' : ∀ i : Fin n, ht (α i) = 1 := fun i => ht_α i

variable (n m) in
/-- The support of `𝒱_{m,n}`: the weights of weak compositions. -/
def Supp : Set (Wt n) := {lam | ∃ μ : WeakComp n m, ofComp μ = lam}

/-- The support is finite. -/
theorem Supp_finite : (Supp n m).Finite := support_finite

/-- The height is bounded by `N := n * m` on the support (hypothesis `hN`). -/
theorem D_hN : ∀ lam ∈ Supp n m, ht lam ≤ (n * m : ℤ) :=
  fun lam h => (support_ht_bounded lam h).2

/-- Objects whose weight is outside the support are zero (hypothesis `hzero`). -/
theorem D_hzero : ∀ lam, lam ∉ Supp n m → ∀ M : Vcat k n m, (D τ).wt lam M → IsZero M :=
  fun _ hlam M h => IsZero.of_full_of_faithful_of_isZero (PV k n m).ι M
    (wtZ.isZero h fun μ hμ => hlam ⟨μ, hμ⟩)

end Vmn

end CatSW
