/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.Main
public import CategoricalSchurWeyl.DoubleCentralizer.LocalFullness

/-!
# Abstract Theorem 6.12 in terms of the relations of a 2-representation

The abstract Proposition 6.11 (`essSurj_of_generator`) has the hypothesis `h_full` (every
morphism `W(R₀) ⟶ W'(R₀)` is the value at `R₀` of a diagram with central elements in its
regions).  In the paper this is deduced from Webster's local fullness theorem (Theorem 6.9,
`local_fullness`) using the sentence "Since `L(μ₀) = ∅`, evaluating a word at `R_{μ₀}` just gives
its defining bimodule", i.e. `𝒱_{μ₀} = 𝓑` with `R_{μ₀}` the monoidal unit.  This file

1. formalizes that step abstractly (`exists_linFamily_extension`): every
   `φ : W(R₀) ⟶ W'(R₀)` extends to a `𝒢`-linear family (`LinFamily`, `𝒢 = Set.range Φ.obj`),
   provided `Φ` is monoidal, every object of weight `μ₀` is some `Φ_B(R₀)` and `B ↦ Φ_B(R₀)` is
   full;
2. assembles the final abstract form of Theorem 6.12 (`isEquivalence_of_relations`,
   `CommutingAction.isEquivalence_of_relations`, `CommutingAction.equivalenceOfRelations`,
   `CommutingAction.equivalenceOfRelations_isMonoidal`).

## Proof of the extension lemma

For `φ` and a strongly equivariant `G` put `cand_G := ζ_{G,W'}⁻¹ ∘ G(φ) ∘ ζ_{G,W}` at `R₀`
(`MainRelations.cand`).  Strongly equivariant natural transformations `θ : G ⟶ H` intertwine
these candidates (`cand_naturality`, from `Hom.commW`); `cand_{𝟙} = φ`; and
`cand_{G ⊗ H}` is `cand_G` conjugated by `ζ_{H,-}` (`cand_tensor`, from the formula
`StrEquivEnd.tensor_ζW_hom_app` for `ζW` of a composite).  For `M ≅ Φ_{B_M}(R₀)` one sets
`a_M := W'(β_M) ∘ cand_{Φ B_M} ∘ W(β_M)⁻¹` (`MainRelations.extFamily`); by fullness of
`B ↦ Φ_B(R₀)` it satisfies `a_M ∘ W(g) = W'(g) ∘ cand_{Φ B}` for every `g : Φ_B(R₀) ⟶ M`
(`extFamily_spec`), from which naturality, the value `φ` at `R₀` (via the unit isomorphism of
`Φ`) and the compatibility with every `Φ_{B''}` (via the tensorator of `Φ`) follow.

## Hypotheses of `isEquivalence_of_relations` and the paper

Recall that `Φ : ℬ ⥤ End_𝒜(𝒱)^rev` is the paper's `F`, `B ↦ (- ⊗_R B, ζ^B)` (Lemmas 6.2, 6.3),
and `[Φ.Monoidal]` is Proposition 6.4 (`prop:right-monoidal`).

* Proposition 6.6 (`f-f`), full faithfulness, generator `R_ω` of weight `ω`:
  - `h_inj`: "`F(f)_{R_ω}` is just `f`";
  - `h_lift`: a morphism `B ⟶ B'` of right `R`-modules commuting with `End(R_ω)` (i.e. with
    multiplication by `p ∈ R`) is a bimodule map;
  - `h_genω`: for `M ∈ 𝒱_ω` the maps `h_y : R_ω ⟶ M`, `y ∈ M`, are jointly epimorphic after
    applying `- ⊗_R B`;
  - `h_reach`: every weight reaches `ω` by functors `E_i`, `F_i` faithful on the relevant weight
    subcategory, and direct summands.
* Theorem 6.9 (`thm_fullness_Web`, Webster), with `𝒢 = Set.range Φ.obj` (the functors
  `- ⊗_R B`):
  - `hE`, `hF`: (R2), `E_i 𝒱_λ ⊆ 𝒱_{λ+α_i}`, `F_i 𝒱_λ ⊆ 𝒱_{λ-α_i}`;
  - `horth`: `𝒱 = ⨁_λ 𝒱_λ` (no morphisms between different weights);
  - `ht`, `hht`, `Supp`, `N`, `hN`, `hzero`: finiteness of the set of weights `WC_{n+1}(m)`;
  - `hσ`, `hρpos`, `hρneg`: the inversion relations (R4);
  - `η'`, `ε'`, `hη'`, `hε'`, `htri₁`, `htri₂`: the second adjunction `F_i ⊣ E_i`, whose unit and
    counit are diagrams (in `𝒜_{n+1}` the cups/caps of the other orientation);
  - `hbase`: the `𝒢`-linear endomorphisms of the identity of `𝒱_λ` are the central elements
    (bimodule endomorphisms of `R^{L(λ)}` are multiplications by polynomials), the empty-word case.
* Central elements: `Z` (multiplication by polynomials), `hZnat` (they are natural),
  `hZ` (Lemma 6.10, `lem:Rlinear`: every strongly equivariant functor respects them).
* The generator `R₀ = R_{μ₀}` of weight `μ₀` (Section 6, before Lemma `lem:merge-split`:
  "Since `L(μ₀) = ∅`, we have `𝒱_{μ₀} = 𝓑`, and `R_{μ₀}` is the monoidal unit"):
  - `h_img`: every object of `𝒱_{μ₀} = 𝓑` is `R_{μ₀} ⊗_R B ≅ B`;
  - `h_gen₀`: Lemma 6.8 (`gen_lem`), every object is a direct summand of a sum of `W(R_{μ₀})`;
  - `h_fullR`: `B ↦ R_{μ₀} ⊗_R B ≅ B` is full (it is the identity of `𝓑`).

`hZ` replaces the hypothesis `h𝒢 : ∀ G ∈ 𝒢, G.RespectsCentral Z` of `local_fullness`, which it
implies.
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory

universe w v u v₁ u₁

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
variable {D : KMData k I Λ V}

namespace StrEquivEnd

/-- `ζW` of a tensor product (`(G ⊗ H).G = G.G ⋙ H.G`, paper: `H ∘ G`): first move `H`, then
`G`, past the word. -/
lemma tensor_ζW_hom_app (G H : StrEquivEnd D) (W : Word I) (M : V) :
    ((G ⊗ H).ζW W).hom.app M =
      (H.ζW W).hom.app (G.G.obj M) ≫ H.G.map ((G.ζW W).hom.app M) := by
  induction W generalizing M with
  | one => simp
  | E i => rfl
  | F i => exact comp_ζ'_hom_app G H i M
  | comp W W' ihW ihW' =>
      rw [ζW_comp_hom_app, ζW_comp_hom_app, ζW_comp_hom_app, ihW', ihW]
      have n := (H.ζW W).hom.naturality ((G.ζW W').hom.app M)
      simp only [Functor.comp_obj, Functor.comp_map] at n
      simp only [Functor.comp_obj, Functor.map_comp, Category.assoc]
      rw [reassoc_of% n]
      exact (Category.assoc _ _ _).symm.trans (congrArg _ (H.G.map_comp _ _).symm)

/-- `ζW` of the monoidal unit is the identity. -/
@[simp] lemma tensorUnit_ζW_hom_app (W : Word I) (M : V) :
    ((𝟙_ (StrEquivEnd D)).ζW W).hom.app M = 𝟙 _ := by
  induction W generalizing M with
  | one => simp
  | E i => exact tensorUnit_ζ_hom_app i M
  | F i =>
      change ((one D).ζ' i).hom.app M = 𝟙 _
      simp [ζ']
  | comp W W' ihW ihW' =>
      rw [ζW_comp_hom_app, ihW', ihW]
      simp

end StrEquivEnd

namespace MainRelations

open StrEquivEnd

section cand

variable (R₀ : V) {W W' : Word I} (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀)

/-- The *candidate value* at `G(R₀)` of the extension of `φ`:
`W(G R₀) ≅ G(W R₀) ⟶ G(W' R₀) ≅ W'(G R₀)` (via `ζ_{G,W}`, `G(φ)`, `ζ_{G,W'}⁻¹`). -/
noncomputable def cand (G : StrEquivEnd D) :
    (W.functor D).obj (G.G.obj R₀) ⟶ (W'.functor D).obj (G.G.obj R₀) :=
  (G.ζW W).hom.app R₀ ≫ G.G.map φ ≫ (G.ζW W').inv.app R₀

/-- The candidate values are compatible with every strongly equivariant natural
transformation `θ : G ⟶ H` (evaluated at `R₀`). -/
lemma cand_naturality {G H : StrEquivEnd D} (θ : G ⟶ H) :
    (W.functor D).map (θ.nat.app R₀) ≫ cand R₀ φ H =
      cand R₀ φ G ≫ (W'.functor D).map (θ.nat.app R₀) := by
  have h1 := Hom.commW θ W R₀
  have h2 := Hom.commW θ W' R₀
  have n := θ.nat.naturality φ
  have h2' : θ.nat.app ((W'.functor D).obj R₀) ≫ (H.ζW W').inv.app R₀ =
      (G.ζW W').inv.app R₀ ≫ (W'.functor D).map (θ.nat.app R₀) := by
    rw [← cancel_epi ((G.ζW W').hom.app R₀), reassoc_of% h2]
    simp
  simp only [cand]
  rw [← reassoc_of% h1, ← reassoc_of% n, h2']
  simp

/-- The candidate value of the unit is `φ`. -/
@[simp] lemma cand_tensorUnit : cand R₀ φ (𝟙_ (StrEquivEnd D)) = φ := by
  have : ((𝟙_ (StrEquivEnd D)).ζW W').inv.app R₀ = 𝟙 _ := by
    have h := ((𝟙_ (StrEquivEnd D)).ζW W').hom_inv_id_app R₀
    rw [tensorUnit_ζW_hom_app] at h
    exact (Category.id_comp _).symm.trans h
  simp only [cand, this, tensorUnit_ζW_hom_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The candidate value of a tensor product `G ⊗ H` (paper: `H ∘ G`). -/
lemma cand_tensor (G H : StrEquivEnd D) :
    cand R₀ φ (G ⊗ H) = (H.ζW W).hom.app (G.G.obj R₀) ≫ H.G.map (cand R₀ φ G) ≫
      (H.ζW W').inv.app (G.G.obj R₀) := by
  have hinv : ((G ⊗ H).ζW W').inv.app R₀ =
      H.G.map ((G.ζW W').inv.app R₀) ≫ (H.ζW W').inv.app (G.G.obj R₀) := by
    rw [← cancel_epi (((G ⊗ H).ζW W').hom.app R₀), Iso.hom_inv_id_app, tensor_ζW_hom_app]
    simp only [Category.assoc, Functor.comp_obj]
    rw [← H.G.map_comp_assoc, Iso.hom_inv_id_app]
    simp
  simp only [cand, hinv, tensor_ζW_hom_app, Functor.map_comp, Category.assoc]
  rfl

end cand

section extension

variable {ℬ : Type*} [Category ℬ] (Φ : ℬ ⥤ StrEquivEnd D)
  {mu0 : Λ} {R₀ : V} {W W' : Word I} (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀)

/-- Under (h_fullR), the candidate values at the objects `Φ_B(R₀)` are compatible with *every*
morphism `u : Φ_B(R₀) ⟶ Φ_{B'}(R₀)`. -/
lemma cand_comm_of_full
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g)
    {B B' : ℬ} (u : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀) :
    (W.functor D).map u ≫ cand R₀ φ (Φ.obj B') = cand R₀ φ (Φ.obj B) ≫ (W'.functor D).map u := by
  obtain ⟨f, rfl⟩ := h_fullR B B' u
  exact cand_naturality R₀ φ (Φ.map f)

variable (mu0) in
/-- The extension of `φ` to a family indexed by the objects of weight `mu0`: for `M` of weight
`mu0` choose `B_M` and `β_M : Φ_{B_M}(R₀) ≅ M` (by `h_img`) and put
`a_M := W(β_M)⁻¹ ≫ cand_{B_M} ≫ W'(β_M)`. -/
noncomputable def extFamily
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M)) :
    WtFamily D mu0 W W' := fun M h =>
  (W.functor D).map (h_img M h).choose_spec.some.inv ≫ cand R₀ φ (Φ.obj (h_img M h).choose) ≫
    (W'.functor D).map (h_img M h).choose_spec.some.hom

/-- The characteristic property of the extension: for every `B` and every morphism
`g : Φ_B(R₀) ⟶ M`, `W(g) ≫ a_M = cand_B ≫ W'(g)`. -/
lemma extFamily_spec
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g)
    (B : ℬ) (M : V) (h : D.wt mu0 M) (g : (Φ.obj B).G.obj R₀ ⟶ M) :
    (W.functor D).map g ≫ extFamily Φ mu0 φ h_img M h =
      cand R₀ φ (Φ.obj B) ≫ (W'.functor D).map g := by
  have key := cand_comm_of_full Φ φ h_fullR (g ≫ (h_img M h).choose_spec.some.inv)
  simp only [Functor.map_comp, Category.assoc] at key
  simp only [extFamily]
  rw [reassoc_of% key, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

lemma extFamily_isNatural
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g) :
    (extFamily Φ mu0 φ h_img).IsNatural := by
  intro M M' h h' f
  set β := (h_img M h).choose_spec.some
  rw [← cancel_epi ((W.functor D).map β.hom),
    reassoc_of% (extFamily_spec Φ φ h_img h_fullR _ M h β.hom), ← Functor.map_comp_assoc,
    extFamily_spec Φ φ h_img h_fullR _ M' h' (β.hom ≫ f), Functor.map_comp]

lemma extFamily_apply_R₀ [MonoidalCategory ℬ] [Φ.Monoidal] (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g) :
    extFamily Φ mu0 φ h_img R₀ hR₀ = φ := by
  let e : (Φ.obj (𝟙_ ℬ)).G.obj R₀ ≅ R₀ :=
    ((StrEquivEnd.forget D).mapIso (Functor.Monoidal.εIso Φ).symm).app R₀
  have h1 := extFamily_spec Φ φ h_img h_fullR (𝟙_ ℬ) R₀ hR₀ e.hom
  have h2 := cand_naturality R₀ φ (Functor.Monoidal.εIso Φ).inv
  rw [cand_tensorUnit] at h2
  rw [← cancel_epi ((W.functor D).map e.hom), h1]
  exact h2.symm

/-- Compatibility of the extension with the functors `Φ_{B''}`.  For `M ≅ Φ_B(R₀)` one uses
`Φ_{B''}(M) ≅ Φ_{B''}(Φ_B(R₀)) = (Φ_B ⊗ Φ_{B''})(R₀) ≅ Φ_{B ⊗ B''}(R₀)` (the tensorator of `Φ`,
an isomorphism in `End_𝒜(𝒱)`). -/
lemma extFamily_compat [MonoidalCategory ℬ] [Φ.Monoidal]
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g) (B'' : ℬ) :
    (Φ.obj B'').CompatWith (extFamily Φ mu0 φ h_img) := by
  intro M h
  set G := Φ.obj B'' with hG
  set B := (h_img M h).choose
  set β : (Φ.obj B).G.obj R₀ ≅ M := (h_img M h).choose_spec.some
  let m : (Φ.obj (B ⊗ B'')).G.obj R₀ ⟶ G.G.obj ((Φ.obj B).G.obj R₀) :=
    (Functor.Monoidal.μIso Φ B B'').inv.nat.app R₀
  let e : (Φ.obj (B ⊗ B'')).G.obj R₀ ≅ G.G.obj M :=
    ((StrEquivEnd.forget D).mapIso (Functor.Monoidal.μIso Φ B B'').symm).app R₀ ≪≫ G.G.mapIso β
  have he : e.hom = m ≫ G.G.map β.hom := rfl
  have hβ := extFamily_spec Φ φ h_img h_fullR B M h β.hom
  have hX := extFamily_spec Φ φ h_img h_fullR (B ⊗ B'') (G.G.obj M) (G.map_wt mu0 M h) e.hom
  have hm := cand_naturality R₀ φ (Functor.Monoidal.μIso Φ B B'').inv
  have ht := cand_tensor R₀ φ (Φ.obj B) G
  have nW := (G.ζW W).hom.naturality β.hom
  have nW' := (G.ζW W').hom.naturality β.hom
  simp only [Functor.comp_obj, Functor.comp_map] at nW nW'
  rw [← cancel_epi ((W.functor D).map e.hom)]
  have L : (W.functor D).map e.hom ≫ (G.ζW W).hom.app M ≫ G.G.map (extFamily Φ mu0 φ h_img M h) =
      (W.functor D).map m ≫ (G.ζW W).hom.app ((Φ.obj B).G.obj R₀) ≫
        G.G.map (cand R₀ φ (Φ.obj B)) ≫ G.G.map ((W'.functor D).map β.hom) := by
    rw [he, Functor.map_comp, Category.assoc, reassoc_of% nW, ← G.G.map_comp, hβ, G.G.map_comp]
  have R : (W.functor D).map e.hom ≫ extFamily Φ mu0 φ h_img (G.G.obj M) (G.map_wt mu0 M h) ≫
      (G.ζW W').hom.app M =
      (W.functor D).map m ≫ (G.ζW W).hom.app ((Φ.obj B).G.obj R₀) ≫
        G.G.map (cand R₀ φ (Φ.obj B)) ≫ G.G.map ((W'.functor D).map β.hom) := by
    rw [reassoc_of% hX, he, Functor.map_comp, Category.assoc, nW']
    erw [← reassoc_of% hm]
    rw [ht]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rfl
  exact L.trans R.symm

end extension

end MainRelations

open MainRelations

/-- **The extension lemma** (paper: `𝒱_{μ₀} = 𝓑` and `R_{μ₀}` is its monoidal unit, used in the
proof of Proposition 6.11).  If every object of weight `mu0` is some `Φ_B(R₀)` (`h_img`) and
`B ↦ Φ_B(R₀)` is full (`h_fullR`), then every morphism `φ : W(R₀) ⟶ W'(R₀)` is the value at `R₀`
of a natural family of morphisms `W(M) ⟶ W'(M)` (`M` of weight `mu0`) compatible with all the
functors `Φ_B` (i.e. a `𝒢`-linear family for `𝒢 = Set.range Φ.obj`). -/
theorem exists_linFamily_extension {ℬ : Type*} [Category ℬ] [MonoidalCategory ℬ]
    (Φ : ℬ ⥤ StrEquivEnd D) [Φ.Monoidal] (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g)
    (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀) :
    ∃ a ∈ LinFamily (Set.range Φ.obj) mu0 W W', a R₀ hR₀ = φ := by
  refine ⟨extFamily Φ mu0 φ h_img, ⟨extFamily_isNatural Φ φ h_img h_fullR, ?_⟩,
    extFamily_apply_R₀ Φ φ hR₀ h_img h_fullR⟩
  rintro G ⟨B'', rfl⟩
  exact extFamily_compat Φ φ h_img h_fullR B''

/-! ## Part 2: the abstract Theorem 6.12 in terms of the relations of a 2-representation -/

section relations

variable [AddCommGroup Λ] {ℬ : Type*} [Category ℬ] [MonoidalCategory ℬ]

/-- **Local fullness at `R₀`** (the hypothesis `h_full` of `essSurj_of_generator`), deduced from
`local_fullness` (Theorem 6.9) and `exists_linFamily_extension` (`𝒱_{μ₀} = 𝓑`): every morphism
`W(R₀) ⟶ W'(R₀)` is the value at `R₀` of a diagram with central elements in its regions. -/
theorem h_full_of_relations (Φ : ℬ ⥤ StrEquivEnd D) [Φ.Monoidal]
    -- weights and finite support (hypotheses of `local_fullness`)
    (α : I → Λ) (pairing : Λ → I → ℤ)
    (hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
    (hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))
    (horth : ∀ (lam mu : Λ) (M M' : V), lam ≠ mu → D.wt lam M → D.wt mu M' →
      ∀ f : M ⟶ M', f = 0)
    (ht : Λ →+ ℤ) (hht : ∀ i, ht (α i) = 1) (Supp : Set Λ) (N : ℤ)
    (hN : ∀ lam ∈ Supp, ht lam ≤ N)
    (hzero : ∀ lam, lam ∉ Supp → ∀ M, D.wt lam M → Limits.IsZero M)
    -- inversion relations (R4)
    (hσ : ∀ i j, i ≠ j → IsIso (D.σ i j))
    (hρpos : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = c → ∀ M, D.wt lam M →
      D.RhoPosInvertibleAt i c M)
    (hρneg : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, D.wt lam M →
      D.RhoNegInvertibleAt i c M)
    -- the second adjunction `F_i ⊣ E_i`, with unit and counit given by diagrams
    (Z : CentralSystem D)
    (η' : ∀ (i : I) (lam : Λ), WtFamily D lam .one (.comp (.E i) (.F i)))
    (ε' : ∀ (i : I) (lam : Λ), WtFamily D lam (.comp (.F i) (.E i)) .one)
    (hη' : ∀ i lam, Diag D pairing Z lam _ _ (η' i lam))
    (hε' : ∀ i lam, Diag D pairing Z lam _ _ (ε' i lam))
    (htri₁ : ∀ i lam M (h : D.wt lam M),
      (D.F i).map (η' i lam M h) ≫ ε' i (lam - α i) ((D.F i).obj M) (hF i lam M h) = 𝟙 _)
    (htri₂ : ∀ i lam M (h : D.wt lam M),
      η' i (lam + α i) ((D.E i).obj M) (hE i lam M h) ≫ (D.E i).map (ε' i lam M h) = 𝟙 _)
    -- central elements
    (hZnat : Z.IsNatural) (hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z)
    (hbase : ∀ lam, LinFamily (Set.range Φ.obj) lam .one .one ⊆ Z lam)
    -- the generator `R₀` of weight `mu0`
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g) :
    ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
      ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ := by
  intro W W' φ
  obtain ⟨a, ha, rfl⟩ := exists_linFamily_extension Φ mu0 R₀ hR₀ h_img h_fullR W W' φ
  exact ⟨a, local_fullness D Z α pairing hE hF horth ht hht Supp N hN hzero hZnat
    (Set.range Φ.obj) (fun G _ => hZ G) hbase hσ hρpos hρneg η' ε' hη' hε' htri₁ htri₂
    mu0 W W' ha, rfl⟩

/-- **Abstract Theorem 6.12**, in terms of the relations of a 2-representation: a monoidal
functor `Φ : ℬ ⥤ End_𝒜(𝒱)^rev` satisfying the hypotheses of the abstract Proposition 6.6
(generator `Rω` of weight `om`), of the abstract Theorem 6.9 (weights, finite support, inversion
relations (R4), second adjunction, with `𝒢 = Set.range Φ.obj`), and admitting a generator `R₀` of
weight `mu0` with `𝒱_{mu0} = {Φ_B(R₀)}` and `B ↦ Φ_B(R₀)` full, is an equivalence. -/
theorem isEquivalence_of_relations (Φ : ℬ ⥤ StrEquivEnd D) [Φ.Monoidal]
    -- full faithfulness (Prop. 6.6): the hypotheses of `fullyFaithful_of_generator`
    (om : Λ) (Rω : V)
    (h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
      (Φ.map f).nat.app Rω = (Φ.map g).nat.app Rω → f = g)
    (h_lift : ∀ {B B' : ℬ} (φ : (Φ.obj B).G.obj Rω ⟶ (Φ.obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, (Φ.obj B).G.map a ≫ φ = φ ≫ (Φ.obj B').G.map a) →
        ∃ g : B ⟶ B', (Φ.map g).nat.app Rω = φ)
    (h_genω : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (Φ.obj B).G.obj M ⟶ X),
      (∀ h : Rω ⟶ M, (Φ.obj B).G.map h ≫ u = (Φ.obj B).G.map h ≫ v) → u = v)
    (h_reach : ∀ M : V, Reach D (D.wt om) M)
    -- weights and finite support (hypotheses of `local_fullness`)
    (α : I → Λ) (pairing : Λ → I → ℤ)
    (hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
    (hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))
    (horth : ∀ (lam mu : Λ) (M M' : V), lam ≠ mu → D.wt lam M → D.wt mu M' →
      ∀ f : M ⟶ M', f = 0)
    (ht : Λ →+ ℤ) (hht : ∀ i, ht (α i) = 1) (Supp : Set Λ) (N : ℤ)
    (hN : ∀ lam ∈ Supp, ht lam ≤ N)
    (hzero : ∀ lam, lam ∉ Supp → ∀ M, D.wt lam M → Limits.IsZero M)
    -- inversion relations (R4)
    (hσ : ∀ i j, i ≠ j → IsIso (D.σ i j))
    (hρpos : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = c → ∀ M, D.wt lam M →
      D.RhoPosInvertibleAt i c M)
    (hρneg : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, D.wt lam M →
      D.RhoNegInvertibleAt i c M)
    -- the second adjunction `F_i ⊣ E_i`, with unit and counit given by diagrams
    (Z : CentralSystem D)
    (η' : ∀ (i : I) (lam : Λ), WtFamily D lam .one (.comp (.E i) (.F i)))
    (ε' : ∀ (i : I) (lam : Λ), WtFamily D lam (.comp (.F i) (.E i)) .one)
    (hη' : ∀ i lam, Diag D pairing Z lam _ _ (η' i lam))
    (hε' : ∀ i lam, Diag D pairing Z lam _ _ (ε' i lam))
    (htri₁ : ∀ i lam M (h : D.wt lam M),
      (D.F i).map (η' i lam M h) ≫ ε' i (lam - α i) ((D.F i).obj M) (hF i lam M h) = 𝟙 _)
    (htri₂ : ∀ i lam M (h : D.wt lam M),
      η' i (lam + α i) ((D.E i).obj M) (hE i lam M h) ≫ (D.E i).map (ε' i lam M h) = 𝟙 _)
    -- central elements
    (hZnat : Z.IsNatural) (hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z)
    (hbase : ∀ lam, LinFamily (Set.range Φ.obj) lam .one .one ⊆ Z lam)
    -- the generator `R₀` of weight `mu0`
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_gen₀ : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g) :
    Φ.IsEquivalence :=
  isEquivalence_of_generators Φ om Rω h_inj h_lift h_genω h_reach Z hZnat hZ mu0 R₀ hR₀ h_img
    h_gen₀ (h_full_of_relations Φ α pairing hE hF horth ht hht Supp N hN hzero hσ hρpos hρneg
      Z η' ε' hη' hε' htri₁ htri₂ hZnat hZ hbase mu0 R₀ hR₀ h_img h_fullR)

/-- The hypotheses of `isEquivalence_of_relations` other than those of Proposition 6.6, bundled:
the hypotheses of `local_fullness` (with `𝒢 = Set.range Φ.obj`), the central system, and the
generator `R₀` of weight `mu0`.  (A structure with data, since `ht`, `Supp`, `N`, `η'`, `ε'` are
data.) -/
structure RelHyp (Φ : ℬ ⥤ StrEquivEnd D) (Z : CentralSystem D) (mu0 : Λ) (R₀ : V)
    (α : I → Λ) (pairing : Λ → I → ℤ) where
  hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M)
  hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M)
  horth : ∀ (lam mu : Λ) (M M' : V), lam ≠ mu → D.wt lam M → D.wt mu M' →
    ∀ f : M ⟶ M', f = 0
  /-- a height function -/
  ht : Λ →+ ℤ
  hht : ∀ i, ht (α i) = 1
  /-- the support -/
  Supp : Set Λ
  /-- a bound for the height on the support -/
  N : ℤ
  hN : ∀ lam ∈ Supp, ht lam ≤ N
  hzero : ∀ lam, lam ∉ Supp → ∀ M, D.wt lam M → Limits.IsZero M
  hσ : ∀ i j, i ≠ j → IsIso (D.σ i j)
  hρpos : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = c → ∀ M, D.wt lam M →
    D.RhoPosInvertibleAt i c M
  hρneg : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, D.wt lam M →
    D.RhoNegInvertibleAt i c M
  /-- the unit `1 ⇒ E_i F_i` of the second adjunction -/
  η' : ∀ (i : I) (lam : Λ), WtFamily D lam .one (.comp (.E i) (.F i))
  /-- the counit `F_i E_i ⇒ 1` of the second adjunction -/
  ε' : ∀ (i : I) (lam : Λ), WtFamily D lam (.comp (.F i) (.E i)) .one
  hη' : ∀ i lam, Diag D pairing Z lam _ _ (η' i lam)
  hε' : ∀ i lam, Diag D pairing Z lam _ _ (ε' i lam)
  htri₁ : ∀ i lam M (h : D.wt lam M),
    (D.F i).map (η' i lam M h) ≫ ε' i (lam - α i) ((D.F i).obj M) (hF i lam M h) = 𝟙 _
  htri₂ : ∀ i lam M (h : D.wt lam M),
    η' i (lam + α i) ((D.E i).obj M) (hE i lam M h) ≫ (D.E i).map (ε' i lam M h) = 𝟙 _
  hZnat : Z.IsNatural
  hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z
  hbase : ∀ lam, LinFamily (Set.range Φ.obj) lam .one .one ⊆ Z lam
  hR₀ : D.wt mu0 R₀
  h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M)
  h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
    (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
    ∑ j, inc j ≫ pr j = 𝟙 M
  h_fullR : ∀ (B B' : ℬ) (g : (Φ.obj B).G.obj R₀ ⟶ (Φ.obj B').G.obj R₀),
    ∃ f : B ⟶ B', (Φ.map f).nat.app R₀ = g

variable {Φ : ℬ ⥤ StrEquivEnd D} [Φ.Monoidal] {Z : CentralSystem D} {mu0 : Λ} {R₀ : V}
  {α : I → Λ} {pairing : Λ → I → ℤ}

/-- The relations imply the hypotheses of the abstract Proposition 6.11. -/
theorem RelHyp.toESHyp (H : RelHyp Φ Z mu0 R₀ α pairing) : ESHyp Φ pairing Z mu0 R₀ where
  hZnat := H.hZnat
  hZ := H.hZ
  hR₀ := H.hR₀
  h_img := H.h_img
  h_gen := H.h_gen
  h_full := h_full_of_relations Φ α pairing H.hE H.hF H.horth H.ht H.hht H.Supp H.N H.hN H.hzero
    H.hσ H.hρpos H.hρneg Z H.η' H.ε' H.hη' H.hε' H.htri₁ H.htri₂ H.hZnat H.hZ H.hbase mu0 R₀
    H.hR₀ H.h_img H.h_fullR

/-- **Abstract Theorem 6.12** (relations form, bundled hypotheses). -/
theorem isEquivalence_of_relHyp {om : Λ} {Rω : V} (hff : FFHyp Φ om Rω)
    (H : RelHyp Φ Z mu0 R₀ α pairing) : Φ.IsEquivalence :=
  isEquivalence_of_hyp hff H.toESHyp

end relations

/-! ## The functor attached to a commuting action -/

namespace CommutingAction

open MonoidalRightAction

variable [AddCommGroup Λ] {ℬ : Type u₁} [Category.{v₁} ℬ] [MonoidalCategory ℬ]
  [MonoidalRightAction ℬ V] [∀ i, (D.E i).RightLinear ℬ] [∀ i, (D.F i).RightLinear ℬ]
  (h : CommutingAction D ℬ)

/-- **Abstract Theorem 6.12** (the main theorem of the paper, `\label{mainThm}`), in terms of the
relations of the 2-representation: `isEquivalence_of_relations` for `Φ := h.functor`
(`B ↦ (- ⊙ᵣ B, ζ^B)`, monoidal by Proposition 6.4). -/
theorem isEquivalence_of_relations
    -- full faithfulness (Prop. 6.6)
    (om : Λ) (Rω : V)
    (h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
      (h.functor.map f).nat.app Rω = (h.functor.map g).nat.app Rω → f = g)
    (h_lift : ∀ {B B' : ℬ} (φ : (h.functor.obj B).G.obj Rω ⟶ (h.functor.obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, (h.functor.obj B).G.map a ≫ φ = φ ≫ (h.functor.obj B').G.map a) →
        ∃ g : B ⟶ B', (h.functor.map g).nat.app Rω = φ)
    (h_genω : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (h.functor.obj B).G.obj M ⟶ X),
      (∀ f : Rω ⟶ M, (h.functor.obj B).G.map f ≫ u = (h.functor.obj B).G.map f ≫ v) → u = v)
    (h_reach : ∀ M : V, Reach D (D.wt om) M)
    -- weights and finite support (hypotheses of `local_fullness`)
    (α : I → Λ) (pairing : Λ → I → ℤ)
    (hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
    (hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))
    (horth : ∀ (lam mu : Λ) (M M' : V), lam ≠ mu → D.wt lam M → D.wt mu M' →
      ∀ f : M ⟶ M', f = 0)
    (ht : Λ →+ ℤ) (hht : ∀ i, ht (α i) = 1) (Supp : Set Λ) (N : ℤ)
    (hN : ∀ lam ∈ Supp, ht lam ≤ N)
    (hzero : ∀ lam, lam ∉ Supp → ∀ M, D.wt lam M → Limits.IsZero M)
    -- inversion relations (R4)
    (hσ : ∀ i j, i ≠ j → IsIso (D.σ i j))
    (hρpos : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = c → ∀ M, D.wt lam M →
      D.RhoPosInvertibleAt i c M)
    (hρneg : ∀ (i : I) (lam : Λ) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, D.wt lam M →
      D.RhoNegInvertibleAt i c M)
    -- the second adjunction `F_i ⊣ E_i`, with unit and counit given by diagrams
    (Z : CentralSystem D)
    (η' : ∀ (i : I) (lam : Λ), WtFamily D lam .one (.comp (.E i) (.F i)))
    (ε' : ∀ (i : I) (lam : Λ), WtFamily D lam (.comp (.F i) (.E i)) .one)
    (hη' : ∀ i lam, Diag D pairing Z lam _ _ (η' i lam))
    (hε' : ∀ i lam, Diag D pairing Z lam _ _ (ε' i lam))
    (htri₁ : ∀ i lam M (hM : D.wt lam M),
      (D.F i).map (η' i lam M hM) ≫ ε' i (lam - α i) ((D.F i).obj M) (hF i lam M hM) = 𝟙 _)
    (htri₂ : ∀ i lam M (hM : D.wt lam M),
      η' i (lam + α i) ((D.E i).obj M) (hE i lam M hM) ≫ (D.E i).map (ε' i lam M hM) = 𝟙 _)
    -- central elements
    (hZnat : Z.IsNatural) (hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z)
    (hbase : ∀ lam, LinFamily (Set.range h.functor.obj) lam .one .one ⊆ Z lam)
    -- the generator `R₀` of weight `mu0`
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((h.functor.obj B).G.obj R₀ ≅ M))
    (h_gen₀ : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_fullR : ∀ (B B' : ℬ) (g : (h.functor.obj B).G.obj R₀ ⟶ (h.functor.obj B').G.obj R₀),
      ∃ f : B ⟶ B', (h.functor.map f).nat.app R₀ = g) :
    h.functor.IsEquivalence :=
  CatSW.isEquivalence_of_relations h.functor om Rω h_inj h_lift h_genω h_reach α pairing hE hF
    horth ht hht Supp N hN hzero hσ hρpos hρneg Z η' ε' hη' hε' htri₁ htri₂ hZnat hZ hbase mu0
    R₀ hR₀ h_img h_gen₀ h_fullR

variable {om : Λ} {Rω : V} {Z : CentralSystem D} {mu0 : Λ} {R₀ : V} {α : I → Λ}
  {pairing : Λ → I → ℤ}

/-- **Abstract Theorem 6.12** (relations form): the equivalence of categories
`ℬ ≌ End_𝒜(𝒱)^rev` with functor `h.functor`. -/
noncomputable def equivalenceOfRelations (hff : FFHyp h.functor om Rω)
    (H : RelHyp h.functor Z mu0 R₀ α pairing) : ℬ ≌ StrEquivEnd D :=
  h.equivalence hff H.toESHyp

@[simp] lemma equivalenceOfRelations_functor (hff : FFHyp h.functor om Rω)
    (H : RelHyp h.functor Z mu0 R₀ α pairing) :
    (h.equivalenceOfRelations hff H).functor = h.functor := rfl

/-- The functor of `h.equivalenceOfRelations` is monoidal (Proposition 6.4). -/
instance equivalenceOfRelationsFunctorMonoidal (hff : FFHyp h.functor om Rω)
    (H : RelHyp h.functor Z mu0 R₀ α pairing) :
    (h.equivalenceOfRelations hff H).functor.Monoidal :=
  h.functorMonoidal

/-- The inverse of `h.equivalenceOfRelations` is monoidal. -/
noncomputable instance equivalenceOfRelationsInverseMonoidal (hff : FFHyp h.functor om Rω)
    (H : RelHyp h.functor Z mu0 R₀ α pairing) :
    (h.equivalenceOfRelations hff H).inverse.Monoidal :=
  (h.equivalenceOfRelations hff H).inverseMonoidal

/-- **Abstract Theorem 6.12, monoidal form** (relations version): `h.equivalenceOfRelations` is an
equivalence of monoidal categories `ℬ ≃ End_𝒜(𝒱)^rev` (Mathlib's `Equivalence.IsMonoidal`). -/
theorem equivalenceOfRelations_isMonoidal (hff : FFHyp h.functor om Rω)
    (H : RelHyp h.functor Z mu0 R₀ α pairing) :
    (h.equivalenceOfRelations hff H).IsMonoidal :=
  inferInstance

end CommutingAction

end CatSW
