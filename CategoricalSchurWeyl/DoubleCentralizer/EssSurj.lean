/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Diagrams
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Abstract form of Proposition 6.11: essential surjectivity

Let `D` be a 2-representation datum on `𝒱` and `Φ : ℬ ⥤ End_𝒜(𝒱)` a functor
(in the paper `Φ(B) = (- ⊗_R B, ζ^B)`).  Let `Z` be a system of central elements
(in the paper: left multiplication by polynomials in `R^{L(lam)}`) which is respected by every
strongly equivariant endofunctor (Lemma 6.10).  We prove that `Φ` is essentially surjective as
soon as there are a weight `μ₀` and an object `R₀ ∈ 𝒱_{μ₀}` such that

* `h_img`  : every object of `𝒱_{μ₀}` is isomorphic to `Φ_B(R₀)` for some `B`
  (paper: `𝒱_{μ₀} = 𝓑` and `R_{μ₀} ⊗_R B ≅ B`);
* `h_gen`  : every object `M` of `𝒱` is a retract of a finite direct sum of objects
  `W(R₀)`, `W` a word in the `E_i`, `F_i` (Lemma 6.8); this is expressed without biproducts
  by maps `inc j : M ⟶ W_j(R₀)`, `pr j : W_j(R₀) ⟶ M` with `∑_j inc j ≫ pr j = 𝟙 M`;
* `h_full` : every morphism `W(R₀) ⟶ W'(R₀)` is the value at `R₀` of a diagram with central
  elements from `Z` in its regions (Theorem 6.9, Webster's local fullness).

The proof follows the paper: for a strongly equivariant `G` choose `B` with
`β : Φ_B(R₀) ≅ G(R₀)`, define `η_W : Φ_B(W R₀) ≅ W(Φ_B R₀) ≅ W(G R₀) ≅ G(W R₀)`, prove its
naturality with respect to all morphisms using `StrEquivEnd.diag_compat` for both `Φ_B` and
`G`, and extend to retracts of finite sums.
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
variable {D : KMData k I Λ V} {pairing : Λ → I → ℤ} {ℬ : Type*} [Category ℬ]

/-! ## Decompositions of objects as retracts of finite sums of `W(R₀)` -/

section Decomp

variable (D) (R₀ : V)

/-- A *decomposition* of `M` relative to `R₀`: `M` is a retract of a finite direct sum of
objects `W_j(R₀)`, expressed without biproducts by maps `inc j : M ⟶ W_j(R₀)`,
`pr j : W_j(R₀) ⟶ M` with `∑_j inc j ≫ pr j = 𝟙 M` (paper, Lemma 6.8). -/
structure Decomp (M : V) where
  /-- the (finite) index type -/
  ι : Type
  [fin : Fintype ι]
  /-- the words -/
  W : ι → Word I
  /-- the inclusions (or rather, the components of the split mono) -/
  inc : ∀ j, M ⟶ ((W j).functor D).obj R₀
  /-- the projections -/
  pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M
  sum_eq : ∑ j, inc j ≫ pr j = 𝟙 M

attribute [instance] Decomp.fin

variable {D R₀}

/-- The trivial decomposition of `W(R₀)`. -/
@[simps]
def Decomp.trivial (W : Word I) : Decomp D R₀ ((W.functor D).obj R₀) where
  ι := Unit
  W _ := W
  inc _ := 𝟙 _
  pr _ := 𝟙 _
  sum_eq := by simp

/-- The hypothesis `h_gen` of the main theorems provides a decomposition of every object. -/
lemma Decomp.nonempty_of
    (h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M) (M : V) : Nonempty (Decomp D R₀ M) := by
  obtain ⟨ι, _, W, inc, pr, h⟩ := h_gen M
  exact ⟨{ ι := ι, W := W, inc := inc, pr := pr, sum_eq := h }⟩

end Decomp

/-! ## Extending a family defined on the objects `W(R₀)` to all objects -/

section Extension

variable {R₀ : V} {F₁ F₂ : V ⥤ V} [F₁.Additive] [F₂.Additive]

/-- A family `θ_W : F₁(W R₀) ⟶ F₂(W R₀)` is *natural on words* if it commutes with all
morphisms `W(R₀) ⟶ W'(R₀)`. -/
def IsNaturalOnWords (D : KMData k I Λ V) (R₀ : V)
    (θ : ∀ W : Word I, F₁.obj ((W.functor D).obj R₀) ⟶ F₂.obj ((W.functor D).obj R₀)) : Prop :=
  ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
    F₁.map φ ≫ θ W' = θ W ≫ F₂.map φ

variable (θ : ∀ W : Word I, F₁.obj ((W.functor D).obj R₀) ⟶ F₂.obj ((W.functor D).obj R₀))

/-- The extension of `θ` to an object `M` with a decomposition `d`:
`∑_j F₂(pr_j) ∘ θ_{W_j} ∘ F₁(inc_j)`. -/
def Decomp.extend {M : V} (d : Decomp D R₀ M) : F₁.obj M ⟶ F₂.obj M :=
  ∑ j, F₁.map (d.inc j) ≫ θ (d.W j) ≫ F₂.map (d.pr j)

variable {θ}

/-- Inserting a decomposition of the identity in front of a morphism `F.map f`. -/
lemma Decomp.map_eq_sum {F : V ⥤ V} [F.Additive] {M M' : V} (d : Decomp D R₀ M) (f : M ⟶ M') :
    F.map f = ∑ j, F.map (d.inc j) ≫ F.map (d.pr j) ≫ F.map f := by
  conv_lhs => rw [← Category.id_comp f, ← d.sum_eq]
  simp [Preadditive.sum_comp, Functor.map_sum]

/-- Inserting a decomposition of the identity after a morphism `F.map f`. -/
lemma Decomp.map_eq_sum' {F : V ⥤ V} [F.Additive] {M M' : V} (d : Decomp D R₀ M') (f : M ⟶ M') :
    F.map f = ∑ j, F.map f ≫ F.map (d.inc j) ≫ F.map (d.pr j) := by
  conv_lhs => rw [← Category.comp_id f, ← d.sum_eq]
  simp [Preadditive.comp_sum, Functor.map_sum]

/-- **Generalized naturality** of the extension: for any `f : M ⟶ M'` and decompositions
`d` of `M`, `d'` of `M'`, `F₁(f) ≫ θ_{d'} = θ_d ≫ F₂(f)`. -/
lemma Decomp.extend_naturality (hθ : IsNaturalOnWords D R₀ θ) {M M' : V}
    (d : Decomp D R₀ M) (d' : Decomp D R₀ M') (f : M ⟶ M') :
    F₁.map f ≫ d'.extend θ = d.extend θ ≫ F₂.map f := by
  calc F₁.map f ≫ d'.extend θ
      = ∑ j, ∑ l, F₁.map (d.inc j) ≫ F₁.map (d.pr j) ≫ F₁.map f ≫ F₁.map (d'.inc l) ≫
          θ (d'.W l) ≫ F₂.map (d'.pr l) := by
        conv_lhs => rw [d.map_eq_sum f]
        simp only [Decomp.extend, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        exact Finset.sum_comm
    _ = ∑ j, ∑ l, F₁.map (d.inc j) ≫ θ (d.W j) ≫ F₂.map (d.pr j) ≫ F₂.map f ≫
          F₂.map (d'.inc l) ≫ F₂.map (d'.pr l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        have h := hθ _ _ (d.pr j ≫ f ≫ d'.inc l)
        simp only [Functor.map_comp, Category.assoc] at h
        rw [reassoc_of% h]
    _ = d.extend θ ≫ F₂.map f := by
        conv_rhs => rw [d'.map_eq_sum' f]
        simp only [Decomp.extend, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        exact Finset.sum_comm

omit [F₁.Additive] [F₂.Additive] in
/-- On the trivial decomposition of `W(R₀)` the extension is `θ_W`. -/
@[simp]
lemma Decomp.extend_trivial (W : Word I) : (Decomp.trivial (D := D) (R₀ := R₀) W).extend θ = θ W := by
  show ∑ _j : Unit, F₁.map (𝟙 _) ≫ θ W ≫ F₂.map (𝟙 _) = θ W
  simp

/-- The extension does not depend on the decomposition. -/
lemma Decomp.extend_eq (hθ : IsNaturalOnWords D R₀ θ) {M : V} (d d' : Decomp D R₀ M) :
    d.extend θ = d'.extend θ := by
  simpa using d'.extend_naturality hθ d (𝟙 M)

/-- On `W(R₀)` the extension (for any decomposition) is `θ_W`. -/
lemma Decomp.extend_eq_word (hθ : IsNaturalOnWords D R₀ θ) {W : Word I}
    (d : Decomp D R₀ ((W.functor D).obj R₀)) : d.extend θ = θ W := by
  rw [d.extend_eq hθ (Decomp.trivial W), Decomp.extend_trivial]

/-- If `θ'` is natural on words and inverse to `θ`, then the extensions are inverse. -/
lemma Decomp.extend_comp_extend (θ' : ∀ W : Word I,
      F₂.obj ((W.functor D).obj R₀) ⟶ F₁.obj ((W.functor D).obj R₀))
    (hθ' : IsNaturalOnWords D R₀ θ') (hinv : ∀ W, θ W ≫ θ' W = 𝟙 _)
    {M : V} (d : Decomp D R₀ M) : d.extend θ ≫ d.extend θ' = 𝟙 _ := by
  have h : ∀ j, F₂.map (d.pr j) ≫ d.extend θ' = θ' (d.W j) ≫ F₁.map (d.pr j) := fun j => by
    rw [(Decomp.trivial (d.W j)).extend_naturality hθ' d (d.pr j), Decomp.extend_trivial]
  rw [Decomp.extend, Preadditive.sum_comp]
  simp only [Category.assoc, h, reassoc_of% hinv]
  simp only [← Functor.map_comp, ← Functor.map_sum, d.sum_eq]
  exact F₁.map_id M

omit [F₁.Additive] [F₂.Additive] in
/-- The inverse of a family which is natural on words is natural on words. -/
lemma IsNaturalOnWords.inv (θ' : ∀ W : Word I,
      F₂.obj ((W.functor D).obj R₀) ⟶ F₁.obj ((W.functor D).obj R₀))
    (hθ : IsNaturalOnWords D R₀ θ) (hinv : ∀ W, θ W ≫ θ' W = 𝟙 _)
    (hinv' : ∀ W, θ' W ≫ θ W = 𝟙 _) : IsNaturalOnWords D R₀ θ' := by
  intro W W' φ
  calc F₂.map φ ≫ θ' W' = θ' W ≫ (θ W ≫ F₂.map φ) ≫ θ' W' := by
        simp [reassoc_of% hinv']
    _ = θ' W ≫ F₁.map φ := by
        rw [← hθ]; simp [hinv]

/-- The natural isomorphism `F₁ ≅ F₂` obtained by extending a family of isomorphisms which is
natural on words, given a decomposition of every object. -/
noncomputable def natIsoOfWords (θ' : ∀ W : Word I,
      F₂.obj ((W.functor D).obj R₀) ⟶ F₁.obj ((W.functor D).obj R₀))
    (hθ : IsNaturalOnWords D R₀ θ) (hinv : ∀ W, θ W ≫ θ' W = 𝟙 _)
    (hinv' : ∀ W, θ' W ≫ θ W = 𝟙 _) (dec : ∀ M : V, Decomp D R₀ M) : F₁ ≅ F₂ :=
  NatIso.ofComponents
    (fun M =>
      { hom := (dec M).extend θ
        inv := (dec M).extend θ'
        hom_inv_id := (dec M).extend_comp_extend θ' (hθ.inv θ' hinv hinv') hinv
        inv_hom_id := (dec M).extend_comp_extend θ hθ hinv' })
    (fun f => (dec _).extend_naturality hθ (dec _) f)

lemma natIsoOfWords_hom_app_word (θ' : ∀ W : Word I,
      F₂.obj ((W.functor D).obj R₀) ⟶ F₁.obj ((W.functor D).obj R₀))
    (hθ : IsNaturalOnWords D R₀ θ) (hinv : ∀ W, θ W ≫ θ' W = 𝟙 _)
    (hinv' : ∀ W, θ' W ≫ θ W = 𝟙 _) (dec : ∀ M : V, Decomp D R₀ M) (W : Word I) :
    (natIsoOfWords θ' hθ hinv hinv' dec).hom.app ((W.functor D).obj R₀) = θ W :=
  (dec _).extend_eq_word hθ

omit [F₂.Additive] in
/-- Two natural transformations between additive functors which agree on all objects `W(R₀)`
agree on every object admitting a decomposition. -/
lemma natTrans_app_eq_of_decomp (X Y : F₁ ⟶ F₂)
    (h : ∀ W : Word I, X.app ((W.functor D).obj R₀) = Y.app ((W.functor D).obj R₀))
    {M : V} (d : Decomp D R₀ M) : X.app M = Y.app M := by
  have key : ∀ T : F₁ ⟶ F₂, T.app M =
      ∑ j, F₁.map (d.inc j) ≫ T.app ((d.W j).functor D |>.obj R₀) ≫ F₂.map (d.pr j) := by
    intro T
    conv_lhs => rw [← Category.id_comp (T.app M), ← F₁.map_id, ← d.sum_eq]
    simp [Functor.map_sum, Preadditive.sum_comp]
  rw [key X, key Y]
  simp only [h]

end Extension

/-! ## Isomorphisms in `End_𝒜(𝒱)` -/

/-- An isomorphism of underlying functors whose `hom` is strongly equivariant is an isomorphism
in `End_𝒜(𝒱)`. -/
@[simps]
def StrEquivEnd.isoMk' {G₁ G₂ : StrEquivEnd D} (e : G₁.G ≅ G₂.G)
    (comm : ∀ (i : I) (M : V), (G₁.ζ i).hom.app M ≫ e.hom.app ((D.E i).obj M) =
      (D.E i).map (e.hom.app M) ≫ (G₂.ζ i).hom.app M) : G₁ ≅ G₂ where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, fun i M => by
    rw [← cancel_epi ((D.E i).map (e.hom.app M)), ← reassoc_of% (comm i M)]
    simp [← Functor.map_comp_assoc]⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-! ## The main theorems -/

/-- **Abstract Proposition 6.11.**  More precisely: any strongly equivariant `G` such that
`G(R₀) ≅ Φ_B(R₀)` is isomorphic to `Φ(B)` in `End_𝒜(𝒱)`. -/
theorem nonempty_iso_of_generator (Φ : ℬ ⥤ StrEquivEnd D)
    (Z : CentralSystem D) (hZnat : Z.IsNatural)
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_full : ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
      ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ)
    (G : StrEquivEnd D) (hG : G.RespectsCentral Z)
    (B : ℬ) (hB : (Φ.obj B).RespectsCentral Z) (β : (Φ.obj B).G.obj R₀ ≅ G.G.obj R₀) :
    Nonempty (Φ.obj B ≅ G) := by
  set P := Φ.obj B with hP
  -- Step 1: `η_W : P(W R₀) ≅ W(P R₀) ≅ W(G R₀) ≅ G(W R₀)`.
  let θ : ∀ W : Word I, P.G.obj ((W.functor D).obj R₀) ⟶ G.G.obj ((W.functor D).obj R₀) :=
    fun W => (P.ζW W).inv.app R₀ ≫ (W.functor D).map β.hom ≫ (G.ζW W).hom.app R₀
  let θ' : ∀ W : Word I, G.G.obj ((W.functor D).obj R₀) ⟶ P.G.obj ((W.functor D).obj R₀) :=
    fun W => (G.ζW W).inv.app R₀ ≫ (W.functor D).map β.inv ≫ (P.ζW W).hom.app R₀
  have hinv : ∀ W, θ W ≫ θ' W = 𝟙 _ := fun W => by
    simp [θ, θ', ← Functor.map_comp_assoc]
  have hinv' : ∀ W, θ' W ≫ θ W = 𝟙 _ := fun W => by
    simp [θ, θ', ← Functor.map_comp_assoc]
  -- Step 2: naturality on words, via local fullness and `diag_compat` for `P` and `G`.
  have hθ : IsNaturalOnWords D R₀ θ := by
    intro W W' φ
    obtain ⟨a, ha, rfl⟩ := h_full W W' φ
    have h1 := P.diag_compat hB hZnat ha R₀ hR₀
    have h2 := Diag.naturality hZnat ha _ _ (P.map_wt mu0 R₀ hR₀) (G.map_wt mu0 R₀ hR₀) β.hom
    have h3 := G.diag_compat hG hZnat ha R₀ hR₀
    have h1' : P.G.map (a R₀ hR₀) =
        (P.ζW W).inv.app R₀ ≫ a _ (P.map_wt mu0 R₀ hR₀) ≫ (P.ζW W').hom.app R₀ := by
      rw [← h1]; simp
    simp only [θ, h1', Category.assoc, Iso.hom_inv_id_app_assoc, h3]
    rw [reassoc_of% h2]
  -- Step 3: extension to all objects.
  have dec : ∀ M : V, Decomp D R₀ M := fun M => (Decomp.nonempty_of h_gen M).some
  let e : P.G ≅ G.G := natIsoOfWords θ' hθ hinv hinv' dec
  have he : ∀ W : Word I, e.hom.app ((W.functor D).obj R₀) = θ W :=
    natIsoOfWords_hom_app_word θ' hθ hinv hinv' dec
  -- Step 4: strong equivariance.
  refine ⟨StrEquivEnd.isoMk' e fun i M => ?_⟩
  let X : P.G ⋙ D.E i ⟶ D.E i ⋙ G.G := (P.ζ i).hom ≫ Functor.whiskerLeft (D.E i) e.hom
  let Y : P.G ⋙ D.E i ⟶ D.E i ⋙ G.G := Functor.whiskerRight e.hom (D.E i) ≫ (G.ζ i).hom
  refine natTrans_app_eq_of_decomp X Y (fun W => ?_) (dec M)
  have hE : e.hom.app ((D.E i).obj ((W.functor D).obj R₀)) = θ (.comp (.E i) W) :=
    he (.comp (.E i) W)
  simp only [X, Y, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, hE, he,
    θ, StrEquivEnd.ζW_comp_hom_app, StrEquivEnd.ζW_comp_inv_app, StrEquivEnd.ζW_E,
    Word.functor_comp, Word.functor_E, Functor.comp_map, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc]

/-- **Abstract Proposition 6.11.** -/
theorem essSurj_of_generator (Φ : ℬ ⥤ StrEquivEnd D)
    (Z : CentralSystem D) (hZnat : Z.IsNatural)
    (hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z)
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_full : ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
      ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ) :
    Φ.EssSurj := by
  refine ⟨fun G => ?_⟩
  obtain ⟨B, ⟨β⟩⟩ := h_img (G.G.obj R₀) (G.map_wt mu0 R₀ hR₀)
  exact ⟨B, nonempty_iso_of_generator Φ Z hZnat mu0 R₀ hR₀ h_gen h_full G (hZ G) B (hZ _) β⟩

end CatSW
