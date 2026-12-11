/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Generation
public import CategoricalSchurWeyl.Soergel.VmnFunctor
public import CategoricalSchurWeyl.Soergel.CentralLocal

/-!
# Theorem A, essential surjectivity (1): the generator `R_{μ₀}` and Lemma 6.8

Let `m ≤ n + 1`, `μ₀ = (1, …, 1, 0, …, 0)` (`mu0`), so that `L(μ₀) = ∅` (`L_mu0`).  In the
2-representation `𝒱_{m,n}` (`Vcat`, `D τ`, for an arbitrary family of crossings `τ`) we consider

* `R₀ k hm : Vcat k n m`, the object `R_{μ₀}` (Notation 6.5 of the paper), of weight
  `wt₀ hm = ofComp μ₀` (`wt_R₀`);
* the comparison between the words of `TwoRep/Words.lean` (`Word (Fin n)`, acting through
  `Word.functor (D τ)`) and the lists of letters of `Soergel/MergeSplit.lean`
  (`wordObj k m W M = wordBimod k m W ≫ M`): `ofList`, `flatten`, `ofListObjIso`,
  `flattenObjIso`;
* `h_gen` (**Lemma 6.8**, `gen_lem`, in the form of its corollary `PV_sum_retract_word`): every
  object of `𝒱_{m,n}` is a finite sum of retracts of objects `W(R_{μ₀})`;
* `h_img`, `h_fullR` ("Since `L(μ₀) = ∅`, we have `𝒱_{μ₀} = 𝓑`, and `R_{μ₀}` is the monoidal
  unit", Section 6 of the paper): every object of weight `μ₀` is isomorphic to `R_{μ₀} ⊗_R B`
  for a Soergel bimodule `B`, and `B ↦ R_{μ₀} ⊗_R B` is full.

These are the hypotheses `hR₀`, `h_gen`, `h_img`, `h_fullR` of `RelHyp`
(DoubleCentralizer/MainRelations.lean) for `Φ τ`.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-! ### The generator `R₀ = R_{μ₀}` -/

variable (k) in
/-- The object `R_{μ₀}` of `𝒱_{m,n}` (`m ≤ n + 1`). -/
noncomputable def R₀ (hm : m ≤ n + 1) : Vcat k n m := ⟨R0 k hm, PV_Rmu _⟩

omit [IsDomain k] in
@[simp] lemma R₀_obj (hm : m ≤ n + 1) : (R₀ k hm).obj = Rmu k (mu0 hm) := rfl

/-- The weight `μ₀ = (1, …, 1, 0, …, 0)` as an element of `Wt n`. -/
def wt₀ (hm : m ≤ n + 1) : Wt n := ofComp (mu0 (n := n) (m := m) hm)

/-- `R_{μ₀}` has weight `μ₀`. -/
theorem wt_R₀ (hm : m ≤ n + 1) : (D τ).wt (wt₀ hm) (R₀ k hm) := wtZ_Rmu _

/-! ### Words -/

/-- The word with a single letter: `E_i` for `(true, i)`, `F_i` for `(false, i)`. -/
def letterWord : Bool × Fin n → Word (Fin n)
  | (true, i) => .E i
  | (false, i) => .F i

/-- The right-nested word `X₁ (X₂ (⋯ (X_r 1)))` attached to a list of letters. -/
def ofList : List (Bool × Fin n) → Word (Fin n)
  | [] => .one
  | x :: W => .comp (letterWord x) (ofList W)

/-- The list of letters of a (bracketed) word. -/
def flatten : Word (Fin n) → List (Bool × Fin n)
  | .one => []
  | .E i => [(true, i)]
  | .F i => [(false, i)]
  | .comp W W' => flatten W ++ flatten W'

/-- Every list of letters is the flattening of a word. -/
theorem flatten_ofList : ∀ W : List (Bool × Fin n), flatten (ofList W) = W
  | [] => rfl
  | (true, i) :: W => by simp [ofList, letterWord, flatten, flatten_ofList W]
  | (false, i) :: W => by simp [ofList, letterWord, flatten, flatten_ofList W]

/-- `(ofList W)(M) ≅ wordObj W M`, by unitors and associators. -/
noncomputable def ofListObjIso : ∀ (W : List (Bool × Fin n)) (M : Vcat k n m),
    (((ofList W).functor (D τ)).obj M).obj ≅ wordObj k m W M.obj
  | [], M => (λ_ M.obj).symm
  | (true, i) :: W, M =>
      whiskerLeftIso (Ebimod k m i) (ofListObjIso W M) ≪≫ (α_ _ _ _).symm
  | (false, i) :: W, M =>
      whiskerLeftIso (Fbimod k m i) (ofListObjIso W M) ≪≫ (α_ _ _ _).symm

/-- `W(M) ≅ wordObj (flatten W) M`, by unitors and associators. -/
noncomputable def flattenObjIso : ∀ (W : Word (Fin n)) (M : Vcat k n m),
    ((W.functor (D τ)).obj M).obj ≅ wordObj k m (flatten W) M.obj
  | .one, M => (λ_ M.obj).symm
  | .E i, M => whiskerRightIso (ρ_ (Ebimod k m i)).symm M.obj
  | .F i, M => whiskerRightIso (ρ_ (Fbimod k m i)).symm M.obj
  | .comp W W', M =>
      flattenObjIso W ((W'.functor (D τ)).obj M) ≪≫
        whiskerLeftIso (wordBimod k m (flatten W)) (flattenObjIso W' M) ≪≫
        (wordObjAppendIso (flatten W) (flatten W') M.obj).symm

/-! ### Lemma 6.8 (`h_gen`) -/

/-- **Lemma 6.8** (`gen_lem`, corollary form): every object `M` of `𝒱_{m,n}` is a finite sum of
retracts of objects `W_j(R_{μ₀})`, `W_j` words in the `E_i`, `F_i`. -/
theorem h_gen (hm : m ≤ n + 1) (M : Vcat k n m) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word (Fin n))
      (inc : ∀ j, M ⟶ ((W j).functor (D τ)).obj (R₀ k hm))
      (pr : ∀ j, ((W j).functor (D τ)).obj (R₀ k hm) ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M := by
  obtain ⟨ι, _, W, inc, pr, hs⟩ := PV_sum_retract_word (k := k) hm M.property
  refine ⟨ι, inferInstance, fun j => ofList (W j),
    fun j => ObjectProperty.homMk (inc j ≫ (ofListObjIso τ (W j) (R₀ k hm)).inv),
    fun j => ObjectProperty.homMk ((ofListObjIso τ (W j) (R₀ k hm)).hom ≫ pr j), ?_⟩
  apply ObjectProperty.hom_ext
  have := Functor.map_sum (PV k n m).ι (fun j =>
    ObjectProperty.homMk (inc j ≫ (ofListObjIso τ (W j) (R₀ k hm)).inv) ≫
      ObjectProperty.homMk ((ofListObjIso τ (W j) (R₀ k hm)).hom ≫ pr j)) Finset.univ
  refine this.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs)
  change (inc j ≫ (ofListObjIso τ (W j) (R₀ k hm)).inv) ≫
    ((ofListObjIso τ (W j) (R₀ k hm)).hom ≫ pr j) = _
  exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))

/-! ### `𝒱_{μ₀} = 𝓑` (`h_img`, `h_fullR`) -/

/-- In a bicategory, if `S ≅ 𝟙 a` then `S ◁ -` is full. -/
theorem _root_.CatSW.exists_whiskerLeft_eq_of_iso_id {B : Type*} [Bicategory B] {a c : B}
    {S : a ⟶ a} (e : S ≅ 𝟙 a) {X Y : a ⟶ c} (g : S ≫ X ⟶ S ≫ Y) : ∃ f : X ⟶ Y, S ◁ f = g := by
  let φ : ∀ Z : a ⟶ c, S ≫ Z ≅ Z := fun Z => whiskerRightIso e Z ≪≫ λ_ Z
  have nat : ∀ f : X ⟶ Y, S ◁ f ≫ (φ Y).hom = (φ X).hom ≫ f := fun f => by
    simp only [φ, Iso.trans_hom, whiskerRightIso_hom]
    rw [whisker_exchange_assoc, Bicategory.leftUnitor_naturality, Category.assoc]
  refine ⟨(φ X).inv ≫ g ≫ (φ Y).hom, ?_⟩
  rw [← cancel_mono (φ Y).hom, nat, Iso.hom_inv_id_assoc]

omit [IsDomain k] in
/-- If `J = ∅`, every morphism `R^∅ ⊗ X ⟶ R^∅ ⊗ Y` is `R^∅ ◁ f`. -/
theorem exists_stepBimod_whiskerLeft_eq {J : Set (Fin (m - 1))} (hJ : J = ∅) {C : GrAlg k}
    {X Y : RR k m ⟶ C} (g : stepBimod k m J ∅ ≫ X ⟶ stepBimod k m J ∅ ≫ Y) :
    ∃ f : X ⟶ Y, stepBimod k m J ∅ ◁ f = g := by
  subst hJ
  exact exists_whiskerLeft_eq_of_iso_id (stepBimodSelfIso ∅) g

omit [IsDomain k] in
/-- If `J = ∅`, `R ⊗ (R ⊗ P) ≅ P`. -/
theorem nonempty_stepBimod_comp_iso {J : Set (Fin (m - 1))} (hJ : J = ∅) {C : GrAlg k}
    (P : Rinv k m J ⟶ C) :
    Nonempty (stepBimod k m J ∅ ≫ (stepBimod k m ∅ J ≫ P) ≅ P) := by
  subst hJ
  exact ⟨whiskerLeftIso _ (whiskerRightIso (stepBimodSelfIso ∅) P ≪≫ λ_ P) ≪≫
    whiskerRightIso (stepBimodSelfIso ∅) P ≪≫ λ_ P⟩


/-- Every object of weight `μ₀` is isomorphic to `R_{μ₀} ⊗_R B` for some `B ∈ 𝓑`. -/
theorem h_img (hm : m ≤ n + 1) (M : Vcat k n m) (hM : (D τ).wt (wt₀ hm) M) :
    ∃ B : Bcat k m, Nonempty ((((Φ τ).obj B).G.obj (R₀ k hm)) ≅ M) := by
  let P := piece M.obj (mu0 hm)
  let B : Bcat k m := ⟨stepBimod k m ∅ (L (mu0 hm)) ≫ P, pB_stepBimod_comp (M.property _)⟩
  obtain ⟨e⟩ := nonempty_stepBimod_comp_iso (k := k) (L_mu0 hm) P
  refine ⟨B, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact (inflateMapIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := mu0 hm) e : _) ≪≫
    (wtZ.isoInflate (μ := mu0 hm) hM).symm


/-- `B ↦ R_{μ₀} ⊗_R B` is full. -/
theorem h_fullR (hm : m ≤ n + 1) (B B' : Bcat k m)
    (g : ((Φ τ).obj B).G.obj (R₀ k hm) ⟶ ((Φ τ).obj B').G.obj (R₀ k hm)) :
    ∃ f : B ⟶ B', ((Φ τ).map f).nat.app (R₀ k hm) = g := by
  let g' : stepBimod k m (L (mu0 hm)) ∅ ≫ B.obj ⟶ stepBimod k m (L (mu0 hm)) ∅ ≫ B'.obj :=
    inflateHomEquiv (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := mu0 hm) g.hom
  obtain ⟨f, hf⟩ := exists_stepBimod_whiskerLeft_eq (L_mu0 hm) g'
  refine ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ ?_⟩
  have h1 : ((Rmu k (mu0 hm)) ◁ f).toLin = (stepBimod k m (L (mu0 hm)) ∅ ◁ f).toLin := rfl
  have h2 : g'.toLin = g.hom.toLin := rfl
  exact GrBimod.hom_ext (h1.trans ((congrArg GrBimod.Hom.toLin hf).trans h2))

end Vmn

end CatSW
