/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.Action
public import CategoricalSchurWeyl.DoubleCentralizer.FullyFaithful
public import CategoricalSchurWeyl.DoubleCentralizer.EssSurj
public import CategoricalSchurWeyl.DoubleCentralizer.Central

/-!
# Abstract form of Theorem 6.12: `ℬ ≃ End_𝒜(𝒱)^rev` as monoidal categories

We combine

* the abstract Proposition 6.6 (`faithful_of_generator`, `full_of_generator`), which proves
  that a functor `Φ : ℬ ⥤ End_𝒜(𝒱)` is fully faithful given a "generator" `R_ω` of weight `ω`;
* the abstract Proposition 6.11 (`essSurj_of_generator`), which proves that `Φ` is essentially
  surjective given a "generator" `R₀` of weight `μ₀`;
* the monoidal functor `h.functor : ℬ ⥤ End_𝒜(𝒱)^rev` attached to a right action of `ℬ`
  commuting with the 2-representation (`CommutingAction`, Lemmas 6.2, 6.3, Proposition 6.4),

into the abstract form of the main theorem (Theorem 6.12 of the paper,
`\label{mainThm}`): under the hypotheses of Propositions 6.6 and 6.11,
`h.functor : ℬ ⥤ End_𝒜(𝒱)^rev` is an equivalence of monoidal categories.

## Main declarations

* `fullyFaithful_of_generator`, `isEquivalence_of_generators`: for an arbitrary functor
  `Φ : ℬ ⥤ StrEquivEnd D`, with the hypotheses of the abstract Propositions 6.6 and 6.11
  copied verbatim.
* `FFHyp Φ om Rω`, `ESHyp Φ pairing Z mu0 R₀`: the same hypotheses bundled as structures, and
  `FFHyp.fullyFaithful`, `isEquivalence_of_hyp`.
* `CommutingAction.isEquivalence`: **abstract Theorem 6.12**.
* `CommutingAction.equivalence`: the resulting equivalence `ℬ ≌ StrEquivEnd D`, whose functor is
  monoidal (`h.functorMonoidal`) and whose inverse is monoidal
  (`CommutingAction.equivalenceInverseMonoidal`, via Mathlib's `Equivalence.inverseMonoidal`),
  compatibly with the unit and counit (`CommutingAction.equivalence_isMonoidal`,
  Mathlib's `Equivalence.IsMonoidal`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory

universe w v u v₁ u₁

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
variable {D : KMData k I Λ V} {pairing : Λ → I → ℤ}

/-! ## Arbitrary functors `Φ : ℬ ⥤ End_𝒜(𝒱)` -/

section general

variable {ℬ : Type*} [Category ℬ]

/-- **Abstract Proposition 6.6** (both halves): under the hypotheses of
`faithful_of_generator` and `full_of_generator`, `Φ` is faithful and full. -/
theorem fullyFaithful_of_generator (Φ : ℬ ⥤ StrEquivEnd D) (om : Λ) (Rω : V)
    (h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
      (Φ.map f).nat.app Rω = (Φ.map g).nat.app Rω → f = g)
    (h_lift : ∀ {B B' : ℬ} (φ : (Φ.obj B).G.obj Rω ⟶ (Φ.obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, (Φ.obj B).G.map a ≫ φ = φ ≫ (Φ.obj B').G.map a) →
        ∃ g : B ⟶ B', (Φ.map g).nat.app Rω = φ)
    (h_gen : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (Φ.obj B).G.obj M ⟶ X),
      (∀ h : Rω ⟶ M, (Φ.obj B).G.map h ≫ u = (Φ.obj B).G.map h ≫ v) → u = v)
    (h_reach : ∀ M : V, Reach D (D.wt om) M) :
    Φ.Faithful ∧ Φ.Full :=
  ⟨faithful_of_generator Φ Rω h_inj, full_of_generator Φ om Rω h_lift h_gen h_reach⟩

/-- **Abstract Theorem 6.12** (for an arbitrary functor `Φ`): under the hypotheses of the
abstract Propositions 6.6 (generator `Rω` of weight `om`) and 6.11 (generator `R₀` of weight
`mu0`), `Φ` is an equivalence of categories. -/
theorem isEquivalence_of_generators (Φ : ℬ ⥤ StrEquivEnd D)
    -- hypotheses of the abstract Proposition 6.6 (`faithful_of_generator`, `full_of_generator`)
    (om : Λ) (Rω : V)
    (h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
      (Φ.map f).nat.app Rω = (Φ.map g).nat.app Rω → f = g)
    (h_lift : ∀ {B B' : ℬ} (φ : (Φ.obj B).G.obj Rω ⟶ (Φ.obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, (Φ.obj B).G.map a ≫ φ = φ ≫ (Φ.obj B').G.map a) →
        ∃ g : B ⟶ B', (Φ.map g).nat.app Rω = φ)
    (h_genω : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (Φ.obj B).G.obj M ⟶ X),
      (∀ h : Rω ⟶ M, (Φ.obj B).G.map h ≫ u = (Φ.obj B).G.map h ≫ v) → u = v)
    (h_reach : ∀ M : V, Reach D (D.wt om) M)
    -- hypotheses of the abstract Proposition 6.11 (`essSurj_of_generator`)
    (Z : CentralSystem D) (hZnat : Z.IsNatural)
    (hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z)
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M))
    (h_gen₀ : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_full : ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
      ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ) :
    Φ.IsEquivalence where
  faithful := faithful_of_generator Φ Rω h_inj
  full := full_of_generator Φ om Rω h_lift h_genω h_reach
  essSurj := essSurj_of_generator Φ Z hZnat hZ mu0 R₀ hR₀ h_img h_gen₀ h_full

/-! ### Bundled hypotheses -/

/-- The hypotheses of the abstract Proposition 6.6 (`faithful_of_generator`,
`full_of_generator`) for a functor `Φ`, a weight `om` and an object `Rω`, verbatim. -/
structure FFHyp (Φ : ℬ ⥤ StrEquivEnd D) (om : Λ) (Rω : V) : Prop where
  /-- a morphism `f` of `ℬ` is determined by `Φ(f)_{R_ω}` -/
  h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
    (Φ.map f).nat.app Rω = (Φ.map g).nat.app Rω → f = g
  /-- morphisms `Φ_B(R_ω) ⟶ Φ_{B'}(R_ω)` commuting with `End(R_ω)` come from `ℬ` -/
  h_lift : ∀ {B B' : ℬ} (φ : (Φ.obj B).G.obj Rω ⟶ (Φ.obj B').G.obj Rω),
    (∀ a : Rω ⟶ Rω, (Φ.obj B).G.map a ≫ φ = φ ≫ (Φ.obj B').G.map a) →
      ∃ g : B ⟶ B', (Φ.map g).nat.app Rω = φ
  /-- the `Φ_B(h)`, `h : R_ω ⟶ M`, are jointly epimorphic for `M ∈ 𝒱_ω` -/
  h_gen : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (Φ.obj B).G.obj M ⟶ X),
    (∀ h : Rω ⟶ M, (Φ.obj B).G.map h ≫ u = (Φ.obj B).G.map h ≫ v) → u = v
  /-- every object reaches `𝒱_ω` -/
  h_reach : ∀ M : V, Reach D (D.wt om) M

/-- The hypotheses of the abstract Proposition 6.11 (`essSurj_of_generator`) for a functor
`Φ`, a central system `Z`, a weight `mu0` and an object `R₀`, verbatim. -/
structure ESHyp (Φ : ℬ ⥤ StrEquivEnd D) (pairing : Λ → I → ℤ) (Z : CentralSystem D) (mu0 : Λ)
    (R₀ : V) : Prop where
  hZnat : Z.IsNatural
  hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z
  hR₀ : D.wt mu0 R₀
  /-- every object of `𝒱_{μ₀}` is some `Φ_B(R₀)` -/
  h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((Φ.obj B).G.obj R₀ ≅ M)
  /-- every object is a retract of a finite sum of objects `W(R₀)` -/
  h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
    (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
    ∑ j, inc j ≫ pr j = 𝟙 M
  /-- local fullness at `R₀` -/
  h_full : ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
    ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ

variable {Φ : ℬ ⥤ StrEquivEnd D}

theorem FFHyp.faithful {om : Λ} {Rω : V} (hff : FFHyp Φ om Rω) : Φ.Faithful :=
  faithful_of_generator Φ Rω hff.h_inj

theorem FFHyp.full {om : Λ} {Rω : V} (hff : FFHyp Φ om Rω) : Φ.Full :=
  full_of_generator Φ om Rω hff.h_lift hff.h_gen hff.h_reach

/-- **Abstract Proposition 6.6**, as the data of a fully faithful functor. -/
noncomputable def FFHyp.fullyFaithful {om : Λ} {Rω : V} (hff : FFHyp Φ om Rω) :
    Φ.FullyFaithful :=
  have := hff.faithful
  have := hff.full
  Functor.FullyFaithful.ofFullyFaithful Φ

theorem ESHyp.essSurj {Z : CentralSystem D} {mu0 : Λ} {R₀ : V}
    (hes : ESHyp Φ pairing Z mu0 R₀) :
    Φ.EssSurj :=
  essSurj_of_generator Φ Z hes.hZnat hes.hZ mu0 R₀ hes.hR₀ hes.h_img hes.h_gen hes.h_full

/-- **Abstract Theorem 6.12** (bundled hypotheses, arbitrary `Φ`). -/
theorem isEquivalence_of_hyp {om : Λ} {Rω : V} {Z : CentralSystem D} {mu0 : Λ} {R₀ : V}
    (hff : FFHyp Φ om Rω) (hes : ESHyp Φ pairing Z mu0 R₀) : Φ.IsEquivalence where
  faithful := hff.faithful
  full := hff.full
  essSurj := hes.essSurj

end general

/-! ## The functor attached to a commuting action -/

namespace CommutingAction

open MonoidalRightAction

variable {ℬ : Type u₁} [Category.{v₁} ℬ] [MonoidalCategory ℬ]
  [MonoidalRightAction ℬ V] [∀ i, (D.E i).RightLinear ℬ] [∀ i, (D.F i).RightLinear ℬ]
  (h : CommutingAction D ℬ)

/-- **Abstract Theorem 6.12** (the main theorem of the paper, `\label{mainThm}`).

Let `ℬ` act on `𝒱` on the right, commuting with the 2-representation `D`
(`h : CommutingAction D ℬ`; paper: Soergel bimodules acting on `𝒱_{m,n}` by `- ⊗_R B`).
Under the hypotheses of the abstract Proposition 6.6 (a generator `R_ω` of weight `ω`) and of
the abstract Proposition 6.11 (a generator `R₀` of weight `μ₀`, a natural central system `Z`
respected by every strongly equivariant functor, local fullness at `R₀`), the functor
`h.functor : ℬ ⥤ End_𝒜(𝒱)^rev`, `B ↦ (- ⊙ᵣ B, ζ^B)`, is an equivalence of categories.

Together with the instance `h.functorMonoidal : h.functor.Monoidal` (Proposition 6.4), this says
that `h.functor` is an **equivalence of monoidal categories** `ℬ ≃ End_𝒜(𝒱)^rev`; see
`CommutingAction.equivalence` and `CommutingAction.equivalence_isMonoidal`.  (Recall that the
monoidal structure of `StrEquivEnd D` is `G ⊗ H = G ⋙ H`, the paper's `End_𝒜(𝒱)^rev`.) -/
theorem isEquivalence
    -- hypotheses of the abstract Proposition 6.6 (`faithful_of_generator`, `full_of_generator`)
    (om : Λ) (Rω : V)
    (h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
      (h.functor.map f).nat.app Rω = (h.functor.map g).nat.app Rω → f = g)
    (h_lift : ∀ {B B' : ℬ} (φ : (h.functor.obj B).G.obj Rω ⟶ (h.functor.obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, (h.functor.obj B).G.map a ≫ φ = φ ≫ (h.functor.obj B').G.map a) →
        ∃ g : B ⟶ B', (h.functor.map g).nat.app Rω = φ)
    (h_genω : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (h.functor.obj B).G.obj M ⟶ X),
      (∀ f : Rω ⟶ M, (h.functor.obj B).G.map f ≫ u = (h.functor.obj B).G.map f ≫ v) → u = v)
    (h_reach : ∀ M : V, Reach D (D.wt om) M)
    -- hypotheses of the abstract Proposition 6.11 (`essSurj_of_generator`)
    (Z : CentralSystem D) (hZnat : Z.IsNatural)
    (hZ : ∀ G : StrEquivEnd D, G.RespectsCentral Z)
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_img : ∀ M : V, D.wt mu0 M → ∃ B : ℬ, Nonempty ((h.functor.obj B).G.obj R₀ ≅ M))
    (h_gen₀ : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_full : ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
      ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ) :
    h.functor.IsEquivalence :=
  isEquivalence_of_generators h.functor om Rω h_inj h_lift h_genω h_reach Z hZnat hZ mu0 R₀
    hR₀ h_img h_gen₀ h_full

variable {om : Λ} {Rω : V} {Z : CentralSystem D} {mu0 : Λ} {R₀ : V}

/-- **Abstract Theorem 6.12**, bundled hypotheses. -/
theorem isEquivalence' (hff : FFHyp h.functor om Rω)
    (hes : ESHyp h.functor pairing Z mu0 R₀) :
    h.functor.IsEquivalence :=
  isEquivalence_of_hyp hff hes

/-- **Abstract Theorem 6.12**: the equivalence of categories `ℬ ≌ End_𝒜(𝒱)^rev`, with functor
`h.functor` (`B ↦ (- ⊙ᵣ B, ζ^B)`). -/
noncomputable def equivalence (hff : FFHyp h.functor om Rω)
    (hes : ESHyp h.functor pairing Z mu0 R₀) :
    ℬ ≌ StrEquivEnd D :=
  haveI := h.isEquivalence' hff hes
  h.functor.asEquivalence

@[simp] lemma equivalence_functor (hff : FFHyp h.functor om Rω)
    (hes : ESHyp h.functor pairing Z mu0 R₀) : (h.equivalence hff hes).functor = h.functor := rfl

/-- The functor of `h.equivalence` is monoidal (Proposition 6.4). -/
instance equivalenceFunctorMonoidal (hff : FFHyp h.functor om Rω)
    (hes : ESHyp h.functor pairing Z mu0 R₀) : (h.equivalence hff hes).functor.Monoidal :=
  h.functorMonoidal

/-- The inverse of `h.equivalence` is monoidal (Mathlib's `Equivalence.inverseMonoidal`). -/
noncomputable instance equivalenceInverseMonoidal (hff : FFHyp h.functor om Rω)
    (hes : ESHyp h.functor pairing Z mu0 R₀) : (h.equivalence hff hes).inverse.Monoidal :=
  (h.equivalence hff hes).inverseMonoidal

/-- **Abstract Theorem 6.12, monoidal form**: `h.equivalence : ℬ ≌ End_𝒜(𝒱)^rev` is an
equivalence of monoidal categories, i.e. both its functor and its inverse are monoidal and the
unit and counit of the underlying adjunction are monoidal natural transformations
(Mathlib's `Equivalence.IsMonoidal`). -/
theorem equivalence_isMonoidal (hff : FFHyp h.functor om Rω)
    (hes : ESHyp h.functor pairing Z mu0 R₀) :
    (h.equivalence hff hes).IsMonoidal :=
  inferInstance

end CommutingAction

end CatSW
