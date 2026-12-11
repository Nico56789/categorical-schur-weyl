/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Words
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Abstract form of Proposition 6.6: full faithfulness

Let `D` be a 2-representation datum on `𝒱` and `Φ : ℬ ⥤ End_𝒜(𝒱)` a functor
(in the paper `Φ(B) = (- ⊗_R B, ζ^B)`).  We prove that `Φ` is fully faithful as soon as there
are a weight `ω` and an object `R_ω ∈ 𝒱_ω` such that

* `h_inj`  : a morphism `f` of `ℬ` is determined by the component `Φ(f)_{R_ω}`
  (paper: "`F(f)_{R_ω}` is just `f`");
* `h_lift` : every morphism `Φ_B(R_ω) ⟶ Φ_{B'}(R_ω)` commuting with the endomorphisms of `R_ω`
  is of the form `Φ(g)_{R_ω}` (paper: "naturality with respect to multiplication by `p ∈ R`
  shows that `g` is an `(R,R)`-bimodule map");
* `h_gen`  : for `M ∈ 𝒱_ω` the morphisms `Φ_B(h)`, `h : R_ω ⟶ M`, are jointly epimorphic
  (paper: the maps `h_y`, `y ∈ M`);
* `h_reach`: every object reaches `𝒱_ω` through functors `E_i`, `F_i` which are faithful on the
  relevant weight subcategory, and through finite retract-sums
  (paper: "starting from any `μ` we can reach `ω` by a sequence of faithful functors").
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

/-- A functor is faithful on the full subcategory defined by an object property. -/
def FaithfulOn (F : V ⥤ V) (P : ObjectProperty V) : Prop :=
  ∀ ⦃X Y : V⦄, P X → P Y → Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

/-- Objects from which the subcategory `P₀` can be reached by weight-locally faithful
functors `E_i`, `F_i`, and by finite retract-sums. -/
inductive Reach (D : KMData k I Λ V) (P₀ : ObjectProperty V) : V → Prop
  | base (M : V) : P₀ M → Reach D P₀ M
  | stepE (lam : Λ) (i : I) (M : V) : D.wt lam M → FaithfulOn (D.E i) (D.wt lam) →
      Reach D P₀ ((D.E i).obj M) → Reach D P₀ M
  | stepF (lam : Λ) (i : I) (M : V) : D.wt lam M → FaithfulOn (D.F i) (D.wt lam) →
      Reach D P₀ ((D.F i).obj M) → Reach D P₀ M
  | sum {ι : Type} [Fintype ι] (M : V) (N : ι → V) (inc : ∀ j, N j ⟶ M) (pr : ∀ j, M ⟶ N j)
      (h : ∑ j, pr j ≫ inc j = 𝟙 M) : (∀ j, Reach D P₀ (N j)) → Reach D P₀ M

variable {D : KMData k I Λ V}

/-- Two strongly equivariant natural transformations which agree on `P₀` agree on every object
from which `P₀` can be reached. -/
theorem StrEquivEnd.Hom.app_eq_of_reach {G H : StrEquivEnd D} (α β : G ⟶ H)
    {P₀ : ObjectProperty V} (h₀ : ∀ M, P₀ M → α.nat.app M = β.nat.app M) :
    ∀ M, Reach D P₀ M → α.nat.app M = β.nat.app M := by
  intro M hM
  induction hM with
  | base M hM => exact h₀ M hM
  | stepE lam i M hM hfaith _ ih =>
    apply hfaith (G.map_wt lam M hM) (H.map_wt lam M hM)
    have h1 := Hom.comm α i M
    have h2 := Hom.comm β i M
    rw [ih] at h1
    rw [h1] at h2
    exact (cancel_mono _).1 h2
  | stepF lam i M hM hfaith _ ih =>
    apply hfaith (G.map_wt lam M hM) (H.map_wt lam M hM)
    have h1 := Hom.comm' α i M
    have h2 := Hom.comm' β i M
    rw [ih] at h1
    rw [h1] at h2
    exact (cancel_mono _).1 h2
  | sum M N inc pr h _ ih =>
    -- decompose `γ_M` through the retract-sum `M ≅ ⊕ N j`
    have key : ∀ γ : G ⟶ H,
        γ.nat.app M = ∑ j, G.G.map (pr j) ≫ γ.nat.app (N j) ≫ H.G.map (inc j) := by
      intro γ
      conv_lhs => rw [← Category.id_comp (γ.nat.app M), ← G.G.map_id, ← h, Functor.map_sum,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Functor.map_comp, Category.assoc, γ.nat.naturality]
    rw [key α, key β]
    simp only [ih]

variable {ℬ : Type*} [Category ℬ]

/-- **Abstract Proposition 6.6.** -/
theorem faithful_of_generator (Φ : ℬ ⥤ StrEquivEnd D) (Rω : V)
    (h_inj : ∀ {B B' : ℬ} (f g : B ⟶ B'),
      (Φ.map f).nat.app Rω = (Φ.map g).nat.app Rω → f = g) :
    Φ.Faithful := by
  exact ⟨fun {_ _} f g hfg => h_inj f g (by rw [hfg])⟩

/-- **Abstract Proposition 6.6.** -/
theorem full_of_generator (Φ : ℬ ⥤ StrEquivEnd D) (om : Λ) (Rω : V)
    (h_lift : ∀ {B B' : ℬ} (φ : (Φ.obj B).G.obj Rω ⟶ (Φ.obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, (Φ.obj B).G.map a ≫ φ = φ ≫ (Φ.obj B').G.map a) →
        ∃ g : B ⟶ B', (Φ.map g).nat.app Rω = φ)
    (h_gen : ∀ (M : V), D.wt om M → ∀ (B : ℬ) {X : V} (u v : (Φ.obj B).G.obj M ⟶ X),
      (∀ h : Rω ⟶ M, (Φ.obj B).G.map h ≫ u = (Φ.obj B).G.map h ≫ v) → u = v)
    (h_reach : ∀ M : V, Reach D (D.wt om) M) :
    Φ.Full := by
  refine ⟨fun {B B'} η => ?_⟩
  obtain ⟨g, hg⟩ := h_lift (B := B) (B' := B') (η.nat.app Rω) (fun a => η.nat.naturality a)
  refine ⟨g, StrEquivEnd.hom_ext (NatTrans.ext (funext fun M => ?_))⟩
  refine StrEquivEnd.Hom.app_eq_of_reach (P₀ := D.wt om) _ _ (fun M hM => ?_) M (h_reach M)
  refine h_gen M hM B _ _ (fun f => ?_)
  rw [(Φ.map g).nat.naturality f, η.nat.naturality f, hg]

end CatSW
