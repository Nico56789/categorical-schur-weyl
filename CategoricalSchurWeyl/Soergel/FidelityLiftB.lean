/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.LiftBicat5

/-!
# The universal property of `𝒜_{n+1}`: `liftB` extends the given data (packaged statement)

`TwoKM.KLData.liftB hG : TwoKM k n Λ α pairing ⥤ᵖ 𝔅` (`TwoKM/LiftBicat5.lean`) is the pseudofunctor
out of the 2-Kac–Moody algebra (Definition 4.1, `\label{2KM-alg}`) defined by Khovanov–Lauda data
`G` in a `k`-linear bicategory `𝔅` satisfying the relations (`hG : G.IsKL`).  Its type only says
that it is a pseudofunctor; the fact that it *extends the data* was spread over simp lemmas.
`liftB_extends` collects them into one statement:

* objects: `λ ↦ X λ`;
* generating 1-morphisms: `E_i 1_λ ↦ E i λ (λ + α_i)`, `F_i 1_λ ↦ F i λ (λ - α_i)`;
* `mapId` is the identity;
* every generating 2-morphism (dot `x`, crossing `τ`, cup `η`, cap `ε`, the inverses `σInv` of
  `σ_{ij}` (`i ≠ j`), `ρInv`, `ρInvPos`, `ρInvNeg` of `ρ_{i,λ}`) goes to the corresponding
  datum of `G`, conjugated by the structure isomorphisms `mapComp`/`mapId` (which are
  `eqToHom`s, identities when the intermediate weight is the canonical one);
* `k`-linearity on 2-morphisms.

Uniqueness is *not* formalized (see the report `p2_T5.md`): it would require an induction over all
constructors of the presentation `TwoKM.Pre` (structural 2-morphisms included), matching each with
the coherence axioms of an arbitrary pseudofunctor.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CatSW

open CategoryTheory Bicategory

universe w u w₁ v₁ u₁

namespace TwoKM

namespace KLData

variable {n : ℕ} {Λ : Type u} [AddCommGroup Λ] {α : Fin n → Λ} {pairing : Λ → Fin n → ℤ}
  {B : Type u₁} [Bicategory.{w₁, v₁} B] {G : KLData α pairing B}
  {k : Type w} [CommRing k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [LinearBicategory k B]

/-- **Universal property of `𝒜_{n+1}` (existence), packaged.** The pseudofunctor
`liftB hG : 𝒜_{n+1} ⥤ᵖ 𝔅` defined by Khovanov–Lauda data `G` satisfying the relations of
Definition 4.1 extends `G`: on objects, on the generating 1-morphisms `E_i 1_λ`, `F_i 1_λ`, with
identity `mapId`, on all generating 2-morphisms (up to the structure isomorphisms `mapComp`,
`mapId`), and it is `k`-linear on 2-morphisms. -/
theorem liftB_extends (hG : G.IsKL) :
    -- objects
    (∀ a : TwoKM k n Λ α pairing, (liftB hG).obj a = G.X (weight a)) ∧
    -- generating 1-morphisms
    (∀ (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a + α i = weight b),
      (liftB hG).map (TwoKM.E i a b h) = G.E i (weight a) (weight b) h) ∧
    (∀ (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a - α i = weight b),
      (liftB hG).map (TwoKM.F i a b h) =
        G.F i (weight a) (weight b) ((sub_eq_add_neg _ _).symm.trans h)) ∧
    -- identities
    (∀ a : TwoKM k n Λ α pairing, ((liftB hG).mapId a).hom = 𝟙 _) ∧
    -- dots
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (h : weight a + α i = weight b),
      (liftB hG).map₂ (TwoKM.x i h) = G.x i h) ∧
    -- crossings
    (∀ {a b b' c : TwoKM k n Λ α pairing} (i j : Fin n) (h₁ : weight a + α j = weight b)
      (h₂ : weight b + α i = weight c) (h₃ : weight a + α i = weight b')
      (h₄ : weight b' + α j = weight c),
      (liftB hG).map₂ (TwoKM.τ i j h₁ h₂ h₃ h₄) =
        ((liftB hG).mapComp _ _).hom ≫ G.τ i j h₁ h₂ h₃ h₄ ≫ ((liftB hG).mapComp _ _).inv) ∧
    -- cups
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (h₁ : weight a + α i = weight b)
      (h₂ : weight b - α i = weight a),
      (liftB hG).map₂ (TwoKM.η i h₁ h₂) =
        ((liftB hG).mapId a).hom ≫ G.η i h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
          ((liftB hG).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).inv) ∧
    -- caps
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (h₁ : weight a - α i = weight b)
      (h₂ : weight b + α i = weight a),
      (liftB hG).map₂ (TwoKM.ε i h₁ h₂) =
        ((liftB hG).mapComp _ _).hom ≫ G.ε i ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
          ((liftB hG).mapId a).inv) ∧
    -- inverses of `σ_{ij}`, `i ≠ j`
    (∀ {a b b' c : TwoKM k n Λ α pairing} (i j : Fin n) (hij : i ≠ j)
      (h₁ : weight a + α j = weight b) (h₂ : weight b - α i = weight c)
      (h₃ : weight a - α i = weight b') (h₄ : weight b' + α j = weight c),
      (liftB hG).map₂ (TwoKM.σInv i j hij h₁ h₂ h₃ h₄) =
        ((liftB hG).mapComp _ _).hom ≫
          G.σInv i j hij h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((liftB hG).mapComp _ _).inv) ∧
    -- entries of the inverse of `ρ_{i,λ}`
    (∀ {a b b' : TwoKM k n Λ α pairing} (i : Fin n) (h₁ : weight a + α i = weight b)
      (h₂ : weight b - α i = weight a) (h₃ : weight a - α i = weight b')
      (h₄ : weight b' + α i = weight a),
      (liftB hG).map₂ (TwoKM.ρInv i h₁ h₂ h₃ h₄) =
        ((liftB hG).mapComp _ _).hom ≫
          G.ρInv i h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((liftB hG).mapComp _ _).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (m : ℕ) (hm : m < (pairing (weight a) i).toNat)
      (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a),
      (liftB hG).map₂ (TwoKM.ρInvPos i m hm h₁ h₂) =
        ((liftB hG).mapId a).hom ≫ G.ρInvPos i m hm ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
          ((liftB hG).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (m : ℕ)
      (hm : m < (-pairing (weight a) i).toNat)
      (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a),
      (liftB hG).map₂ (TwoKM.ρInvNeg i m hm h₁ h₂) =
        ((liftB hG).mapComp _ _).hom ≫ G.ρInvNeg i m hm h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
          ((liftB hG).mapId a).inv) ∧
    -- `k`-linearity
    (∀ {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (η θ : f ⟶ g),
      (liftB hG).map₂ (η + θ) = (liftB hG).map₂ η + (liftB hG).map₂ θ) ∧
    (∀ {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (r : k) (η : f ⟶ g),
      (liftB hG).map₂ (r • η) = r • (liftB hG).map₂ η) :=
  ⟨liftB_obj hG, liftB_map_E hG, liftB_map_F hG, liftB_mapId_hom hG,
    fun i h => liftB_map₂_x hG i h, fun i j h₁ h₂ h₃ h₄ => liftB_map₂_τ hG i j h₁ h₂ h₃ h₄,
    fun i h₁ h₂ => liftB_map₂_η hG i h₁ h₂, fun i h₁ h₂ => liftB_map₂_ε hG i h₁ h₂,
    fun i j hij h₁ h₂ h₃ h₄ => liftB_map₂_σInv hG i j hij h₁ h₂ h₃ h₄,
    fun i h₁ h₂ h₃ h₄ => liftB_map₂_ρInv hG i h₁ h₂ h₃ h₄,
    fun i m hm h₁ h₂ => liftB_map₂_ρInvPos hG i m hm h₁ h₂,
    fun i m hm h₁ h₂ => liftB_map₂_ρInvNeg hG i m hm h₁ h₂,
    fun η θ => liftB_map₂_add hG η θ, fun r η => liftB_map₂_smul hG r η⟩

end KLData

end TwoKM

end CatSW
