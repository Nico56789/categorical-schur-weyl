/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.MainTheorems2
public import CategoricalSchurWeyl.Soergel.TheoremGradedShift2Monoidal

/-!
# Theorem 7.2 (`thm:graded`), complete statement for the Khovanov–Lauda datum

> **Theorem 7.2.** For all `m ≥ 1` and `n ≥ 0`, tensoring on the right gives a fully faithful
> monoidal functor `F : 𝓑_m^gr ⟶ End^gr_{𝒜_{n+1}}(𝒱_{m,n})^rev` commuting with shifts.
> If `n ≥ 1` and `m ≤ n + 1`, it is an equivalence.

* `theorem_7_2_shift_natural`: `F` commutes with the shifts in the sense of Mathlib's
  `Functor.CommShift` (instance `Φgr_commShift`, `TheoremGradedShift2.lean`): natural
  isomorphisms `Σ_t ⋙ F ≅ F ⋙ (-){t}` whose components are `Φgr_shiftIso` (= the canonical
  isomorphisms `M ⊗ B{t} ≅ (M ⊗ B){t}`), compatible with the `ℤ`-action structure
  (`t = 0`, `a + b`).
* `theorem_7_2_shift_monoidal`: compatibility with the monoidal structures: the commutation
  isomorphisms are those induced by `μ` and `B{t} ≅ B ⊗ R{t}`, `F(R{t}) ≅ SVgr t`, and they are
  compatible with `B ⊗ B'{t} ≅ (B ⊗ B'){t}` and `B{t} ⊗ B' ≅ (B ⊗ B'){t}`.
* `theorem_7_2_complete`: fully faithful, `k`-linear (additive), monoidal, commuting with shifts
  (naturally and coherently) for all `m, n`; an equivalence when `1 ≤ m ≤ n + 1`, `1 ≤ n`.
* A few `rfl` checks that the monoidal structures of `𝓑^gr` and `End^gr` and the monoidal
  structure of `F^gr` are the restrictions of the ungraded ones, and that the morphisms of
  `End^gr` are the strongly equivariant transformations with degree-`0` components.
-/

@[expose] public section

namespace CatSW

namespace Vmn

open CategoryTheory MonoidalCategory Bicategory

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### Sanity checks on the definitions used in Theorem 7.2 -/

section Checks

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

omit [IsDomain k] in
/-- The tensor product of `𝓑^gr` is that of `𝓑`. -/
lemma Deg0Bcat_tensorObj (B B' : Deg0 (Bcat k m)) : (B ⊗ B').obj = B.obj ⊗ B'.obj := rfl

omit [IsDomain k] in
/-- The tensor product of morphisms of `𝓑^gr` is that of `𝓑`. -/
lemma Deg0Bcat_tensorHom {B₁ B₂ B₁' B₂' : Deg0 (Bcat k m)} (f : B₁ ⟶ B₂) (g : B₁' ⟶ B₂') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

omit [IsDomain k] in
/-- The associator of `𝓑^gr` is that of `𝓑`. -/
lemma Deg0Bcat_associator (B B' B'' : Deg0 (Bcat k m)) :
    (α_ B B' B'').hom.hom = (α_ B.obj B'.obj B''.obj).hom := rfl

/-- The tensor product of `End^gr` is that of `End_𝒜(𝒱_{m,n})^rev` (`G ⊗ H = G ⋙ H`). -/
lemma EndGr_tensorObj (G H : EndGr (D τ)) : (G ⊗ H).obj.obj = G.obj.obj ⊗ H.obj.obj := rfl

/-- An object of `End^gr` is a graded strongly equivariant functor (paper's definition, §7.1):
`G` preserves the degrees of all homogeneous morphisms and the `ζ_i` have degree-`0` components. -/
lemma EndGr_obj_isGraded (G : EndGr (D τ)) :
    (∀ {M N : Vcat k n m} (f : M ⟶ N) (d : ℤ), IsDeg f d → IsDeg (G.obj.obj.G.map f) d) ∧
      ∀ (i : Fin n) (M : Vcat k n m), IsDeg ((G.obj.obj.ζ i).hom.app M) 0 :=
  ⟨G.obj.property.map_deg, G.obj.property.ζ_deg⟩

/-- A morphism of `End^gr` is a strongly equivariant natural transformation with degree-`0`
components (paper, §7.1). -/
lemma EndGr_hom_isDeg {G H : EndGr (D τ)} (θ : G ⟶ H) (M : Vcat k n m) :
    IsDeg (θ.hom.hom.nat.app M) 0 := θ.property M

/-- The monoidal structure of `F^gr` is that of `F` (Proposition 6.4): `μ` is the associator
`(M ⊗ B) ⊗ B' ≅ M ⊗ (B ⊗ B')`. -/
lemma Φgr_μ_app (B B' : Deg0 (Bcat k m)) (M : Vcat k n m) :
    ((Functor.LaxMonoidal.μ (Φgr τ) B B').hom.hom.nat.app M).hom =
      (α_ M.obj B.obj.obj B'.obj.obj).hom := rfl

end Checks

/-! ### Theorem 7.2 for the Khovanov–Lauda datum -/

variable (k n m)

/-- **Theorem 7.2, "commuting with shifts", natural and coherent form** (Khovanov–Lauda datum).
`F = Φgr τKL : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` carries the structure of a functor commuting with
the `ℤ`-actions by shifts (`Φgr_commShift`, Mathlib's `Functor.CommShift`), where:
* on `𝓑^gr`, `B{t} = Bshift B t`;
* on `End^gr`, `G{t} = G ⊗ SVgr t` (values shifted: `M ↦ G(M){t}`);
and
1. the commutation isomorphisms `F(B{t}) ≅ F(B){t}` are the isomorphisms `Φgr_shiftIso B t`
   (and they form natural isomorphisms `Σ_t ⋙ F ≅ F ⋙ (-){t}`);
2. they are compatible with the zero shift (`B{0} ≅ B`, `G{0} ≅ G`);
3. they are compatible with the addition (`B{a+b} ≅ B{a}{b}`, `G{a+b} ≅ G{a}{b}`). -/
theorem theorem_7_2_shift_natural :
    (∀ (t : ℤ) (B : Deg0 (Bcat k m)),
        ((Φgr (τKL k n m)).commShiftIso t).app B = Φgr_shiftIso (τKL k n m) B.obj t) ∧
      (Φgr (τKL k n m)).commShiftIso (0 : ℤ) = Functor.CommShift.isoZero (Φgr (τKL k n m)) ℤ ∧
      ∀ a b : ℤ, (Φgr (τKL k n m)).commShiftIso (a + b) =
        Functor.CommShift.isoAdd ((Φgr (τKL k n m)).commShiftIso a)
          ((Φgr (τKL k n m)).commShiftIso b) :=
  ⟨Φgr_commShiftIso_app _, Functor.commShiftIso_zero _ _, Functor.commShiftIso_add _⟩

/-- **Theorem 7.2, naturality in `B`** of `F(B{t}) ≅ F(B){t}` (the existing `Φgr_shiftIso`), for
every degree-`0` morphism `f : B ⟶ B'` of `𝓑^gr`. -/
theorem theorem_7_2_shift_naturality {B B' : Deg0 (Bcat k m)} (f : B ⟶ B') (t : ℤ) :
    (Φgr (τKL k n m)).map ((CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).map f) ≫
        (Φgr_shiftIso (τKL k n m) B'.obj t).hom =
      (Φgr_shiftIso (τKL k n m) B.obj t).hom ≫
        (CategoryTheory.shiftFunctor (EndGr (D (τKL k n m))) t).map ((Φgr (τKL k n m)).map f) := by
  rw [← Φgr_commShiftIso_app, ← Φgr_commShiftIso_app]
  exact ((Φgr (τKL k n m)).commShiftIso t).hom.naturality f

/-- **Theorem 7.2, shifts and the monoidal structures** (Khovanov–Lauda datum).
1. The shift of `𝓑^gr` is tensoring with `R{t}` (`shiftBTensorIso`), that of `End^gr` is
   tensoring with `SVgr t ≅ F(R{t})`, and the commutation isomorphism of `F` with the shifts is
   induced by the monoidal structure `μ` of `F`.
2. Compatibility with `B ⊗ B'{t} ≅ (B ⊗ B'){t}`.
3. Compatibility with `B{t} ⊗ B' ≅ (B ⊗ B'){t}` (through the shift isomorphisms
   `SVgr t ⊗ G ≅ G ⊗ SVgr t`, `G(M{t}) ≅ G(M){t}`, of §7.1). -/
theorem theorem_7_2_shift_monoidal (t : ℤ) :
    (∀ B : Deg0 (Bcat k m), ((Φgr (τKL k n m)).commShiftIso t).app B =
      (Φgr (τKL k n m)).mapIso ((shiftBTensorIso k m t).app B) ≪≫
        (Functor.Monoidal.μIso (Φgr (τKL k n m)) B ⟨unitShift k m t⟩).symm ≪≫
          whiskerLeftIso ((Φgr (τKL k n m)).obj B) (ΦgrUnitShiftIso (τKL k n m) t)) ∧
    (∀ B B' : Deg0 (Bcat k m),
      (Φgr (τKL k n m)).map (tensorShiftRightIsoB B B' t).hom ≫
          ((Φgr (τKL k n m)).commShiftIso t).hom.app (B ⊗ B') =
        (Functor.Monoidal.μIso (Φgr (τKL k n m)) B _).inv ≫
          ((Φgr (τKL k n m)).obj B ◁ ((Φgr (τKL k n m)).commShiftIso t).hom.app B') ≫
            (α_ ((Φgr (τKL k n m)).obj B) ((Φgr (τKL k n m)).obj B') (SVgr (τKL k n m) t)).inv ≫
              ((Functor.Monoidal.μIso (Φgr (τKL k n m)) B B').hom ▷ SVgr (τKL k n m) t)) ∧
    (∀ B B' : Deg0 (Bcat k m),
      (Φgr (τKL k n m)).map (tensorShiftLeftIsoB B B' t).hom ≫
          ((Φgr (τKL k n m)).commShiftIso t).hom.app (B ⊗ B') =
        (Functor.Monoidal.μIso (Φgr (τKL k n m)) _ B').inv ≫
          (((Φgr (τKL k n m)).commShiftIso t).hom.app B ▷ (Φgr (τKL k n m)).obj B') ≫
            (α_ ((Φgr (τKL k n m)).obj B) (SVgr (τKL k n m) t) ((Φgr (τKL k n m)).obj B')).hom ≫
              ((Φgr (τKL k n m)).obj B ◁
                (shiftComm (τKL k n m) ((Φgr (τKL k n m)).obj B') t).hom) ≫
                (α_ ((Φgr (τKL k n m)).obj B) ((Φgr (τKL k n m)).obj B')
                    (SVgr (τKL k n m) t)).inv ≫
                  ((Functor.Monoidal.μIso (Φgr (τKL k n m)) B B').hom ▷ SVgr (τKL k n m) t)) :=
  ⟨Φgr_commShiftIso_eq_μ _ t, fun B B' => Φgr_commShift_tensor_right _ B B' t,
    fun B B' => Φgr_commShift_tensor_left _ B B' t⟩

/-- **Theorem 7.2, complete statement** (Khovanov–Lauda datum). For all `m`, `n`, the functor
`F = Φgr τKL : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is faithful, full, additive, `k`-linear, monoidal
(the instance `Φgr_monoidal`), and commutes with shifts naturally and coherently (the instance
`Φgr_commShift`, whose commutation isomorphisms are `Φgr_shiftIso`; compatibility with `0` and
`+`). If `1 ≤ m ≤ n + 1` and `1 ≤ n`, it is moreover an equivalence of categories. -/
theorem theorem_7_2_complete :
    (Φgr (τKL k n m)).Faithful ∧ (Φgr (τKL k n m)).Full ∧ (Φgr (τKL k n m)).Additive ∧
      (Φgr (τKL k n m)).Linear k ∧ Nonempty (Φgr (τKL k n m)).Monoidal ∧
      Nonempty ((Φgr (τKL k n m)).CommShift ℤ) ∧
      (∀ (t : ℤ) (B : Deg0 (Bcat k m)),
        ((Φgr (τKL k n m)).commShiftIso t).app B = Φgr_shiftIso (τKL k n m) B.obj t) ∧
      (Φgr (τKL k n m)).commShiftIso (0 : ℤ) = Functor.CommShift.isoZero (Φgr (τKL k n m)) ℤ ∧
      (∀ a b : ℤ, (Φgr (τKL k n m)).commShiftIso (a + b) =
        Functor.CommShift.isoAdd ((Φgr (τKL k n m)).commShiftIso a)
          ((Φgr (τKL k n m)).commShiftIso b)) ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (Φgr (τKL k n m)).IsEquivalence) :=
  ⟨(theorem_7_2_fullyFaithful k n m).1, (theorem_7_2_fullyFaithful k n m).2, inferInstance,
    inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩, (theorem_7_2_shift_natural k n m).1,
    (theorem_7_2_shift_natural k n m).2.1, (theorem_7_2_shift_natural k n m).2.2,
    fun hm hmn hn => theorem_7_2 hm hmn hn⟩

end Vmn

end CatSW
