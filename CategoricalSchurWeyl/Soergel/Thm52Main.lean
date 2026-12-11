/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52KL

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence: the 2-functor `𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0`

Paper, `paper/main.tex` l. 2047–2100 (§5.2) and Theorem 5.2, l. 2104–2106:

> **Theorem 5.2.** The above assignments define a 2-functor `𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0`.
> Postcomposition gives an integrable 2-representation on `𝒱_{m,n}`.

`VV k n m : TwoKM k n (Wt n) Vmn.α Vmn.pairing ⥤ᵖ (SBimZero k m)ᵒᵖ` is the pseudofunctor
obtained from the universal property of the presentation of `𝒜_{n+1}` (Definition 4.1,
`TwoKM.KLData.liftB`, TwoKM/LiftBicat5.lean) applied to the assignments of §5.2
(`G k n m`, Thm52Data.lean), which satisfy the relations of Definition 4.1 (`G_isKL`,
Thm52KL.lean).  `theorem_5_2_twoFunctor` records its values on objects, generating 1-morphisms
and generating 2-morphisms (= the assignments) and its `k`-linearity.

## Correspondence with the paper's assignments (l. 2047–2100)

* objects (l. 2049–2056): `VV.obj λ = Xo k m λ`, i.e. `R^{L(μ)}` if `λ = ofComp μ`
  (`cw_eq_some`), the zero algebra (the adjoined object `0`) otherwise (`VV_obj`);
* 1-morphisms (l. 2058–2066): `VV.map (E_i 1_λ)` is the bimodule `VWo (cw λ) (cw (λ+α_i)) (E i)`
  (`VV_map_E`, `Θo_Eo`), i.e. `1_{μ'} 𝕍(E_i) 1_μ`, which is `E_i(μ){μ_{i+1}-1}` up to a degree-0
  isomorphism (`VW_E_iso`, Thm69Bim.lean) when `μ' = μ + α_i` is in the support, and `0`
  otherwise (`VW_E_isZero`; the zero object when an endpoint is not in the support); same for
  `F_i` (`VW_F_iso`, `VW_F_isZero`).  These are singular Soergel bimodules (`VV_map_is1Mor`);
* the dot (l. 2068–2070, "multiplication by `ξ_i`"), the crossing (l. 2072–2090, the
  Khovanov–Lauda formulas = `τKL`/`tauGlobal`), the cup and the cap (l. 2092–2098): the
  weight-`μ` parts of the global maps `xGlobal i`, `τKL i j`, `cupGlobal i`, `capGlobal i`
  (`G_x_spec`, `G_τ_spec`, `G_η_spec`, `G_ε_spec`: after inflation by `1_{μ'} ⊗ -` and the
  canonical isomorphisms `ΨE`, `ΨF`, `Ψ1`, `Ψc`, they *are* `xGlobal i ▷ 1_μ`, etc.);
* the generators added for the inversion relations (Definition 4.1, l. 1238): the entries of the
  (unique) two-sided inverses of the images of `σ_ij` and `ρ_{i,λ}` (the relations
  `sigma_hom_inv`, …, `rhoNeg_5` of `G_isKL`).

## Modelling choices (documented)

* **The zero object.** The adjoined object `0` of `𝒮Bim_0` is the zero algebra `SBim0.Zalg`; the
  1-morphisms to and from it are unique up to unique isomorphism (all bimodules over the zero
  ring are zero), see Thm52SBim.lean.
* **Pseudofunctor into the non-strict bicategory.** The paper strictifies `𝒮Bim` and asks for a
  strict 2-functor; here `VV` is a pseudofunctor into the (non-strict) bicategory
  `(SBimZero k m)ᵒᵖ` of bimodules with the tensor product, whose `mapId` is the identity and whose
  `mapComp` are `eqToIso`s (identities as soon as the intermediate weight is the canonical one).
  By coherence this is equivalent to a strict 2-functor into a strictification.
* **Direction.** In the paper a 1-morphism `K → J` of `𝒮Bim` is an `(R^J, R^K)`-bimodule, while
  in `GrAlg k` an `(R^J, R^K)`-bimodule is a 1-morphism `R^J ⟶ R^K`: the paper's `𝒮Bim_0` is the
  1-cell opposite `(SBimZero k m)ᵒᵖ` (2-morphisms unchanged; composition `f ≫ g` in the opposite
  is the tensor product `g ⊗ f`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp LiftBicatSimp TwoKM

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### The generators are the paper's maps -/

section Generators

variable {a : Wt n}

lemma Hof_dot (i : Fin n) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.dot i a : PreV k n a _ _) μ = gcell (W := .E i) (W' := .E i) (xGlobal i) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .E i) (W' := .E i) _ μ).trans ?_
  exact (cj_x i (RV k μ)).symm

lemma Hof_cross (i j : Fin n) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.cross i j a : PreV k n a _ _) μ =
      gcell (W := .comp (.E i) (.E j)) (W' := .comp (.E j) (.E i)) (τKL k n m i j) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp (.E i) (.E j)) (W' := .comp (.E j) (.E i)) _ μ).trans ?_
  exact (cj_τ i j (RV k μ)).symm

lemma Hof_cup (i : Fin n) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.cup i a : PreV k n a _ _) μ =
      gcell (W := .one) (W' := .comp (.F i) (.E i)) (cupGlobal i) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .one) (W' := .comp (.F i) (.E i)) _ μ).trans ?_
  exact (cj_η i (RV k μ)).symm

lemma Hof_cap (i : Fin n) (μ : WeakComp n m) (e : ofComp μ = a) :
    Hof (Pre.cap i a : PreV k n a _ _) μ =
      gcell (W := .comp (.E i) (.F i)) (W' := .one) (capGlobal i) μ := by
  refine Hof_eq _ μ e _ ?_
  refine (real_gcell_Rmu (W := .comp (.E i) (.F i)) (W' := .one) _ μ).trans ?_
  exact (cj_ε i (RV k μ)).symm

lemma Hofo_dot (i : Fin n) (a : Wt n) :
    Hofo k (Pre.dot i a : PreV k n a _ _) (cw m a) = xGlobal i ▷ Pwo k (cw m a) := by
  rcases e : cw m a with _ | μ
  · exact eq_of_none_src _ _
  · exact Hof_dot i μ (cw_eq_some.1 e)

lemma Hofo_cross (i j : Fin n) (a : Wt n) :
    Hofo k (Pre.cross i j a : PreV k n a _ _) (cw m a) = τKL k n m i j ▷ Pwo k (cw m a) := by
  rcases e : cw m a with _ | μ
  · exact eq_of_none_src _ _
  · exact Hof_cross i j μ (cw_eq_some.1 e)

lemma Hofo_cup (i : Fin n) (a : Wt n) :
    Hofo k (Pre.cup i a : PreV k n a _ _) (cw m a) = cupGlobal i ▷ Pwo k (cw m a) := by
  rcases e : cw m a with _ | μ
  · exact eq_of_none_src _ _
  · exact Hof_cup i μ (cw_eq_some.1 e)

lemma Hofo_cap (i : Fin n) (a : Wt n) :
    Hofo k (Pre.cap i a : PreV k n a _ _) (cw m a) = capGlobal i ▷ Pwo k (cw m a) := by
  rcases e : cw m a with _ | μ
  · exact eq_of_none_src _ _
  · exact Hof_cap i μ (cw_eq_some.1 e)

/-- **The dot is multiplication by `ξ_i`** (paper l. 2068–2070): its inflation `1_b ⊗ 𝕍(x_i)`
is the weight-`a` part `xGlobal i ▷ 1_a` of the global dot, through the canonical isomorphism
`ΨE : 𝕍(E_i) ⊗ 1_a ≅ 1_b ⊗ 𝕍(E_i 1_a)`. -/
theorem G_x_spec (i : Fin n) {a b : Wt n} (h : a + Vmn.α i = b) :
    (ΨE i a b h).hom ≫ Pwo k (cw m b) ◁ Θ ((G k n m).x i h) =
      xGlobal i ▷ Pwo k (cw m a) ≫ (ΨE i a b h).hom := by
  rw [← Hofo_dot]
  exact cellOf_spec _ _ _

/-- **The crossing is given by the Khovanov–Lauda formulas** (paper l. 2072–2090, `τKL`). -/
theorem G_τ_spec (i j : Fin n) {a b b' c : Wt n} (h₁ : a + Vmn.α j = b) (h₂ : b + Vmn.α i = c)
    (h₃ : a + Vmn.α i = b') (h₄ : b' + Vmn.α j = c) :
    (Ψc (ΨE i b c h₂) (ΨE j a b h₁)).hom ≫ Pwo k (cw m c) ◁ Θ ((G k n m).τ i j h₁ h₂ h₃ h₄) =
      τKL k n m i j ▷ Pwo k (cw m a) ≫ (Ψc (ΨE j b' c h₄) (ΨE i a b' h₃)).hom := by
  rw [← Hofo_cross]
  exact cellOf_spec _ _ _

/-- **The cup is the unit of §5.2** (paper l. 2092–2094, `cupGlobal`). -/
theorem G_η_spec (i : Fin n) {a b : Wt n} (h₁ : a + Vmn.α i = b) (h₂ : b + -Vmn.α i = a) :
    (Ψ1 a).hom ≫ Pwo k (cw m a) ◁ Θ ((G k n m).η i h₁ h₂) =
      cupGlobal i ▷ Pwo k (cw m a) ≫ (Ψc (ΨF i b a h₂) (ΨE i a b h₁)).hom := by
  rw [← Hofo_cup]
  exact cellOf_spec _ _ _

/-- **The cap is the counit of §5.2** (paper l. 2095–2098, `capGlobal`). -/
theorem G_ε_spec (i : Fin n) {a b : Wt n} (h₁ : a + -Vmn.α i = b) (h₂ : b + Vmn.α i = a) :
    (Ψc (ΨE i b a h₂) (ΨF i a b h₁)).hom ≫ Pwo k (cw m a) ◁ Θ ((G k n m).ε i h₁ h₂) =
      capGlobal i ▷ Pwo k (cw m a) ≫ (Ψ1 a).hom := by
  rw [← Hofo_cap]
  exact cellOf_spec _ _ _

/-- The bimodule of `E_i 1_a` is `1_{b} 𝕍(E_i) 1_{a}` (zero outside the support). -/
lemma Θo_Eo (i : Fin n) (a b : Wt n) : Θo (Eo k m i a b) = VWo k m (cw m a) (cw m b) (.E i) := rfl

/-- The bimodule of `F_i 1_a` is `1_{b} 𝕍(F_i) 1_{a}` (zero outside the support). -/
lemma Θo_Fo (i : Fin n) (a b : Wt n) : Θo (Fo k m i a b) = VWo k m (cw m a) (cw m b) (.F i) := rfl

end Generators

/-! ### The 2-functor -/

variable (k n m) in
/-- **Theorem 5.2, first sentence** (`thm:KL-2rep`, paper l. 2104–2105): the 2-functor
`𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0` defined by the assignments of §5.2, as a pseudofunctor
`TwoKM k n (Wt n) α pairing ⥤ᵖ (SBimZero k m)ᵒᵖ` (see the module docstring for the modelling
choices). -/
noncomputable def VV : TwoKM k n (Wt n) Vmn.α Vmn.pairing ⥤ᵖ (SBimZero k m)ᵒᵖ :=
  TwoKM.KLData.liftB (G := G k n m) (k := k) G_isKL

section Values

variable {a b b' c : TwoKM k n (Wt n) Vmn.α Vmn.pairing}

@[simp] lemma VV_obj (a : TwoKM k n (Wt n) Vmn.α Vmn.pairing) :
    (VV k n m).obj a = Xo k m (weight a) := rfl

@[simp] lemma VV_map_E (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
    (h : weight a + Vmn.α i = weight b) :
    (VV k n m).map (TwoKM.E i a b h) = Eo k m i (weight a) (weight b) := rfl

@[simp] lemma VV_map_F (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
    (h : weight a - Vmn.α i = weight b) :
    (VV k n m).map (TwoKM.F i a b h) = Fo k m i (weight a) (weight b) := rfl

lemma VV_mapId_hom (a : TwoKM k n (Wt n) Vmn.α Vmn.pairing) :
    ((VV k n m).mapId a).hom = 𝟙 _ := rfl

@[simp] lemma VV_map₂_x (i : Fin n) (h : weight a + Vmn.α i = weight b) :
    (VV k n m).map₂ (TwoKM.x i h) = (G k n m).x i h := rfl

lemma VV_map₂_τ (i j : Fin n) (h₁ : weight a + Vmn.α j = weight b)
    (h₂ : weight b + Vmn.α i = weight c) (h₃ : weight a + Vmn.α i = weight b')
    (h₄ : weight b' + Vmn.α j = weight c) :
    (VV k n m).map₂ (TwoKM.τ i j h₁ h₂ h₃ h₄) =
      ((VV k n m).mapComp (TwoKM.E j a b h₁) (TwoKM.E i b c h₂)).hom ≫ (G k n m).τ i j h₁ h₂ h₃ h₄ ≫
        ((VV k n m).mapComp (TwoKM.E i a b' h₃) (TwoKM.E j b' c h₄)).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_τ (G := G k n m) (k := k) G_isKL i j h₁ h₂ h₃ h₄

lemma VV_map₂_η (i : Fin n) (h₁ : weight a + Vmn.α i = weight b)
    (h₂ : weight b - Vmn.α i = weight a) :
    (VV k n m).map₂ (TwoKM.η i h₁ h₂) =
      ((VV k n m).mapId a).hom ≫ (G k n m).η i h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
        ((VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_η (G := G k n m) (k := k) G_isKL i h₁ h₂

lemma VV_map₂_ε (i : Fin n) (h₁ : weight a - Vmn.α i = weight b)
    (h₂ : weight b + Vmn.α i = weight a) :
    (VV k n m).map₂ (TwoKM.ε i h₁ h₂) =
      ((VV k n m).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).hom ≫ (G k n m).ε i ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
        ((VV k n m).mapId a).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_ε (G := G k n m) (k := k) G_isKL i h₁ h₂

lemma VV_map₂_σInv (i j : Fin n) (hij : i ≠ j) (h₁ : weight a + Vmn.α j = weight b)
    (h₂ : weight b - Vmn.α i = weight c) (h₃ : weight a - Vmn.α i = weight b')
    (h₄ : weight b' + Vmn.α j = weight c) :
    (VV k n m).map₂ (TwoKM.σInv i j hij h₁ h₂ h₃ h₄) =
      ((VV k n m).mapComp (TwoKM.E j a b h₁) (TwoKM.F i b c h₂)).hom ≫
        (G k n m).σInv i j hij h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
          ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((VV k n m).mapComp (TwoKM.F i a b' h₃) (TwoKM.E j b' c h₄)).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_σInv (G := G k n m) (k := k) G_isKL i j hij h₁ h₂ h₃ h₄

lemma VV_map₂_ρInv (i : Fin n) (h₁ : weight a + Vmn.α i = weight b)
    (h₂ : weight b - Vmn.α i = weight a) (h₃ : weight a - Vmn.α i = weight b')
    (h₄ : weight b' + Vmn.α i = weight a) :
    (VV k n m).map₂ (TwoKM.ρInv i h₁ h₂ h₃ h₄) =
      ((VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).hom ≫
        (G k n m).ρInv i h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
          ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((VV k n m).mapComp (TwoKM.F i a b' h₃) (TwoKM.E i b' a h₄)).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_ρInv (G := G k n m) (k := k) G_isKL i h₁ h₂ h₃ h₄

lemma VV_map₂_ρInvPos (i : Fin n) (mm : ℕ) (hm : mm < (Vmn.pairing (weight a) i).toNat)
    (h₁ : weight a - Vmn.α i = weight b) (h₂ : weight b + Vmn.α i = weight a) :
    (VV k n m).map₂ (TwoKM.ρInvPos i mm hm h₁ h₂) =
      ((VV k n m).mapId a).hom ≫
        (G k n m).ρInvPos i mm hm ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
          ((VV k n m).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_ρInvPos (G := G k n m) (k := k) G_isKL i mm hm h₁ h₂

lemma VV_map₂_ρInvNeg (i : Fin n) (mm : ℕ) (hm : mm < (-Vmn.pairing (weight a) i).toNat)
    (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a) :
    (VV k n m).map₂ (TwoKM.ρInvNeg i mm hm h₁ h₂) =
      ((VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).hom ≫
        (G k n m).ρInvNeg i mm hm h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
          ((VV k n m).mapId a).inv := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_ρInvNeg (G := G k n m) (k := k) G_isKL i mm hm h₁ h₂

lemma VV_map₂_add {f g : a ⟶ b} (η θ : f ⟶ g) :
    (VV k n m).map₂ (η + θ) = (VV k n m).map₂ η + (VV k n m).map₂ θ := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_add (G := G k n m) (k := k) G_isKL η θ

lemma VV_map₂_smul {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    (VV k n m).map₂ (r • η) = r • (VV k n m).map₂ η := by
  unfold VV
  exact TwoKM.KLData.liftB_map₂_smul (G := G k n m) (k := k) G_isKL r η

/-- The values of `𝕍_{m,n}` on 1-morphisms are 1-morphisms of `𝒮Bim_0`: singular Soergel
bimodules between weights in the support, zero bimodules otherwise. -/
lemma VV_map_is1Mor (f : a ⟶ b) :
    SBim0.Is1Mor k m (unop ((VV k n m).obj b)) (unop ((VV k n m).obj a))
      ((VV k n m).map f).unop.obj :=
  ((VV k n m).map f).unop.property

end Values

/-- **Theorem 5.2, first sentence** (`thm:KL-2rep`, paper l. 2104–2105): *the assignments of §5.2
define a 2-functor `𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0`.*  There is a pseudofunctor
`𝒜_{n+1} ⥤ᵖ 𝒮Bim_0 = (SBimZero k m)ᵒᵖ`, `k`-linear on 2-morphisms, whose values on the objects,
the generating 1-morphisms `E_i 1_λ`, `F_i 1_λ` and the generating 2-morphisms (dot, crossing,
cup, cap and the generators of the inversion relations) are the assignments `G k n m` of §5.2
(up to the structure isomorphisms `mapId`, `mapComp`, which are identities/`eqToIso`s); the
assignments are characterized by `G_x_spec`, `G_τ_spec`, `G_η_spec`, `G_ε_spec`, `Θo_Eo`,
`Θo_Fo` and the inversion relations of `G_isKL`. -/
theorem theorem_5_2_twoFunctor :
      (∀ a, (VV k n m).obj a = (G k n m).X (weight a)) ∧
      (∀ (i : Fin n) (a b) (h : weight a + Vmn.α i = weight b),
        (VV k n m).map (TwoKM.E i a b h) = (G k n m).E i (weight a) (weight b) h) ∧
      (∀ (i : Fin n) (a b) (h : weight a - Vmn.α i = weight b),
        (VV k n m).map (TwoKM.F i a b h) =
          (G k n m).F i (weight a) (weight b) ((sub_eq_add_neg _ _).symm.trans h)) ∧
      (∀ (a : TwoKM k n (Wt n) Vmn.α Vmn.pairing), ((VV k n m).mapId a).hom = 𝟙 _) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h : weight a + Vmn.α i = weight b), (VV k n m).map₂ (TwoKM.x i h) = (G k n m).x i h) ∧
      (∀ (i j : Fin n) (a b b' c : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α j = weight b) (h₂ : weight b + Vmn.α i = weight c)
        (h₃ : weight a + Vmn.α i = weight b') (h₄ : weight b' + Vmn.α j = weight c),
        (VV k n m).map₂ (TwoKM.τ i j h₁ h₂ h₃ h₄) =
          ((VV k n m).mapComp (TwoKM.E j a b h₁) (TwoKM.E i b c h₂)).hom ≫
            (G k n m).τ i j h₁ h₂ h₃ h₄ ≫ ((VV k n m).mapComp (TwoKM.E i a b' h₃) (TwoKM.E j b' c h₄)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a),
        (VV k n m).map₂ (TwoKM.η i h₁ h₂) = ((VV k n m).mapId a).hom ≫
          (G k n m).η i h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
            ((VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a - Vmn.α i = weight b) (h₂ : weight b + Vmn.α i = weight a),
        (VV k n m).map₂ (TwoKM.ε i h₁ h₂) = ((VV k n m).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).hom ≫
          (G k n m).ε i ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫ ((VV k n m).mapId a).inv) ∧
      (∀ (i j : Fin n) (hij : i ≠ j) (a b b' c : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α j = weight b) (h₂ : weight b - Vmn.α i = weight c)
        (h₃ : weight a - Vmn.α i = weight b') (h₄ : weight b' + Vmn.α j = weight c),
        (VV k n m).map₂ (TwoKM.σInv i j hij h₁ h₂ h₃ h₄) =
          ((VV k n m).mapComp (TwoKM.E j a b h₁) (TwoKM.F i b c h₂)).hom ≫
          (G k n m).σInv i j hij h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫
              ((VV k n m).mapComp (TwoKM.F i a b' h₃) (TwoKM.E j b' c h₄)).inv) ∧
      (∀ (i : Fin n) (a b b' : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a)
        (h₃ : weight a - Vmn.α i = weight b') (h₄ : weight b' + Vmn.α i = weight a),
        (VV k n m).map₂ (TwoKM.ρInv i h₁ h₂ h₃ h₄) =
          ((VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).hom ≫
          (G k n m).ρInv i h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫
              ((VV k n m).mapComp (TwoKM.F i a b' h₃) (TwoKM.E i b' a h₄)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (mm : ℕ)
        (hm : mm < (Vmn.pairing (weight a) i).toNat)
        (h₁ : weight a - Vmn.α i = weight b) (h₂ : weight b + Vmn.α i = weight a),
        (VV k n m).map₂ (TwoKM.ρInvPos i mm hm h₁ h₂) = ((VV k n m).mapId a).hom ≫
          (G k n m).ρInvPos i mm hm ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
            ((VV k n m).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (mm : ℕ)
        (hm : mm < (-Vmn.pairing (weight a) i).toNat)
        (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a),
        (VV k n m).map₂ (TwoKM.ρInvNeg i mm hm h₁ h₂) =
          ((VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).hom ≫
          (G k n m).ρInvNeg i mm hm h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫ ((VV k n m).mapId a).inv) ∧
      (∀ (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (f g : a ⟶ b) (η θ : f ⟶ g),
        (VV k n m).map₂ (η + θ) = (VV k n m).map₂ η + (VV k n m).map₂ θ) ∧
      (∀ (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (f g : a ⟶ b) (r : k) (η : f ⟶ g),
        (VV k n m).map₂ (r • η) = r • (VV k n m).map₂ η) :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl,
    fun _ _ _ _ => rfl,
    fun i j _ _ _ _ h₁ h₂ h₃ h₄ => VV_map₂_τ i j h₁ h₂ h₃ h₄,
    fun i _ _ h₁ h₂ => VV_map₂_η i h₁ h₂,
    fun i _ _ h₁ h₂ => VV_map₂_ε i h₁ h₂,
    fun i j hij _ _ _ _ h₁ h₂ h₃ h₄ => VV_map₂_σInv i j hij h₁ h₂ h₃ h₄,
    fun i _ _ _ h₁ h₂ h₃ h₄ => VV_map₂_ρInv i h₁ h₂ h₃ h₄,
    fun i _ _ mm hm h₁ h₂ => VV_map₂_ρInvPos i mm hm h₁ h₂,
    fun i _ _ mm hm h₁ h₂ => VV_map₂_ρInvNeg i mm hm h₁ h₂,
    fun _ _ _ _ η θ => VV_map₂_add η θ,
    fun _ _ _ _ r η => VV_map₂_smul r η⟩

end Thm52

end CatSW
