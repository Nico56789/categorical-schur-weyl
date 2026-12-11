/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.MainTheorems
public import CategoricalSchurWeyl.Soergel.TheoremGradedShift
public import CategoricalSchurWeyl.TwoRep.Integrable
public import CategoricalSchurWeyl.TwoRep.Linear
public import CategoricalSchurWeyl.Decat.Concrete

/-!
# The main theorems, complete versions

This file strengthens the statements of `MainTheorems.lean` so that they say everything the paper
says.

* `theorem_5_2_full` — **Theorem 5.2**, full statement: the Khovanov–Lauda datum `DKL` is an
  *integrable* 2-representation of `𝒜_{n+1}` in the sense of the *complete* Definition 4.2
  (`KMData.IsIntegrableTwoRep`): besides `theorem_5_2` ((R2) weight conditions, (R3), (R4)) it
  contains (R1) `𝒱 = ⨁_λ 𝒱_λ` (orthogonality `D_horth` and the biproduct decomposition
  `D_wtDecomposable`), biadjointness `F_i ⊣ E_i` (`adj2Fun`), and local nilpotency of `E_i`,
  `F_i`, deduced as in the paper from the finiteness of the support (`Supp_finite`, `D_hzero`).
* `Φ_linear` — `F = Φ τ : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is `k`-linear (for `StrEquivEnd` with its
  `k`-linear structure of `TwoRep/Linear.lean`); additivity is `Vmn.Φ_additive`
  (`Decat/Concrete.lean`).
* `theoremA_linear` — **Theorem A** as "a `k`-linear monoidal equivalence".
* `Φgr_additive'`, `Φgr_linear'`, `theorem_7_2_linear` — the same for the graded functor
  `Φgr τ : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` (degrees of morphisms of `𝒱_{m,n}` and `𝓑` are closed
  under negation and scalars, `Decat/Concrete.lean`, so both graded categories are `k`-linear).
* `theorem_7_2_shift` — **Theorem 7.2**, commutation with shifts, for `τKL`.
-/

@[expose] public section

namespace CatSW

namespace Vmn

open CategoryTheory Bicategory Limits

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

section General

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- (R1), orthogonality: no nonzero morphisms between objects of `𝒱_{m,n}` of different
weights. -/
theorem D_wtOrthogonal : (D τ).WtOrthogonal := D_horth τ

/-- (R1), decomposition: every object of `𝒱_{m,n}` is a finite direct sum (biproduct) of objects of
single weights; the summands are indexed by the weak compositions `μ`, with weights
`ofComp μ`. -/
theorem D_wtDecomposable : (D τ).WtDecomposable := by
  intro M
  let Z : WeakComp n m → GrBimod (AA k n m) (RR k m) := fun μ =>
    GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) μ (GrBimod.piece M.obj μ)
  let Nc : WeakComp n m → Vcat k n m := fun μ => ⟨Z μ, (M.property.inflate_piece μ).1⟩
  refine ⟨WeakComp n m, inferInstance, Nc, fun μ => ofComp μ,
    fun μ => ObjectProperty.homMk ((GrBimod.pieceIso M.obj).hom ≫ GrBimod.directSumπ Z μ),
    fun μ => ObjectProperty.homMk (GrBimod.directSumι Z μ ≫ (GrBimod.pieceIso M.obj).inv),
    fun μ => (M.property.inflate_piece μ).2, fun μ => ?_, fun μ μ' h => ?_, ?_⟩
  · apply (PV k n m).ι.map_injective
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, Category.assoc, ObjectProperty.FullSubcategory.id_hom,
      Iso.inv_hom_id_assoc]
    exact GrBimod.directSum_ι_π_self Z μ
  · apply (PV k n m).ι.map_injective
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, Category.assoc, Iso.inv_hom_id_assoc,
      GrBimod.directSum_ι_π_ne Z h]
    rfl
  · apply (PV k n m).ι.map_injective
    rw [Functor.map_sum]
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, Category.assoc, ObjectProperty.FullSubcategory.id_hom]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [GrBimod.directSum_total, Category.comp_id, Iso.hom_inv_id]

/-- Integrability: `E_i` and `F_i` are locally nilpotent on `𝒱_{m,n}`, because only finitely many
weights carry nonzero objects (paper, proof of Theorem 5.2). -/
theorem D_locallyNilpotent : (D τ).LocallyNilpotent :=
  KMData.locallyNilpotent_of_finite_support (D τ) α (D_hE τ) (D_hF τ) (D_wtDecomposable τ)
    (Supp n m) Supp_finite (D_hzero τ) ht (fun i => by simp)

/-- (R2), biadjointness: `F_i ⊣ E_i` on `𝒱_{m,n}`. -/
theorem D_biadj (i : Fin n) : Nonempty ((D τ).F i ⊣ (D τ).E i) := ⟨adj2Fun τ i⟩

/-- `F = Φ τ : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is `k`-linear. -/
instance Φ_linear : (Φ τ).Linear k where
  map_smul {B B'} f c := by
    ext1; ext M
    simp only [Φ_map_nat_app_hom, StrEquivEnd.smul_nat_app,
      ObjectProperty.FullSubcategory.smul_hom', LinearBicategory.whiskerLeft_smul]
    rfl

/-- The graded functor `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is additive. -/
instance Φgr_additive' : (Φgr τ).Additive := Φgr_additive (Φ τ) (Φ_gradedFunctorHyp τ)

/-- The graded functor `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is `k`-linear. -/
instance Φgr_linear' : (Φgr τ).Linear k := Φgr_linear (Φ τ) (Φ_gradedFunctorHyp τ)

end General

variable (k n m)

/-- **Theorem 5.2, complete statement.**  The Khovanov–Lauda datum on `𝒱_{m,n}` is an
*integrable* 2-representation of `𝒜_{n+1}` in the sense of the complete Definition 4.2:
(R1) `𝒱 = ⨁_λ 𝒱_λ`, (R2) biadjoint `E_i`, `F_i` with the weight conditions, (R3), (R4), and
`E_i`, `F_i` locally nilpotent. -/
theorem theorem_5_2_full : (DKL k n m).IsIntegrableTwoRep α pairing where
  toIsTwoRep := theorem_5_2 k n m
  wt_orth := D_wtOrthogonal _
  wt_decomp := D_wtDecomposable _
  biadj := D_biadj _
  locallyNilpotent := D_locallyNilpotent _

/-- `F = ΦKL : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is additive. -/
instance ΦKL_additive : (ΦKL k n m).Additive := Φ_additive _

/-- `F = ΦKL : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is `k`-linear. -/
instance ΦKL_linear : (ΦKL k n m).Linear k := Φ_linear _

variable {k n m}

/-- **Theorem A**: if `n ≥ 1` and `1 ≤ m ≤ n + 1`, then `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is a
`k`-linear monoidal equivalence: it is additive, `k`-linear, monoidal (the instance
`(ΦKL k n m).Monoidal`, Proposition 6.4) and an equivalence of categories. -/
theorem theoremA_linear (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦKL k n m).Additive ∧ (ΦKL k n m).Linear k ∧ Nonempty (ΦKL k n m).Monoidal ∧
      (ΦKL k n m).IsEquivalence :=
  ⟨inferInstance, inferInstance, ⟨inferInstance⟩, theoremA hm hmn hn⟩

/-- **Theorem A**: the functor of the monoidal equivalence `theoremAEquivalence` is `k`-linear. -/
theorem theoremAEquivalence_functor_linear (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAEquivalence (k := k) hm hmn hn).functor.Additive ∧
      (theoremAEquivalence (k := k) hm hmn hn).functor.Linear k :=
  ⟨(inferInstance : (ΦKL k n m).Additive), (inferInstance : (ΦKL k n m).Linear k)⟩

/-- **Theorem 7.2**: if `n ≥ 1` and `1 ≤ m ≤ n + 1`, then the graded functor
`F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is a `k`-linear monoidal equivalence (both categories carry
their `k`-linear structures of `TwoRep/Linear.lean`). -/
theorem theorem_7_2_linear (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (Φgr (τKL k n m)).Additive ∧ (Φgr (τKL k n m)).Linear k ∧
      Nonempty (Φgr (τKL k n m)).Monoidal ∧ (Φgr (τKL k n m)).IsEquivalence :=
  ⟨inferInstance, inferInstance, ⟨inferInstance⟩, theorem_7_2 hm hmn hn⟩

open MonoidalCategory in
/-- **Theorem 7.2, "commuting with shifts"**, for the Khovanov–Lauda datum:
`F(B{t}) ≅ F(B){t}` in `End^gr_𝒜(𝒱_{m,n})^rev`, where `F(B){t} = F(B) ⊗ SVgr t` is `F(B)` with
values shifted by `t` (alias of `Φgr_shiftIso`). -/
noncomputable def theorem_7_2_shift (B : Bcat k m) (t : ℤ) :
    (Φgr (τKL k n m)).obj ⟨Bshift B t⟩ ≅ (Φgr (τKL k n m)).obj ⟨B⟩ ⊗ SVgr (τKL k n m) t :=
  Φgr_shiftIso (τKL k n m) B t

end Vmn

end CatSW
