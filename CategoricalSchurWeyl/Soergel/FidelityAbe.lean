/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.FidelityOrdinary
public import CategoricalSchurWeyl.Decat.Thm77Final

/-!
# Abe's hypothesis for the ordinary category of Soergel bimodules

The only external hypothesis of §7 (Lemma 7.4 `thm:Abe`, Theorem 7.5 `thm:decatV`,
Theorem 7.7 `decategorification`) is `Vmn.AbeFull k m` (`Decat/Thm73.lean`), stated for
`[𝓑_m] = K0 (Deg0 (Bcat k m))`, `Bcat k m = ^∅𝓑^∅`.  Abe's theorems (paper l. 3432–3445,
[AbeBim], [AbeOneSided]) are about the *ordinary* category of Soergel bimodules.  The two categories
coincide over a field (`isSoergel_eq_Pℬ`, `Soergel/ClassicalMain.lean`); this file states the
hypothesis literally for the ordinary category and proves the equivalence of the two forms:

* graded structure on `SoergelCat k m` for the `K0` layer (`HomGrading.HasShift`,
  `MonoidalPreadditive`), so that `KSoergel k m := K0 (Deg0 (SoergelCat k m))` is an `𝒜`-algebra
  (`v^t [B] = [B{t}]`, `[B][B'] = [B ⊗ B']`);
* the objects `R ⊗_{R^J} R` and `B_s = R ⊗_{R^s} R` of the ordinary category (`RJROrd`, `BsOrd`;
  they are ordinary Soergel bimodules: `isSoergel_RJR`);
* **`AbeDataOrdinary k m` / `AbeFullOrdinary k m`**: an `𝒜`-algebra isomorphism
  `ch : [SoergelCat_m] ≃ H` with `ch [B_s{1}] = \underline H_s` and
  `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J`;
* `KSoergelEquivKB : KSoergel k m ≃ₐ[𝒜] KB k m` (induced by the identity-on-bimodules isomorphism
  of categories `SoergelCat ≅ Bcat`), and **`abeFullOrdinary_iff : AbeFullOrdinary k m ↔ AbeFull k m`**;
* Lemma 7.4, Theorem 7.5, Theorem 7.7 with `AbeFullOrdinary` as their only hypothesis
  (`lemma_7_4_ordinaryHyp`, `theorem_7_5_ordinaryHyp`, `theorem_7_7_ordinaryHyp`);
* `theorem_7_7_algebraStructure`: the `𝒜`-algebra structure of `[End^gr_𝒜(𝒱_{m,n})]` used in
  Theorem 7.7 is the paper's: `v^t [G] = [G{t}]`, `G{t}` the functor `G` with values shifted by
  `t` (paper §7.1: "We shift functors by shifting their values").
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory GrBimod HomGrading LaurentPolynomial

universe u

variable {k : Type u} [Field k] {m : ℕ}

/-! ### Graded structure on `SoergelCat` -/

/-- Grading shifts in `SoergelCat` (`B{t}`, `(B{t})_j = B_{j+t}`). -/
noncomputable instance : HomGrading.HasShift (SoergelCat k m) where
  shift B t := ⟨B.obj.shift t, B.property.shift t⟩
  shiftIso B t := ObjectProperty.isoMk _ (B.obj.shiftIso t)
  isDeg_shiftIso B t := B.obj.shiftIso_hom_isHomogeneous t

/-- `SoergelCat` is monoidal preadditive (the tensor product of bimodules is biadditive). -/
instance : MonoidalPreadditive (SoergelCat k m) where
  whiskerLeft_zero := ObjectProperty.hom_ext _ (Vmn.grAlg_whiskerLeft_zero _ _ _)
  zero_whiskerRight := ObjectProperty.hom_ext _ (Vmn.grAlg_zero_whiskerRight _ _ _)
  whiskerLeft_add f g := ObjectProperty.hom_ext _
    (PreadditiveBicategory.whiskerLeft_add (𝔖 := GrAlg k) _ f.hom g.hom)
  add_whiskerRight f g := ObjectProperty.hom_ext _
    (PreadditiveBicategory.add_whiskerRight (𝔖 := GrAlg k) f.hom g.hom _)

variable (k m) in
/-- `[SoergelCat_m] = K_0^{split}(SoergelCat_m^{gr})`, an `𝒜`-algebra. -/
abbrev KSoergel := K0 (Deg0 (SoergelCat k m))

noncomputable example : Algebra (LaurentPolynomial ℤ) (KSoergel k m) := inferInstance

/-! ### The objects `R ⊗_{R^J} R` and `B_s` of the ordinary category -/

/-- `R ⊗_{R^J} R` is an ordinary Soergel bimodule (`k` a field). -/
theorem isSoergel_RJR (J : Set (Fin (m - 1))) : IsSoergel k m (Vmn.RJR k m J).obj :=
  (isSoergel_iff_isSingSoergel _).2 (Vmn.RJR k m J).property

variable (k m) in
/-- The Soergel bimodule `R ⊗_{R^J} R` as an object of the ordinary category. -/
noncomputable def RJROrd (J : Set (Fin (m - 1))) : SoergelCat k m :=
  ⟨(Vmn.RJR k m J).obj, isSoergel_RJR J⟩

variable (k m) in
/-- The Bott–Samelson bimodule `B_s = R ⊗_{R^s} R` as an object of the ordinary category. -/
noncomputable abbrev BsOrd (j : Fin (m - 1)) : SoergelCat k m := RJROrd k m {j}

/-! ### Abe's hypothesis, ordinary form -/

namespace Vmn

variable (k m) in
/-- **EXTERNAL** — Abe's theorems for the *ordinary* category of Soergel bimodules
([AbeBim, Remark 2.3, Proposition 4.2 and Theorem 4.3] and eq. (7.1) [AbeOneSided, Proposition
2.16]; paper l. 3432–3445): an isomorphism of `𝒜`-algebras `ch : [SoergelCat_m] ≃ H` with
* `ch [B_s{1}] = \underline H_s = H_s + v` for every simple reflection `s`, and
* `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` for every `J ⊆ S`. -/
structure AbeDataOrdinary where
  /-- the character map `ch : [SoergelCat_m] ≃ H` -/
  ch : KSoergel k m ≃ₐ[LA] HA m
  ch_Bs : ∀ j : Fin (m - 1),
    ch (K0.mkGr (HomGrading.HasShift.shift (BsOrd k m j) 1)) = (SW.Hecke.Hbar j : HA m)
  ch_RJR : ∀ J : Set (Fin (m - 1)),
    ch (K0.mkGr (RJROrd k m J)) = (T (-lenJ J) : LA) • (SW.HJ SW.vT J : HA m)

variable (k m) in
/-- **EXTERNAL** — (Abe) for the ordinary category of Soergel bimodules, as a proposition. -/
def AbeFullOrdinary : Prop := Nonempty (AbeDataOrdinary k m)

/-! ### `[SoergelCat_m] ≅ [𝓑_m]` -/

instance : (bcatToSoergelOf (classicalRJR (k := k) (m := m))).Additive where
  map_add := rfl

variable (k m) in
/-- `[SoergelCat_m] → [𝓑_m]`, induced by the inclusion (identity on bimodules). -/
noncomputable def KSoergelToKB : KSoergel k m →ₗ[LA] KB k m :=
  K0.mapGrₗ (soergelToBcat k m) (fun _ _ h => h)

variable (k m) in
/-- `[𝓑_m] → [SoergelCat_m]`, induced by the inverse inclusion. -/
noncomputable def KBToKSoergel : KB k m →ₗ[LA] KSoergel k m :=
  K0.mapGrₗ (bcatToSoergelOf (classicalRJR (k := k) (m := m))) (fun _ _ h => h)

@[simp] lemma KSoergelToKB_mkGr (B : SoergelCat k m) :
    KSoergelToKB k m (K0.mkGr B) = K0.mkGr ((soergelToBcat k m).obj B) :=
  K0.mapGrₗ_mkGr _ _ _

@[simp] lemma KBToKSoergel_mkGr (B : Bcat k m) :
    KBToKSoergel k m (K0.mkGr B) =
      K0.mkGr ((bcatToSoergelOf (classicalRJR (k := k) (m := m))).obj B) :=
  K0.mapGrₗ_mkGr _ _ _

variable (k m) in
/-- **`[SoergelCat_m] ≃ₐ[𝒜] [𝓑_m]`**, induced by the isomorphism of categories
`SoergelCat ≅ Bcat` (identity on bimodules): `[B] ↦ [B]`. -/
noncomputable def KSoergelEquivKB : KSoergel k m ≃ₐ[LA] KB k m :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (KSoergelToKB k m) (KBToKSoergel k m)
      (LinearMap.ext fun x => by
        induction x using K0.induction_on_gr with
        | zero => simp
        | neg x h => simp only [map_neg] at h ⊢; rw [h]
        | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
        | mk B => simp only [LinearMap.coe_comp, Function.comp_apply, KBToKSoergel_mkGr,
            KSoergelToKB_mkGr, LinearMap.id_coe, id_eq]; rfl)
      (LinearMap.ext fun x => by
        induction x using K0.induction_on_gr with
        | zero => simp
        | neg x h => simp only [map_neg] at h ⊢; rw [h]
        | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
        | mk B => simp only [LinearMap.coe_comp, Function.comp_apply, KSoergelToKB_mkGr,
            KBToKSoergel_mkGr, LinearMap.id_coe, id_eq]; rfl))
    (by
      change KSoergelToKB k m (K0.mkGr (𝟙_ (SoergelCat k m))) = K0.mkGr (𝟙_ (Bcat k m))
      rw [KSoergelToKB_mkGr]; rfl)
    (fun x y => by
      change KSoergelToKB k m (x * y) = KSoergelToKB k m x * KSoergelToKB k m y
      induction x using K0.induction_on_gr with
      | zero => simp
      | neg x h => simp only [neg_mul, map_neg, h]
      | add x x' h h' => simp only [add_mul, map_add, h, h']
      | mk X =>
        induction y using K0.induction_on_gr with
        | zero => simp
        | neg y h => simp only [mul_neg, map_neg, h]
        | add y y' h h' => simp only [mul_add, map_add, h, h']
        | mk Y =>
          rw [K0.mkGr_mul_mkGr, KSoergelToKB_mkGr, KSoergelToKB_mkGr, KSoergelToKB_mkGr,
            K0.mkGr_mul_mkGr]
          rfl)

@[simp] lemma KSoergelEquivKB_mkGr (B : SoergelCat k m) :
    KSoergelEquivKB k m (K0.mkGr B) = K0.mkGr ((soergelToBcat k m).obj B) :=
  KSoergelToKB_mkGr B

/-- **Abe's hypothesis for the ordinary category of Soergel bimodules is equivalent to the
hypothesis `AbeFull k m` used in §7** (`k` a field). -/
theorem abeFullOrdinary_iff : AbeFullOrdinary k m ↔ AbeFull k m := by
  constructor
  · rintro ⟨d⟩
    refine ⟨⟨(KSoergelEquivKB k m).symm.trans d.ch, fun j => ?_, fun J => ?_⟩⟩
    · rw [AlgEquiv.trans_apply, ← d.ch_Bs j]
      congr 1
    · rw [AlgEquiv.trans_apply, ← d.ch_RJR J]
      congr 1
  · rintro ⟨d⟩
    refine ⟨⟨(KSoergelEquivKB k m).trans d.ch, fun j => ?_, fun J => ?_⟩⟩
    · rw [AlgEquiv.trans_apply, KSoergelEquivKB_mkGr, ← d.ch_Bs j]; rfl
    · rw [AlgEquiv.trans_apply, KSoergelEquivKB_mkGr, ← d.ch_RJR J]; rfl

/-! ### Lemma 7.4, Theorem 7.5, Theorem 7.7 with the ordinary form of (Abe) -/

variable (k m)

/-- **Lemma 7.4** (`thm:Abe`), with Abe's hypothesis for the ordinary category of Soergel
bimodules (`AbeFullOrdinary`) as only hypothesis (same conclusion as `Vmn.lemma_7_4`). -/
theorem lemma_7_4_ordinaryHyp (hA : AbeFullOrdinary k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ J : Set (Fin (m - 1)), ∃ chJ : KSing k m J ≃ₗ[LA] SW.rightIdeal SW.vT J,
        (∀ M : SBim k m J ∅, ∃ hM : IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj),
          (chJ (K0.mkGr M) : HA m) =
            (T (lenJ J) : LA) • ch (K0.mkGr (⟨_, hM⟩ : Bcat k m))) ∧
        (∀ (b : KB k m) (x : KSing k m J),
          (chJ (K0.rightActSing J b x) : HA m) = (chJ x : HA m) * ch b) ∧
        (chJ (classRsing J) : HA m) = SW.HJ SW.vT J :=
  lemma_7_4 k m (abeFullOrdinary_iff.1 hA)

/-- **Theorem 7.5** (`thm:decatV`), with `AbeFullOrdinary` as only hypothesis (same conclusion
as `Vmn.theorem_7_5`). -/
theorem theorem_7_5_ordinaryHyp (hA : AbeFullOrdinary k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ (n : ℕ) (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i),
        ∃ Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m,
          IsPsi τ ch Ψ ∧
          (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp τ ch Ψ' → Ψ' = Ψ) ∧
          ∀ μ : WeakComp n m,
            ∃ e : KSing k m (WeakComp.L μ) ≃ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1,
              ∀ x, (e x : SW.Tensor LA n m) = Ψ (K0.wtIncl μ x) :=
  theorem_7_5 k m (abeFullOrdinary_iff.1 hA)

/-- **Theorem 7.7** (`decategorification`), with `AbeFullOrdinary` as only hypothesis (same
conclusion as `Vmn.theorem_7_7`). -/
theorem theorem_7_7_ordinaryHyp (n : ℕ) (hA : AbeFullOrdinary k m) :
    ∃ (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m)
      (hΨ : IsPsi (τKL k n m) ch Ψ),
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp (τKL k n m) ch Ψ' → Ψ' = Ψ) ∧
      (∀ B : Bcat k m, FH (τKL k n m) ch (MulOpposite.op (ch (K0.mkGr B))) =
        MulOpposite.op (K0.mk ((Φgr (τKL k n m)).obj ⟨B⟩))) ∧
      (∀ (a : EndGrK (τKL k n m)) (y : SW.Tensor LA n m),
        (alphaAlg hΨ a : Module.End LA (SW.Tensor LA n m)) y = Ψ (K0.act a.unop (Ψ.symm y))) ∧
      (alphaAlg hΨ).comp (FH (τKL k n m) ch) = SW.rhoU (n := n) SW.vT ∧
      (1 ≤ n → 1 ≤ m → m ≤ n + 1 →
        ∃ (eF : (HA m)ᵐᵒᵖ ≃ₐ[LA] EndGrK (τKL k n m))
          (eα : EndGrK (τKL k n m) ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m)
          (eρ : (HA m)ᵐᵒᵖ ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m),
          (eF : (HA m)ᵐᵒᵖ →ₐ[LA] EndGrK (τKL k n m)) = FH (τKL k n m) ch ∧
          (eα : EndGrK (τKL k n m) →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = alphaAlg hΨ ∧
          (eρ : (HA m)ᵐᵒᵖ →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = SW.rhoU SW.vT) :=
  theorem_7_7 k m n (abeFullOrdinary_iff.1 hA)

/-! ### The `𝒜`-algebra structure of `[End^gr_𝒜(𝒱_{m,n})]` (Theorem 7.7) -/

variable {k m} in
/-- **The `𝒜`-algebra structure on `EndGrK τ = [End^gr_{𝒜_{n+1}}(𝒱_{m,n})]` used in
Theorem 7.7 is the paper's** (§7.1, "We shift functors by shifting their values"): for every
graded strongly equivariant functor `G` and `t ∈ ℤ`,
1. `v^t · [G] = [G{t}]` in `EndGrK τ`, where `G{t} = G ⊗ SVgr τ t` is the shift of `G` in
   `End^gr` (Mathlib's `shiftFunctor`, `TheoremGradedShift2.lean`);
2. the underlying functor of `G{t}` is `M ↦ G(M){t}`, the values of `G` shifted by `t`
   (`(M{t})_j = M_{j+t}`). -/
theorem theorem_7_7_algebraStructure {n : ℕ}
    (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)
    (t : ℤ) (G : EndGr (D τ)) :
    (T t : LA) • (MulOpposite.op (K0.mk G) : EndGrK τ) =
        MulOpposite.op (K0.mk ((CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G)) ∧
      (CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G = G ⊗ SVgr τ t ∧
      ∀ M : Vcat k n m,
        ((((CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G).obj.obj.G.obj M).obj) =
          (G.obj.obj.G.obj M).obj.shift t :=
  ⟨EndGrK_T_smul τ t G, rfl, fun _ => rfl⟩

end Vmn

end CatSW
