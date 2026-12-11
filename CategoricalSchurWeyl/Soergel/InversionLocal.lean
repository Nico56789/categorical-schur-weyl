/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLDatum

/-!
# The local mixed crossings `σ_ij` (paper, Definition 4.2 (R4), §5.2)

For weak compositions `ν`, `ρ = ν + α_j`, `μ = ν + α_i`, `μ' = μ + α_j = ρ + α_i` (a square of
steps `s1 : ν →_j ρ`, `s2 : ρ →_i μ'`, `s3 : ν →_i μ`, `s4 : μ →_j μ'`) and a bimodule
`P : R^{L(μ)} ⟶ C`, the local mixed crossing is

`sigmaLoc s1 s2 s3 s4 P : E_j(ν) ⊗ (F_i(μ) ⊗ P) ⟶ F_i(μ') ⊗ (E_j(μ) ⊗ P)`,

`σ_ij := F_i E_j ε_i ∘ F_i τ_ij F_i ∘ η_i E_j F_i` (with the paper's grading shifts).  On weight
pieces, the mixed crossing `σ_ij` of `DKL` is `sigmaLoc` (see `Inversion*.lean`).

This file contains:

* `genSigma` : the composite `η ∘ τ ∘ ε` in an arbitrary configuration of 1-morphisms of
  `GrAlg k`, and its two "dot sliding" relations `genSigma_dot_left` / `genSigma_dot_right`,
  which follow formally from the dot-crossing relations and the compatibility of dots with cups
  and caps (the correction term is `genSigma` with the crossing replaced by the defect `Θ` of
  the dot-crossing relation); `genSigma_id` (the case `Θ = 𝟙`);
* the shifted local "downward dot" `fdot` and the compatibilities of dots with the local cup and
  cap;
* `sigmaLoc` and its dot-sliding relations.
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp KLLocal

/-! ### Additivity of whiskering in `GrAlg` -/

section Whisker

variable {k : Type u} [CommRing k] {A B C : GrAlg k}

lemma whiskerLeft_sub₂ (M : A ⟶ B) {N N' : B ⟶ C} (f g : N ⟶ N') :
    M ◁ (f - g) = M ◁ f - M ◁ g :=
  GrBimod.tensorHom_sub_right (𝟙 M) f g

lemma sub_whiskerRight₂ {M M' : A ⟶ B} (f g : M ⟶ M') (N : B ⟶ C) :
    (f - g) ▷ N = f ▷ N - g ▷ N :=
  GrBimod.tensorHom_sub_left f g (𝟙 N)

lemma whiskerLeft_zero₂ (M : A ⟶ B) {N N' : B ⟶ C} : M ◁ (0 : N ⟶ N') = 0 :=
  GrBimod.tensorHom_zero_right (𝟙 M)

lemma zero_whiskerRight₂ {M M' : A ⟶ B} (N : B ⟶ C) : (0 : M ⟶ M') ▷ N = 0 :=
  GrBimod.tensorHom_zero_left (𝟙 N)

end Whisker

/-! ### The mixed crossing in a general configuration -/

section Generic

variable {k : Type u} [CommRing k] {Aρ Aν Aμ Aμ' C : GrAlg k}
  {F' : Aρ ⟶ Aμ'} {Eiρ : Aμ' ⟶ Aρ} {Ejν : Aρ ⟶ Aν} {Fiμ : Aν ⟶ Aμ} {Ejμ : Aμ' ⟶ Aμ}
  {Eiν : Aμ ⟶ Aν}

/-- The composite `F E ε ∘ F τ F ∘ η E F : E' ⊗ (F ⊗ P) ⟶ F' ⊗ (E'' ⊗ P)` for a cup
`η : 𝟙 ⟶ F' ⊗ E`, a "crossing" `τ : E ⊗ E' ⟶ E'' ⊗ E'''` and a cap `ε : E''' ⊗ F ⟶ 𝟙`. -/
noncomputable def genSigma (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cross : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) : Ejν ≫ (Fiμ ≫ P) ⟶ F' ≫ (Ejμ ≫ P) :=
  (λ_ _).inv ≫ cup ▷ _ ≫ (α_ _ _ _).hom ≫
    F' ◁ ((α_ _ _ _).inv ≫ cross ▷ (Fiμ ≫ P) ≫ (α_ _ _ _).hom) ≫
    F' ◁ (Ejμ ◁ ((α_ _ _ _).inv ≫ cap ▷ P ≫ (λ_ P).hom))

lemma genSigma_sub (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (c1 c2 : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) :
    genSigma cup (c1 - c2) cap P = genSigma cup c1 cap P - genSigma cup c2 cap P := by
  simp only [genSigma, sub_whiskerRight₂, Preadditive.sub_comp, Preadditive.comp_sub,
    whiskerLeft_sub₂]

lemma genSigma_zero (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) :
    genSigma cup (0 : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν) cap P = 0 := by
  simp only [genSigma, zero_whiskerRight₂, Limits.zero_comp, Limits.comp_zero, whiskerLeft_zero₂]

/-- Sliding a dot on the `E'`-strand through the mixed crossing: if
`τ ≫ (dot' ▷ E''') - (E ◁ dot) ≫ τ = Θ`, then
`(dot ▷ (F ⊗ P)) ≫ σ = σ ≫ (F' ◁ (dot' ▷ P)) - σ_Θ`. -/
lemma genSigma_dot_left (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cross Θ : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) (dot1 : Ejν ⟶ Ejν) (dot4 : Ejμ ⟶ Ejμ)
    (h : cross ≫ dot4 ▷ Eiν - Eiρ ◁ dot1 ≫ cross = Θ) :
    dot1 ▷ (Fiμ ≫ P) ≫ genSigma cup cross cap P =
      genSigma cup cross cap P ≫ F' ◁ (dot4 ▷ P) - genSigma cup Θ cap P := by
  have h' : Eiρ ◁ dot1 ≫ cross = cross ≫ dot4 ▷ Eiν - Θ := by rw [← h]; abel
  have key : genSigma cup (cross ≫ dot4 ▷ Eiν) cap P =
      genSigma cup cross cap P ≫ F' ◁ (dot4 ▷ P) := by
    simp only [genSigma, Category.assoc, ← Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    congr 5
    rw [associator_naturality_left_assoc, ← whisker_exchange]
  rw [← key, ← genSigma_sub, ← h']
  simp only [genSigma]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← Bicategory.comp_whiskerRight_assoc]

lemma genSigma_eq (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cross : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) :
    genSigma cup cross cap P = (λ_ _).inv ≫ cup ▷ _ ≫ (α_ _ _ _).hom ≫
      F' ◁ ((α_ _ _ _).inv ≫ cross ▷ (Fiμ ≫ P) ≫ (α_ _ _ _).hom ≫
        Ejμ ◁ ((α_ _ _ _).inv ≫ cap ▷ P ≫ (λ_ P).hom)) := by
  simp only [genSigma, Bicategory.whiskerLeft_comp, Category.assoc]

/-- Sliding a dot on the `F`-strand through the mixed crossing: if the dots `dotF`, `dot3` are
compatible with the cap, `dotF'`, `dot2` with the cup, and
`(dot2 ▷ E') ≫ τ - τ ≫ (E'' ◁ dot3) = Θ`, then
`(E' ◁ (dotF ▷ P)) ≫ σ = σ ≫ (dotF' ▷ (E'' ⊗ P)) - σ_Θ`. -/
lemma genSigma_dot_right (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cross Θ : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) (dotF : Fiμ ⟶ Fiμ) (dotF' : F' ⟶ F')
    (dot2 : Eiρ ⟶ Eiρ) (dot3 : Eiν ⟶ Eiν)
    (hcap : Eiν ◁ dotF ≫ cap = dot3 ▷ Fiμ ≫ cap)
    (hcup : cup ≫ F' ◁ dot2 = cup ≫ dotF' ▷ Eiρ)
    (h : dot2 ▷ Ejν ≫ cross - cross ≫ Ejμ ◁ dot3 = Θ) :
    Ejν ◁ (dotF ▷ P) ≫ genSigma cup cross cap P =
      genSigma cup cross cap P ≫ dotF' ▷ (Ejμ ≫ P) - genSigma cup Θ cap P := by
  have h' : cross ≫ Ejμ ◁ dot3 = dot2 ▷ Ejν ≫ cross - Θ := by rw [← h]; abel
  have key : genSigma cup (dot2 ▷ Ejν ≫ cross) cap P =
      genSigma cup cross cap P ≫ dotF' ▷ (Ejμ ≫ P) := by
    rw [genSigma_eq, genSigma_eq]
    set Y := (α_ Eiρ Ejν (Fiμ ≫ P)).inv ≫ cross ▷ (Fiμ ≫ P) ≫ (α_ Ejμ Eiν (Fiμ ≫ P)).hom ≫
          Ejμ ◁ ((α_ Eiν Fiμ P).inv ≫ cap ▷ P ≫ (λ_ P).hom) with hY
    have e1 : (α_ Eiρ Ejν (Fiμ ≫ P)).inv ≫ (dot2 ▷ Ejν ≫ cross) ▷ (Fiμ ≫ P) ≫
        (α_ Ejμ Eiν (Fiμ ≫ P)).hom ≫ Ejμ ◁ ((α_ Eiν Fiμ P).inv ≫ cap ▷ P ≫ (λ_ P).hom) =
        dot2 ▷ (Ejν ≫ Fiμ ≫ P) ≫ Y := by
      rw [hY, Bicategory.comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc]
    rw [e1, Bicategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
      ← Bicategory.comp_whiskerRight_assoc, hcup, Bicategory.comp_whiskerRight_assoc,
      associator_naturality_left_assoc, ← whisker_exchange]
    simp only [Category.assoc]
  have key2 : Ejν ◁ (dotF ▷ P) ≫ genSigma cup cross cap P =
      genSigma cup (cross ≫ Ejμ ◁ dot3) cap P := by
    rw [genSigma_eq, genSigma_eq]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← Bicategory.whiskerLeft_comp]
    congr 4
    have e2 : Eiν ◁ (dotF ▷ P) ≫ (α_ Eiν Fiμ P).inv ≫ cap ▷ P ≫ (λ_ P).hom =
        dot3 ▷ (Fiμ ≫ P) ≫ (α_ Eiν Fiμ P).inv ≫ cap ▷ P ≫ (λ_ P).hom := by
      rw [associator_inv_naturality_middle_assoc, ← Bicategory.comp_whiskerRight_assoc, hcap,
        Bicategory.comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← Bicategory.whiskerLeft_comp, e2,
      Bicategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
      Bicategory.comp_whiskerRight, Category.assoc]
  rw [key2, h', genSigma_sub, key]

/-- The correction term for `Θ = 𝟙`: `σ_𝟙 = ε ≫ η` (cap followed by cup). -/
lemma genSigma_id {E : Aμ' ⟶ Aρ} {E' : Aρ ⟶ Aμ} {F : Aμ ⟶ Aρ} {F'' : Aρ ⟶ Aμ'} {C' : GrAlg k}
    (cup : 𝟙 Aρ ⟶ F'' ≫ E) (cap : E' ≫ F ⟶ 𝟙 Aρ) (P : Aρ ⟶ C') :
    genSigma cup (𝟙 (E ≫ E')) cap P =
      ((α_ _ _ _).inv ≫ cap ▷ P ≫ (λ_ P).hom) ≫ ((λ_ P).inv ≫ cup ▷ P ≫ (α_ _ _ _).hom) := by
  rw [genSigma_eq, Bicategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← associator_naturality_right, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

end Generic

/-! ### The local dots, cups and caps -/

section Dots

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : CatSW.StepRel i μ ν)

/-- The "downward dot" on `F_i(ν){ν_i - 1} = Fp k i μ ν`: multiplication by `ξ`. -/
noncomputable def fdot : Fp k i μ ν ⟶ Fp k i μ ν :=
  (GrBimod.shiftIso (CatSW.Bim k ν μ) _).hom ≫ KLLocal.dotF hs ≫
    (GrBimod.shiftIso (CatSW.Bim k ν μ) _).inv

@[simp] lemma fdot_toLin : (fdot (k := k) hs).toLin = (KLLocal.dotF hs).toLin := rfl

variable [IsDomain k]

/-- A dot on `F` under the (unshifted) cap is a dot on `E`. -/
lemma dotF_capLocal : CatSW.Bim k μ ν ◁ dotF hs ≫ capLocal hs =
    dotE hs ▷ CatSW.Bim k ν μ ≫ capLocal hs := by
  apply GrAlg.hom₂_ext_comp
  intro x y
  apply Rinv.ext
  show Rinv.toPoly ((capLocal hs).toLin (GrBimod.tmul x ((dotF hs).toLin y))) =
    Rinv.toPoly ((capLocal hs).toLin (GrBimod.tmul ((dotE hs).toLin x) y))
  rw [coe_capLocal_tmul, coe_capLocal_tmul, val_dotF, val_dotE, mul_left_comm, mul_assoc]

/-- A dot on `E` over the (unshifted) cup is a dot on `F` (`ξ_L Δ = ξ_R Δ`). -/
lemma cupLocal_dotE : cupLocal hs ≫ CatSW.Bim k ν μ ◁ dotE hs =
    cupLocal hs ≫ dotF hs ▷ CatSW.Bim k μ ν := by
  have h1 : ∀ t : GrBimod.tensor (CatSW.Bim k ν μ) (CatSW.Bim k μ ν),
      (CatSW.Bim k ν μ ◁ dotE hs).toLin t = mulR μ ν (X hs.q) hs.X_mem_E t := by
    intro t
    induction t using GrBimod.tensor_induction with
    | tmul x y => rfl
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    | zero => rw [map_zero, map_zero]
  have h2 : ∀ t : GrBimod.tensor (CatSW.Bim k ν μ) (CatSW.Bim k μ ν),
      (dotF hs ▷ CatSW.Bim k μ ν).toLin t = mulL μ ν (X hs.q) hs.X_mem_F t := by
    intro t
    induction t using GrBimod.tensor_induction with
    | tmul x y => rfl
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    | zero => rw [map_zero, map_zero]
  apply GrBimod.hom_ext_apply
  intro p
  change (CatSW.Bim k ν μ ◁ dotE hs).toLin ((cupLocal hs).toLin p) =
    (dotF hs ▷ CatSW.Bim k μ ν).toLin ((cupLocal hs).toLin p)
  rw [cupLocal_apply, h1, h2, lact_eq_mulL, ← mulL_mulR, ← mulL_X_Δ, ← mulL_mul, ← mulL_mul]
  exact congrFun (congrArg DFunLike.coe (mulL_congr (mul_comm _ _) _ _)) _

lemma capShift_toLin_tmul (x : Ep k i μ ν) (y : Fp k i μ ν) :
    (capShift hs).toLin (GrBimod.tmul x y) = (capLocal hs).toLin
      (GrBimod.tmul (M := CatSW.Bim k μ ν) (N := CatSW.Bim k ν μ) x y) := rfl

/-- A dot on `F` under the cap is a dot on `E` (the counit depends only on the product). -/
lemma fdot_cap : Ep k i μ ν ◁ fdot hs ≫ capShift hs = dotShift hs ▷ Fp k i μ ν ≫ capShift hs := by
  apply GrAlg.hom₂_ext_comp
  intro x y
  have := congrArg (fun φ => φ.toLin (GrBimod.tmul (M := CatSW.Bim k μ ν) (N := CatSW.Bim k ν μ)
    x y)) (dotF_capLocal hs)
  exact this

/-- A dot on `E` over the cup is a dot on `F`. -/
lemma cup_dot : cupShift hs ≫ Fp k i μ ν ◁ dotShift hs = cupShift hs ≫ fdot hs ▷ Ep k i μ ν := by
  let ι : CatSW.Bim k ν μ ≫ CatSW.Bim k μ ν ⟶ Fp k i μ ν ≫ Ep k i μ ν :=
    (GrBimod.shiftIso (CatSW.Bim k ν μ) _).inv ▷ CatSW.Bim k μ ν ≫
      Fp k i μ ν ◁ (GrBimod.shiftIso (CatSW.Bim k μ ν) _).inv
  have e : cupShift hs = KLLocal.cupLocal hs ≫ ι := rfl
  have e1 : ι ≫ Fp k i μ ν ◁ dotShift hs = CatSW.Bim k ν μ ◁ dotE hs ≫ ι :=
    GrAlg.hom₂_ext_comp fun _ _ => rfl
  have e2 : ι ≫ fdot hs ▷ Ep k i μ ν = dotF hs ▷ CatSW.Bim k μ ν ≫ ι :=
    GrAlg.hom₂_ext_comp fun _ _ => rfl
  rw [e, Category.assoc, e1, reassoc_of% (cupLocal_dotE hs), ← e2, Category.assoc]

end Dots

/-! ### The local mixed crossing -/

section Sigma

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j : Fin n}
  {ν ρ μ μ' : WeakComp n m} {C : GrAlg k}

variable (s1 : CatSW.StepRel j ν ρ) (s2 : CatSW.StepRel i ρ μ') (s3 : CatSW.StepRel i ν μ)
  (s4 : CatSW.StepRel j μ μ') (P : Rinv k m (L μ) ⟶ C)

/-- **The local mixed crossing** `σ_ij : E_j(ν) ⊗ (F_i(μ) ⊗ P) ⟶ F_i(μ') ⊗ (E_j(μ) ⊗ P)`,
`σ_ij = F_i E_j ε_i ∘ F_i τ_ij F_i ∘ η_i E_j F_i` (with the paper's grading shifts). -/
noncomputable def sigmaLoc : Ep k j ν ρ ≫ (Fp k i ν μ ≫ P) ⟶ Fp k i ρ μ' ≫ (Ep k j μ μ' ≫ P) :=
  genSigma (cupShift s2) (crossShift s1 s2 s3 s4) (capShift s3) P

/-- For `i ≠ j`, a dot on the `E_j`-strand slides through `σ_ij`. -/
theorem sigmaLoc_dot_left (hij : i ≠ j) :
    dotShift s1 ▷ (Fp k i ν μ ≫ P) ≫ sigmaLoc s1 s2 s3 s4 P =
      sigmaLoc s1 s2 s3 s4 P ≫ Fp k i ρ μ' ◁ (dotShift s4 ▷ P) := by
  have h := genSigma_dot_left (cupShift s2) (crossShift s1 s2 s3 s4) 0 (capShift s3) P
    (dotShift s1) (dotShift s4) (sub_eq_zero.2 (shift_dot_cross_right hij s1 s2 s3 s4))
  rw [genSigma_zero, sub_zero] at h
  exact h

/-- For `i ≠ j`, a dot on the `F_i`-strand slides through `σ_ij`. -/
theorem sigmaLoc_dot_right (hij : i ≠ j) :
    Ep k j ν ρ ◁ (fdot s3 ▷ P) ≫ sigmaLoc s1 s2 s3 s4 P =
      sigmaLoc s1 s2 s3 s4 P ≫ fdot s2 ▷ (Ep k j μ μ' ≫ P) := by
  have h := genSigma_dot_right (cupShift s2) (crossShift s1 s2 s3 s4) 0 (capShift s3) P
    (fdot s3) (fdot s2) (dotShift s2) (dotShift s3) (fdot_cap s3) (cup_dot s2)
    (sub_eq_zero.2 (shift_dot_cross_left hij s1 s2 s3 s4))
  rw [genSigma_zero, sub_zero] at h
  exact h

end Sigma

section SigmaDiag

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n}
  {ν μ π : WeakComp n m} {C : GrAlg k}

variable (t1 : CatSW.StepRel i ν μ) (t2 : CatSW.StepRel i μ π) (P : Rinv k m (L μ) ⟶ C)

/-- The local cap `ε_i 1_μ`, whiskered: `E_i(ν) ⊗ (F_i(μ) ⊗ P) ⟶ P`. -/
noncomputable def capP : Ep k i ν μ ≫ (Fp k i ν μ ≫ P) ⟶ P :=
  (α_ _ _ _).inv ≫ capShift t1 ▷ P ≫ (λ_ P).hom

/-- The local cup `η_i 1_μ`, whiskered: `P ⟶ F_i(μ+α_i) ⊗ (E_i(μ) ⊗ P)`. -/
noncomputable def cupP : P ⟶ Fp k i μ π ≫ (Ep k i μ π ≫ P) :=
  (λ_ P).inv ≫ cupShift t2 ▷ P ≫ (α_ _ _ _).hom

/-- The local mixed crossing `σ_ii : E_i(ν) ⊗ (F_i(μ) ⊗ P) ⟶ F_i(π) ⊗ (E_i(μ) ⊗ P)`. -/
noncomputable abbrev sigmaD : Ep k i ν μ ≫ (Fp k i ν μ ≫ P) ⟶ Fp k i μ π ≫ (Ep k i μ π ≫ P) :=
  sigmaLoc t1 t2 t1 t2 P

/-- A dot on the `E_i`-strand slides through `σ_ii` up to `η ∘ ε`. -/
theorem sigmaD_dot_left :
    dotShift t1 ▷ (Fp k i ν μ ≫ P) ≫ sigmaD t1 t2 P =
      sigmaD t1 t2 P ≫ Fp k i μ π ◁ (dotShift t2 ▷ P) - capP t1 P ≫ cupP t2 P := by
  have h := genSigma_dot_left (cupShift t2) (crossShift t1 t2 t1 t2) (𝟙 _) (capShift t1) P
    (dotShift t1) (dotShift t2) (shift_dot_cross_right_self t1 t2)
  rw [genSigma_id] at h
  exact h

/-- A dot on the `F_i`-strand slides through `σ_ii` up to `η ∘ ε`. -/
theorem sigmaD_dot_right :
    Ep k i ν μ ◁ (fdot t1 ▷ P) ≫ sigmaD t1 t2 P =
      sigmaD t1 t2 P ≫ fdot t2 ▷ (Ep k i μ π ≫ P) - capP t1 P ≫ cupP t2 P := by
  have h := genSigma_dot_right (cupShift t2) (crossShift t1 t2 t1 t2) (𝟙 _) (capShift t1) P
    (fdot t1) (fdot t2) (dotShift t2) (dotShift t1) (fdot_cap t1) (cup_dot t2)
    (shift_dot_cross_left_self t1 t2)
  rw [genSigma_id] at h
  exact h

/-- The cap with `m` dots `ε_i ∘ (x_i F_i)^m`, whiskered: `E_i(ν) ⊗ (F_i(μ) ⊗ P) ⟶ P`. -/
noncomputable def capLoc : ℕ → (Ep k i ν μ ≫ (Fp k i ν μ ≫ P) ⟶ P)
  | 0 => capP t1 P
  | m + 1 => dotShift t1 ▷ (Fp k i ν μ ≫ P) ≫ capLoc m

/-- The cup with `m` dots `(F_i x_i)^m ∘ η_i`, whiskered: `P ⟶ F_i(π) ⊗ (E_i(μ) ⊗ P)`. -/
noncomputable def cupLoc : ℕ → (P ⟶ Fp k i μ π ≫ (Ep k i μ π ≫ P))
  | 0 => cupP t2 P
  | m + 1 => cupLoc m ≫ Fp k i μ π ◁ (dotShift t2 ▷ P)

/-- Local form of `KMData.RhoPosInvertibleAt` (both `E_i F_i 1_μ` and `F_i E_i 1_μ` nonzero). -/
def LocRhoPos (c : ℕ) : Prop :=
  ∃ (σ' : Fp k i μ π ≫ (Ep k i μ π ≫ P) ⟶ Ep k i ν μ ≫ (Fp k i ν μ ≫ P))
    (γ : Fin c → (P ⟶ Ep k i ν μ ≫ (Fp k i ν μ ≫ P))),
    sigmaD t1 t2 P ≫ σ' + ∑ m : Fin c, capLoc t1 P m ≫ γ m = 𝟙 _ ∧
    σ' ≫ sigmaD t1 t2 P = 𝟙 _ ∧
    (∀ m : Fin c, σ' ≫ capLoc t1 P m = 0) ∧
    (∀ m : Fin c, γ m ≫ sigmaD t1 t2 P = 0) ∧
    (∀ m m' : Fin c, γ m ≫ capLoc t1 P m' = if m = m' then 𝟙 P else 0)

/-- Local form of `KMData.RhoNegInvertibleAt` (both `E_i F_i 1_μ` and `F_i E_i 1_μ` nonzero). -/
def LocRhoNeg (c : ℕ) : Prop :=
  ∃ (σ' : Fp k i μ π ≫ (Ep k i μ π ≫ P) ⟶ Ep k i ν μ ≫ (Fp k i ν μ ≫ P))
    (δ : Fin c → (Fp k i μ π ≫ (Ep k i μ π ≫ P) ⟶ P)),
    σ' ≫ sigmaD t1 t2 P + ∑ m : Fin c, δ m ≫ cupLoc t2 P m = 𝟙 _ ∧
    sigmaD t1 t2 P ≫ σ' = 𝟙 _ ∧
    (∀ m : Fin c, sigmaD t1 t2 P ≫ δ m = 0) ∧
    (∀ m : Fin c, cupLoc t2 P m ≫ σ' = 0) ∧
    (∀ m m' : Fin c, cupLoc t2 P m ≫ δ m' = if m = m' then 𝟙 P else 0)

/-- Local form of `KMData.RhoPosInvertibleAt` when `F_i E_i 1_μ = 0` (`μ_{i+1} = 0`):
`E_i F_i 1_μ ≅ 1^{⊕ c}` through the caps with dots. -/
def LocRhoPosZero (c : ℕ) : Prop :=
  ∃ γ : Fin c → (P ⟶ Ep k i ν μ ≫ (Fp k i ν μ ≫ P)),
    ∑ m : Fin c, capLoc t1 P m ≫ γ m = 𝟙 _ ∧
    (∀ m m' : Fin c, γ m ≫ capLoc t1 P m' = if m = m' then 𝟙 P else 0)

/-- Local form of `KMData.RhoNegInvertibleAt` when `E_i F_i 1_μ = 0` (`μ_i = 0`):
`F_i E_i 1_μ ≅ 1^{⊕ c}` through the cups with dots. -/
def LocRhoNegZero (c : ℕ) : Prop :=
  ∃ δ : Fin c → (Fp k i μ π ≫ (Ep k i μ π ≫ P) ⟶ P),
    ∑ m : Fin c, δ m ≫ cupLoc t2 P m = 𝟙 _ ∧
    (∀ m m' : Fin c, cupLoc t2 P m ≫ δ m' = if m = m' then 𝟙 P else 0)

end SigmaDiag

end Vmn

end CatSW
