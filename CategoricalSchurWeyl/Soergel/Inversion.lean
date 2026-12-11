/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionGlobal

/-!
# The inversion relations (R4) for the Khovanov–Lauda datum (paper, Theorem 5.2)

The three inversion fields of `KMData.IsTwoRep` for `DKL`:

* `KL_sigma_iso` : `σ_ij` is invertible for `i ≠ j`;
* `KL_rho_pos` : `ρ_{i,λ} = σ_ii ⊕ ⨁_{m < c} ε_i ∘ (x_i F_i)^m` is invertible when
  `⟨λ, α_i^∨⟩ = c ≥ 0`;
* `KL_rho_neg` : `ρ_{i,λ} = σ_ii ⊕ ⨁_{m < c} (F_i x_i)^m ∘ η_i` is invertible when
  `⟨λ, α_i^∨⟩ = -c ≤ 0`.

They are deduced from the local statements (`locRhoPos`, `locRhoNeg`, `locRhoPosZero`,
`locRhoNegZero`, `sigmaLoc_isIso`) through the weight-piece descriptions of
`InversionGlobal.lean`: an object of weight `λ = μ` is determined by its `μ`-piece, and on that
piece the maps of `DKL` are the local maps tensored with `M_μ`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### Pieces of morphisms of `𝒱_{m,n}` -/

section PMV

/-- The weight piece of a morphism of `𝒱_{m,n}`. -/
noncomputable abbrev pMV {X Y : Vcat k n m} (f : X ⟶ Y) (μ : WeakComp n m) :
    pc X.obj μ ⟶ pc Y.obj μ := pM f.hom μ

lemma pMV_comp {X Y Z : Vcat k n m} (f : X ⟶ Y) (g : Y ⟶ Z) (μ : WeakComp n m) :
    pMV (f ≫ g) μ = pMV f μ ≫ pMV g μ := pM_comp f.hom g.hom μ

lemma pMV_id (X : Vcat k n m) (μ : WeakComp n m) : pMV (𝟙 X) μ = 𝟙 _ := pM_id X.obj μ

lemma pMV_zero (X Y : Vcat k n m) (μ : WeakComp n m) : pMV (0 : X ⟶ Y) μ = 0 := by
  unfold pMV; rw [Vcat_zero_hom]; exact pM_zero _ _ μ

lemma pMV_add {X Y : Vcat k n m} (f g : X ⟶ Y) (μ : WeakComp n m) :
    pMV (f + g) μ = pMV f μ + pMV g μ := by
  unfold pMV; rw [Vcat_add_hom]; exact pieceMap_add f.hom g.hom

lemma pMV_sum {X Y : Vcat k n m} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y))
    (μ : WeakComp n m) : pMV (∑ j ∈ s, f j) μ = ∑ j ∈ s, pMV (f j) μ := by
  unfold pMV; rw [Vcat_sum_hom']; exact pM_sum s _ μ

lemma pMV_ite {X : Vcat k n m} (p : Prop) [Decidable p] (μ : WeakComp n m) :
    pMV (if p then 𝟙 X else (0 : X ⟶ X)) μ = if p then 𝟙 _ else 0 := by
  split_ifs
  · exact pMV_id X μ
  · exact pMV_zero X X μ

end PMV

/-! ### Weights -/

section Weights

lemma wt_EF (i : Fin n) (lam : Wt n) (M : Vcat k n m) (hM : (DKL k n m).wt lam M) :
    (DKL k n m).wt lam (((DKL k n m).E i).obj (((DKL k n m).F i).obj M)) := by
  have := DKL_E_wt i _ _ (DKL_F_wt i lam M hM)
  rwa [sub_add_cancel] at this

lemma wt_FE (i : Fin n) (lam : Wt n) (M : Vcat k n m) (hM : (DKL k n m).wt lam M) :
    (DKL k n m).wt lam (((DKL k n m).F i).obj (((DKL k n m).E i).obj M)) := by
  have := DKL_F_wt i _ _ (DKL_E_wt i lam M hM)
  rwa [add_sub_cancel_right] at this

lemma pairing_ofComp (μ : WeakComp n m) (i : Fin n) :
    pairing (ofComp μ) i = (μ.1 i.castSucc : ℤ) - μ.1 i.succ := rfl

end Weights

section PieceFormulas

variable {i : Fin n} {ν μ π : WeakComp n m}

/-- The `μ`-piece of `E_i F_i M`, for a step `ν → μ`. -/
noncomputable def srcIsoV (t1 : StepRel i ν μ) (M : Vcat k n m) :
    pc (((DKL k n m).F i ⋙ (DKL k n m).E i).obj M).obj μ ≅
      Ep k i ν μ ≫ (Fp k i ν μ ≫ pc M.obj μ) := srcIso t1 t1 M.obj

/-- The `μ`-piece of `F_i E_i M`, for a step `μ → π`. -/
noncomputable def tgtIsoV (t2 : StepRel i μ π) (M : Vcat k n m) :
    pc (((DKL k n m).E i ⋙ (DKL k n m).F i).obj M).obj μ ≅
      Fp k i μ π ≫ (Ep k i μ π ≫ pc M.obj μ) := tgtIso t2 t2 M.obj

lemma pMV_capDots (t1 : StepRel i ν μ) (M : Vcat k n m) (r : ℕ) :
    pMV (((DKL k n m).capDots i r).app M) μ =
      (srcIsoV t1 M).hom ≫ capLoc t1.kl (pc M.obj μ) r := by
  unfold pMV; rw [capDots_app_hom]; exact capDotsG_piece t1 M.obj r

lemma pMV_cupDots (t2 : StepRel i μ π) (M : Vcat k n m) (r : ℕ) :
    pMV (((DKL k n m).cupDots i r).app M) μ =
      cupLoc t2.kl (pc M.obj μ) r ≫ (tgtIsoV t2 M).inv := by
  unfold pMV; rw [cupDots_app_hom]
  have := cupDotsG_piece t2 M.obj r =≫ (tgtIso t2 t2 M.obj).inv
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
  exact this

lemma pMV_sigma (t1 : StepRel i ν μ) (t2 : StepRel i μ π) (M : Vcat k n m) :
    pMV (((DKL k n m).σ i i).app M) μ =
      (srcIsoV t1 M).hom ≫ sigmaD t1.kl t2.kl (pc M.obj μ) ≫ (tgtIsoV t2 M).inv := by
  unfold pMV; rw [DKL_σ_app_hom]
  have := sigmaD_piece t1 t2 M.obj =≫ (tgtIso t2 t2 M.obj).inv
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at this
  exact this

end PieceFormulas

/-! ### `ρ_{i,λ}` for `⟨λ, α_i^∨⟩ ≥ 0` -/

theorem KL_rho_pos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c →
    ∀ M : Vcat k n m, (DKL k n m).wt lam M → (DKL k n m).RhoPosInvertibleAt i c M := by
  intro i lam c hc M hM
  have hEF := wt_EF i lam M hM
  have hFE := wt_FE i lam M hM
  by_cases hsupp : ∃ μ : WeakComp n m, ofComp μ = lam
  swap
  · have hS : lam ∉ Supp n m := hsupp
    have z0 := D_hzero _ lam hS M hM
    have z1 := D_hzero _ lam hS _ hEF
    have z2 := D_hzero _ lam hS _ hFE
    exact ⟨0, fun _ => 0, z1.eq_of_src _ _, z2.eq_of_src _ _, fun _ => z2.eq_of_src _ _,
      fun _ => z0.eq_of_src _ _, fun _ _ => z0.eq_of_src _ _⟩
  obtain ⟨μ, rfl⟩ := hsupp
  have hc' : μ.1 i.castSucc = μ.1 i.succ + c := by
    rw [pairing_ofComp] at hc; omega
  have hM' : wtZ k m (ofComp μ) M.obj := hM
  by_cases hb : μ.1 i.succ = 0
  · -- `F_i E_i M = 0`
    have zFE : IsZero (((DKL k n m).F i).obj (((DKL k n m).E i).obj M)) :=
      Vcat_isZero_of_piece μ hFE (isZero_piece_F (Ebimod k m i ≫ M.obj) hb)
    by_cases ha : μ.1 i.castSucc = 0
    · have hc0 : c = 0 := by omega
      subst hc0
      have zEF : IsZero (((DKL k n m).E i).obj (((DKL k n m).F i).obj M)) :=
        Vcat_isZero_of_piece μ hEF (isZero_piece_E (Fbimod k m i ≫ M.obj) ha)
      exact ⟨0, fun m => Fin.elim0 m, zEF.eq_of_src _ _, zFE.eq_of_src _ _,
        fun m => Fin.elim0 m, fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
    · have hpos : 0 < μ.1 i.castSucc := Nat.pos_of_ne_zero ha
      let ν := subAlpha μ i hpos
      have t1 : StepRel i ν μ := (stepRel_iff_subAlpha.2 ⟨hpos, rfl⟩)
      obtain ⟨γ, h1, h2⟩ := locRhoPosZero t1.kl (pc M.obj μ) c hb (by omega)
      refine ⟨0, fun r => liftV μ (γ r ≫ (srcIsoV t1 M).inv), ?_, zFE.eq_of_src _ _, fun _ => by simp,
        fun _ => zFE.eq_of_tgt _ _, fun r r' => ?_⟩
      · apply Vcat_hom_ext μ hEF
        change pMV _ μ = pMV _ μ
        rw [pMV_add, pMV_sum, pMV_id, Limits.comp_zero, pMV_zero, zero_add]
        simp only [pMV_comp, pM_liftV, pMV_capDots t1, Category.assoc]
        rw [← Preadditive.comp_sum]
        simp only [← Category.assoc, ← Preadditive.sum_comp]
        rw [h1, Category.comp_id]
        exact Iso.hom_inv_id _
      · apply Vcat_hom_ext μ hM'
        change pMV _ μ = pMV _ μ
        rw [pMV_ite]
        simp only [pMV_comp, pM_liftV, pMV_capDots t1, Category.assoc, Iso.inv_hom_id_assoc]
        exact h2 r r'
  · have hbpos : 0 < μ.1 i.succ := Nat.pos_of_ne_zero hb
    have hapos : 0 < μ.1 i.castSucc := by omega
    let ν := subAlpha μ i hapos
    let π := addAlpha μ i hbpos
    have t1 : StepRel i ν μ := (stepRel_iff_subAlpha.2 ⟨hapos, rfl⟩)
    have t2 : StepRel i μ π := (stepRel_iff_addAlpha.2 ⟨hbpos, rfl⟩)
    obtain ⟨σl, γ, h1, h2, h3, h4, h5⟩ := locRhoPos t1.kl t2.kl (pc M.obj μ) c hc'
    refine ⟨liftV μ ((tgtIsoV t2 M).hom ≫ σl ≫ (srcIsoV t1 M).inv),
      fun r => liftV μ (γ r ≫ (srcIsoV t1 M).inv), ?_, ?_, fun r => ?_, fun r => ?_,
      fun r r' => ?_⟩
    · apply Vcat_hom_ext μ hEF
      change pMV _ μ = pMV _ μ
      have := congrArg (fun z => (srcIsoV t1 M).hom ≫ z ≫ (srcIsoV t1 M).inv) h1
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
        Preadditive.comp_sum, Category.assoc, Category.id_comp] at this
      simp only [pMV_add, pMV_sum, pMV_comp, pMV_sigma t1 t2, pMV_capDots t1, pM_liftV,
        Category.assoc, Iso.inv_hom_id_assoc, pMV_id]
      rw [this]
      exact Iso.hom_inv_id _
    · apply Vcat_hom_ext μ hFE
      change pMV _ μ = pMV _ μ
      simp only [pMV_comp, pMV_sigma t1 t2, pM_liftV, Category.assoc, Iso.inv_hom_id_assoc,
        pMV_id]
      rw [reassoc_of% h2]
      exact Iso.hom_inv_id _
    · apply Vcat_hom_ext μ hFE
      change pMV _ μ = pMV _ μ
      simp only [pMV_comp, pMV_capDots t1, pM_liftV, Category.assoc, Iso.inv_hom_id_assoc,
        pMV_zero]
      rw [h3 r, Limits.comp_zero]
    · apply Vcat_hom_ext μ hM'
      change pMV _ μ = pMV _ μ
      simp only [pMV_comp, pMV_sigma t1 t2, pM_liftV, Category.assoc, Iso.inv_hom_id_assoc,
        pMV_zero]
      rw [reassoc_of% (h4 r), Limits.zero_comp]
    · apply Vcat_hom_ext μ hM'
      change pMV _ μ = pMV _ μ
      rw [pMV_ite]
      simp only [pMV_comp, pM_liftV, pMV_capDots t1, Category.assoc, Iso.inv_hom_id_assoc]
      exact h5 r r'

/-! ### `ρ_{i,λ}` for `⟨λ, α_i^∨⟩ ≤ 0` -/

theorem KL_rho_neg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) →
    ∀ M : Vcat k n m, (DKL k n m).wt lam M → (DKL k n m).RhoNegInvertibleAt i c M := by
  intro i lam c hc M hM
  have hEF := wt_EF i lam M hM
  have hFE := wt_FE i lam M hM
  by_cases hsupp : ∃ μ : WeakComp n m, ofComp μ = lam
  swap
  · have hS : lam ∉ Supp n m := hsupp
    have z0 := D_hzero _ lam hS M hM
    have z1 := D_hzero _ lam hS _ hEF
    have z2 := D_hzero _ lam hS _ hFE
    exact ⟨0, fun _ => 0, z2.eq_of_src _ _, z1.eq_of_src _ _, fun _ => z1.eq_of_src _ _,
      fun _ => z0.eq_of_src _ _, fun _ _ => z0.eq_of_src _ _⟩
  obtain ⟨μ, rfl⟩ := hsupp
  have hc' : μ.1 i.succ = μ.1 i.castSucc + c := by
    rw [pairing_ofComp] at hc; omega
  have hM' : wtZ k m (ofComp μ) M.obj := hM
  by_cases ha : μ.1 i.castSucc = 0
  · -- `E_i F_i M = 0`
    have zEF : IsZero (((DKL k n m).E i).obj (((DKL k n m).F i).obj M)) :=
      Vcat_isZero_of_piece μ hEF (isZero_piece_E (Fbimod k m i ≫ M.obj) ha)
    by_cases hb : μ.1 i.succ = 0
    · have hc0 : c = 0 := by omega
      subst hc0
      have zFE : IsZero (((DKL k n m).F i).obj (((DKL k n m).E i).obj M)) :=
        Vcat_isZero_of_piece μ hFE (isZero_piece_F (Ebimod k m i ≫ M.obj) hb)
      exact ⟨0, fun m => Fin.elim0 m, zFE.eq_of_src _ _, zEF.eq_of_src _ _,
        fun m => Fin.elim0 m, fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
    · have hbpos : 0 < μ.1 i.succ := Nat.pos_of_ne_zero hb
      let π := addAlpha μ i hbpos
      have t2 : StepRel i μ π := (stepRel_iff_addAlpha.2 ⟨hbpos, rfl⟩)
      obtain ⟨δ, h1, h2⟩ := locRhoNegZero t2.kl (pc M.obj μ) c ha (by omega)
      refine ⟨0, fun r => liftV μ ((tgtIsoV t2 M).hom ≫ δ r), ?_, zEF.eq_of_src _ _,
        fun _ => zEF.eq_of_src _ _, fun _ => by simp, fun r r' => ?_⟩
      · apply Vcat_hom_ext μ hFE
        change pMV _ μ = pMV _ μ
        have := congrArg (fun z => (tgtIsoV t2 M).hom ≫ z ≫ (tgtIsoV t2 M).inv) h1
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
          Category.id_comp] at this
        simp only [pMV_add, pMV_sum, pMV_comp, pMV_cupDots t2, pM_liftV, Category.assoc,
          pMV_id, Limits.zero_comp, pMV_zero, zero_add]
        rw [this]
        exact Iso.hom_inv_id _
      · apply Vcat_hom_ext μ hM'
        change pMV _ μ = pMV _ μ
        rw [pMV_ite]
        simp only [pMV_comp, pM_liftV, pMV_cupDots t2, Category.assoc, Iso.inv_hom_id_assoc]
        exact h2 r r'
  · have hapos : 0 < μ.1 i.castSucc := Nat.pos_of_ne_zero ha
    have hbpos : 0 < μ.1 i.succ := by omega
    let ν := subAlpha μ i hapos
    let π := addAlpha μ i hbpos
    have t1 : StepRel i ν μ := (stepRel_iff_subAlpha.2 ⟨hapos, rfl⟩)
    have t2 : StepRel i μ π := (stepRel_iff_addAlpha.2 ⟨hbpos, rfl⟩)
    obtain ⟨σl, δ, h1, h2, h3, h4, h5⟩ := locRhoNeg t1.kl t2.kl (pc M.obj μ) c hc'
    refine ⟨liftV μ ((tgtIsoV t2 M).hom ≫ σl ≫ (srcIsoV t1 M).inv),
      fun r => liftV μ ((tgtIsoV t2 M).hom ≫ δ r), ?_, ?_, fun r => ?_, fun r => ?_,
      fun r r' => ?_⟩
    · apply Vcat_hom_ext μ hFE
      change pMV _ μ = pMV _ μ
      have := congrArg (fun z => (tgtIsoV t2 M).hom ≫ z ≫ (tgtIsoV t2 M).inv) h1
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
        Preadditive.comp_sum, Category.assoc, Category.id_comp] at this
      simp only [pMV_add, pMV_sum, pMV_comp, pMV_sigma t1 t2, pMV_cupDots t2, pM_liftV,
        Category.assoc, Iso.inv_hom_id_assoc, pMV_id]
      rw [this]
      exact Iso.hom_inv_id _
    · apply Vcat_hom_ext μ hEF
      change pMV _ μ = pMV _ μ
      simp only [pMV_comp, pMV_sigma t1 t2, pM_liftV, Category.assoc, Iso.inv_hom_id_assoc,
        pMV_id]
      rw [reassoc_of% h2]
      exact Iso.hom_inv_id _
    · apply Vcat_hom_ext μ hEF
      change pMV _ μ = pMV _ μ
      simp only [pMV_comp, pMV_sigma t1 t2, pM_liftV, Category.assoc, Iso.inv_hom_id_assoc,
        pMV_zero]
      rw [h3 r, Limits.comp_zero]
    · apply Vcat_hom_ext μ hM'
      change pMV _ μ = pMV _ μ
      simp only [pMV_comp, pMV_cupDots t2, pM_liftV, Category.assoc, Iso.inv_hom_id_assoc,
        pMV_zero]
      rw [reassoc_of% (h4 r), Limits.zero_comp]
    · apply Vcat_hom_ext μ hM'
      change pMV _ μ = pMV _ μ
      rw [pMV_ite]
      simp only [pMV_comp, pM_liftV, pMV_cupDots t2, Category.assoc, Iso.inv_hom_id_assoc]
      exact h5 r r'

/-! ### `σ_ij` for `i ≠ j` -/

lemma isIso_of_isZero_src_tgt {C : Type*} [Category C] [Preadditive C] {X Y : C} (f : X ⟶ Y)
    (hX : IsZero X) (hY : IsZero Y) : IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

/-- On every weight piece, `σ_ij` (`i ≠ j`) is invertible. -/
theorem sigmaG_piece_isIso {i j : Fin n} (hij : i ≠ j) (Mo : AA k n m ⟶ RR k m)
    (ρ : WeakComp n m) : IsIso (pM (sigmaG i j Mo) ρ) := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  -- the target piece vanishes when `ρ + α_i - α_j` is not reachable
  have tgt0 : ∀ (hi : 0 < ρ.1 i.succ), (addAlpha ρ i hi).1 j.castSucc = 0 →
      IsZero (pc (Fbimod k m i ≫ (Ebimod k m j ≫ Mo)) ρ) := fun hi h0 =>
    ((Fiso (stepRel_iff_addAlpha.2 ⟨hi, rfl⟩) (Ebimod k m j ≫ Mo)).isZero_iff).2
      (GrBimod.isZero_tensor_right _ (isZero_piece_E Mo h0))
  have tgt0' : ρ.1 i.succ = 0 → IsZero (pc (Fbimod k m i ≫ (Ebimod k m j ≫ Mo)) ρ) :=
    fun h => isZero_piece_F (Ebimod k m j ≫ Mo) h
  by_cases hρ : 0 < ρ.1 j.castSucc
  · let ν := subAlpha ρ j hρ
    have s1 : StepRel j ν ρ := stepRel_iff_subAlpha.2 ⟨hρ, rfl⟩
    by_cases hν : 0 < ν.1 i.succ
    · let μ := addAlpha ν i hν
      have s3 : StepRel i ν μ := stepRel_iff_addAlpha.2 ⟨hν, rfl⟩
      have hi : 0 < ρ.1 i.succ := by
        have h1 : ν.1 i.succ = _ := subAlpha_apply ρ j hρ i.succ
        rw [h1] at hν
        split_ifs at hν <;> simp only [Fin.val_succ] at * <;> omega
      let μ' := addAlpha ρ i hi
      have s2 : StepRel i ρ μ' := stepRel_iff_addAlpha.2 ⟨hi, rfl⟩
      have s4 : StepRel j μ μ' := by
        rw [stepRel_iff_ofComp] at s1 s2 s3 ⊢
        rw [s2, s1, s3]; abel
      have := sigmaLoc_isIso s1.kl s2.kl s3.kl s4.kl hij (pc Mo μ)
      have h := sigmaG_piece s1 s2 s3 s4 Mo
      have e : pM (sigmaG i j Mo) ρ = (srcIso s1 s3 Mo).hom ≫
          sigmaLoc s1.kl s2.kl s3.kl s4.kl (pc Mo μ) ≫ (tgtIso s2 s4 Mo).inv := by
        rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
      rw [e]
      infer_instance
    · have hν0 : ν.1 i.succ = 0 := by omega
      have src0 : IsZero (pc (Ebimod k m j ≫ (Fbimod k m i ≫ Mo)) ρ) :=
        ((Eiso s1 (Fbimod k m i ≫ Mo)).isZero_iff).2
          (GrBimod.isZero_tensor_right _ (isZero_piece_F Mo hν0))
      refine isIso_of_isZero_src_tgt _ src0 ?_
      by_cases hi : 0 < ρ.1 i.succ
      · refine tgt0 hi ?_
        have e1 := subAlpha_apply ρ j hρ i.succ
        have e2 := addAlpha_apply ρ i hi j.castSucc
        change ν.1 i.succ = _ at e1
        have hj : ρ.1 j.castSucc = ρ.1 i.succ ∨ (j : ℕ) ≠ i + 1 := by
          by_cases h : (j : ℕ) = i + 1
          · exact Or.inl (congrArg ρ.1 (Fin.ext (by simp [h])))
          · exact Or.inr h
        rw [e2]
        split_ifs at e1 e2 ⊢ <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega
      · exact tgt0' (by omega)
  · have src0 : IsZero (pc (Ebimod k m j ≫ (Fbimod k m i ≫ Mo)) ρ) :=
      isZero_piece_E (Fbimod k m i ≫ Mo) (by omega)
    refine isIso_of_isZero_src_tgt _ src0 ?_
    by_cases hi : 0 < ρ.1 i.succ
    · refine tgt0 hi ?_
      have e2 := addAlpha_apply ρ i hi j.castSucc
      rw [e2]
      split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega
    · exact tgt0' (by omega)

theorem KL_sigma_iso : ∀ (i j : Fin n), i ≠ j → IsIso ((DKL k n m).σ i j) := by
  intro i j hij
  have : ∀ M, IsIso (((DKL k n m).σ i j).app M) := fun M => by
    have : IsIso ((PV k n m).ι.map (((DKL k n m).σ i j).app M)) := by
      change IsIso (((DKL k n m).σ i j).app M).hom
      rw [isIso_iff_pieceMap]
      intro ρ
      exact sigmaG_piece_isIso hij M.obj ρ
    exact isIso_of_reflects_iso _ (PV k n m).ι
  exact NatIso.isIso_of_isIso_app _

end Vmn

end CatSW
