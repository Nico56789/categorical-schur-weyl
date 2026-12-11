/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionElem

/-!
# The local inversion relation for `σ_ij`, `i ≠ j` (paper, Definition 4.2 (R4), §5.2)

For `i ≠ j`, the local mixed crossing `σ_ij : E_j(ν) ⊗ F_i(μ) ⊗ P ⟶ F_i(μ') ⊗ E_j(μ) ⊗ P` is
`c · (mult_T⁻¹ ∘ mult_S) ⊗ P`, where `mult_S : E_j(ν) ⊗ F_i(μ) → R^C` and
`mult_T : F_i(μ') ⊗ E_j(μ) → R^C` are the multiplication maps into the ring of invariants of
the common refinement `C` of the four weights (both are isomorphisms), and `c = -1` if `j = i + 1`,
`c = 1` otherwise.  Both sides are computed on the right bases `ξ_j^p ⊗ ξ_i^q ⊗ y`: `σ_ij` via
its value on `1 ⊗ 1 ⊗ y` (`sigmaLoc_base_*`) and the dot-sliding relations.
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp KLLocal

/-! ### Blocks -/

section Blocks

variable {n m : ℕ} {i j : Fin n} {ν ρ μ μ' : WeakComp n m}
  (s1 : CatSW.StepRel j ν ρ) (s2 : CatSW.StepRel i ρ μ') (s3 : CatSW.StepRel i ν μ)
  (s4 : CatSW.StepRel j μ μ')

include s3 in
/-- The block of `ξ_j` in `L(ν)` is not cut by `L(ν + α_i)` (`i ≠ j`). -/
lemma mixed_sameBlock_S (hij : i ≠ j) (c : Fin m) :
    SameBlock (L ν) s1.q c → SameBlock (L μ) s1.q c := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hp := s1.pos
  have hq := s1.q_val
  rw [sameBlock_succ_iff ν j s1.pos (by omega) (by omega)]
  intro ⟨h1, h2⟩
  by_cases hd : (j : ℕ) + 1 = i
  · -- the down case: the block grows
    have hjs : j.succ = i.castSucc := Fin.ext (by simp; omega)
    have A : partialSumNat ν ((j : ℕ) + 1) = partialSumNat ν i := by rw [hd]
    have B : ν.1 j.succ = ν.1 i.castSucc := by rw [hjs]
    have C := partialSumNat_succ_of_lt ν i.castSucc
    simp only [Fin.val_castSucc] at C
    rw [s3.sameBlock_nu_iff (a := s1.q) (by omega) (by omega)]
    constructor <;> omega
  · have e1 : partialSumNat μ ((j : ℕ) + 1) = partialSumNat ν ((j : ℕ) + 1) := by
      rw [s3.psum]; split_ifs <;> omega
    have e2 : μ.1 j.succ = ν.1 j.succ := s3.part_eq _ (by simp; omega) (by simp; omega)
    rw [sameBlock_succ_iff μ j (by omega) (by omega) (by omega), e1, e2]
    exact ⟨h1, h2⟩

include s1 s3 in
/-- The block of `ξ_i` in `L(μ')` is not cut by `L(μ)` (`i ≠ j`). -/
lemma mixed_sameBlock_T (hij : i ≠ j) (c : Fin m) :
    SameBlock (L μ') s2.q c → SameBlock (L μ) s2.q c := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hq2 := s2.q_val
  have e1 := s1.psum (i : ℕ)
  have e2 := s1.psum ((i : ℕ) + 1)
  have m1 := partialSumNat_mono ρ (Nat.le_add_right (i : ℕ) 1)
  have m2 := partialSumNat_mono ν (Nat.le_add_right (i : ℕ) 1)
  have e3 : partialSumNat ν i ≤ partialSumNat ρ i := by rw [e1]; split_ifs <;> omega
  have e4 : partialSumNat ρ ((i : ℕ) + 1) = partialSumNat ν ((i : ℕ) + 1) := by
    rw [e2, ite_eq_right (by omega), add_zero]
  rw [s2.sameBlock_nu_iff (by omega) (by omega)]
  intro ⟨h1, h2⟩
  have hq3 := s3.q_val
  have hq23 : (s2.q : ℕ) = s3.q := by
    rw [hq2, hq3, e4]
  rw [s3.sameBlock_nu_iff (a := s2.q) (by omega) (by omega)]
  constructor <;> omega

end Blocks

/-! ### The multiplication maps -/

section Mult

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j : Fin n} {ν ρ μ μ' : WeakComp n m}
  (s1 : CatSW.StepRel j ν ρ) (s2 : CatSW.StepRel i ρ μ') (s3 : CatSW.StepRel i ν μ)
  (s4 : CatSW.StepRel j μ μ') (hij : i ≠ j)

include s1 s2 hij in
lemma Cset_sub_rho : Cset ν μ μ' ⊆ L ρ := fun _ hx => L_subset s1 s2 hij ⟨hx.1.1, hx.2.2⟩

/-- The ring `R^C` of the common refinement, as an `(R^{L(ρ)}, R^{L(μ)})`-bimodule. -/
noncomputable abbrev mixedC : Rinv k m (L ρ) ⟶ Rinv k m (L μ) :=
  ringBimod k (Cset_sub_rho s1 s2 hij) (fun _ hx => hx.1.2 : Cset ν μ μ' ⊆ L μ)

/-- `mult_S : E_j(ν) ⊗ F_i(μ) → R^C`. -/
noncomputable def multSm : CatSW.Bim k ν ρ ≫ CatSW.Bim k μ ν ⟶ mixedC (k := k) s1 s2 hij :=
  KLCross.multHom _ _ _ _ _ _ (fun _ hx => ⟨Cset_sub_rho s1 s2 hij hx, hx.2.2⟩)
    (fun _ hx => ⟨hx.2.2, hx.2.1⟩)

/-- `mult_T : F_i(μ') ⊗ E_j(μ) → R^C`. -/
noncomputable def multTm : CatSW.Bim k μ' ρ ≫ CatSW.Bim k μ μ' ⟶ mixedC (k := k) s1 s2 hij :=
  KLCross.multHom _ _ _ _ _ _ (fun _ hx => ⟨Cset_sub_rho s1 s2 hij hx, hx.1.1⟩)
    (fun _ hx => hx.1)

include s3 s4 in
lemma multSm_bijective : Function.Bijective (multSm (k := k) (μ := μ) s1 s2 hij).toLin := by
  have hb' : (blockOf (L ν ∩ L μ) s1.q).card = ν.1 j.succ := by
    rw [blockOf_inter_of_imp (mixed_sameBlock_S s1 s3 hij)]; exact s1.card_Yb
  have hq : SinglesOut (L ν ∩ L μ) (Cset ν μ μ') s1.q := by
    have hq := s4.singlesOut_mu.inter_right (L ν)
    rwa [KLCross.q4_eq_q1 s1 s3 s4 hij, Set.inter_comm (L μ) (L ν),
      show (L μ' ∩ L μ) ∩ L ν = Cset ν μ μ' by ext x; simp only [Cset, Set.mem_inter_iff]; tauto]
      at hq
  unfold multSm
  exact ⟨KLCross.multHom_injective _ _ _ _ _ _ _ _ (q := s1.q) (b := ν.1 j.succ)
      s1.singlesOut_mu s1.card_Yb hb',
    KLCross.multHom_surjective _ _ _ _ _ _ _ _ hq s1.X_mem_E⟩

include s3 in
lemma multTm_bijective : Function.Bijective (multTm (k := k) (μ := μ) s1 s2 hij).toLin := by
  have hb' : (blockOf (L μ' ∩ L μ) s2.q).card = ρ.1 i.castSucc + 1 := by
    rw [blockOf_inter_of_imp (mixed_sameBlock_T s1 s2 s3 hij)]; exact s2.card_Zb
  have hq : SinglesOut (L μ' ∩ L μ) (Cset ν μ μ') s2.q := by
    have hq := s3.singlesOut_nu.inter_right (L μ')
    rwa [← q_eq_of_ne s1 s2 s3 hij, Set.inter_comm (L μ) (L μ'),
      show (L ν ∩ L μ) ∩ L μ' = Cset ν μ μ' by ext x; simp only [Cset, Set.mem_inter_iff]; tauto]
      at hq
  unfold multTm
  exact ⟨KLCross.multHom_injective _ _ _ _ _ _ _ _ (q := s2.q) (b := ρ.1 i.castSucc + 1)
      s2.singlesOut_nu s2.card_Zb hb',
    KLCross.multHom_surjective _ _ _ _ _ _ _ _ hq s2.X_mem_F⟩

end Mult

/-! ### `σ_ij` is invertible -/

section Iso

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j : Fin n} {ν ρ μ μ' : WeakComp n m}
  {C : GrAlg k}
  (s1 : CatSW.StepRel j ν ρ) (s2 : CatSW.StepRel i ρ μ') (s3 : CatSW.StepRel i ν μ)
  (s4 : CatSW.StepRel j μ μ') (hij : i ≠ j)

/-- `mult_S`, on the shifted bimodules. -/
noncomputable def multSs : Ep k j ν ρ ≫ Fp k i ν μ ⟶ mixedC (k := k) (μ := μ) s1 s2 hij :=
  (shTensorIso (CatSW.Bim k ν ρ) (CatSW.Bim k μ ν) _ _).hom ≫ multSm s1 s2 hij

/-- `mult_T`, on the shifted bimodules. -/
noncomputable def multTs : Fp k i ρ μ' ≫ Ep k j μ μ' ⟶ mixedC (k := k) (μ := μ) s1 s2 hij :=
  (shTensorIso (CatSW.Bim k μ' ρ) (CatSW.Bim k μ μ') _ _).hom ≫ multTm s1 s2 hij

include s3 s4 in
lemma multSs_isIso : IsIso (multSs (k := k) (μ := μ) s1 s2 hij) := by
  have e : ⇑(multSs (k := k) (μ := μ) s1 s2 hij).toLin = ⇑(multSm (k := k) (μ := μ) s1 s2 hij).toLin := by
    funext z
    change (multSm s1 s2 hij).toLin ((shTensorIso _ _ _ _).hom.toLin z) = _
    rw [shTensorIso_hom_toLin]; rfl
  refine isIso_of_bijective_hom _ ((shTensorIso_hom_isHomogeneous _ _ _ _).comp
    (KLCross.multHom_isHomogeneous _ _ _ _ _ _ _ _)) ?_
  rw [e]; exact multSm_bijective s1 s2 s3 s4 hij

include s3 in
lemma multTs_isIso : IsIso (multTs (k := k) (μ := μ) s1 s2 hij) := by
  have e : ⇑(multTs (k := k) (μ := μ) s1 s2 hij).toLin = ⇑(multTm (k := k) (μ := μ) s1 s2 hij).toLin := by
    funext z
    change (multTm s1 s2 hij).toLin ((shTensorIso _ _ _ _).hom.toLin z) = _
    rw [shTensorIso_hom_toLin]; rfl
  refine isIso_of_bijective_hom _ ((shTensorIso_hom_isHomogeneous _ _ _ _).comp
    (KLCross.multHom_isHomogeneous _ _ _ _ _ _ _ _)) ?_
  rw [e]; exact multTm_bijective s1 s2 s3 hij

include s3 s4 in
lemma multSs_zEs_zFs (p q : ℕ) :
    (multSs (k := k) (μ := μ) s1 s2 hij).toLin (GrBimod.tmul (M := Ep k j ν ρ) (N := Fp k i ν μ)
      (zEs s1 p) (zFs s3 q)) =
    (multTs (k := k) (μ := μ) s1 s2 hij).toLin (GrBimod.tmul (M := Fp k i ρ μ') (N := Ep k j μ μ')
      (zFs s2 q) (zEs s4 p)) := by
  apply ringBimod.ext
  show ringBimod.val (zE s1 p) * ringBimod.val (zF s3 q) =
    ringBimod.val (zF s2 q) * ringBimod.val (zE s4 p)
  simp only [zE, zF, ringBimod.val_mk]
  rw [q_eq_of_ne s1 s2 s3 hij, KLCross.q4_eq_q1 s1 s3 s4 hij, mul_comm]

/-- The "commuting" iso `mult_T⁻¹ ∘ mult_S : E_j(ν) ⊗ F_i(μ) ≅ F_i(μ') ⊗ E_j(μ)`. -/
noncomputable def mixedPhi : Ep k j ν ρ ≫ Fp k i ν μ ⟶ Fp k i ρ μ' ≫ Ep k j μ μ' :=
  have := multTs_isIso (k := k) (μ := μ) s1 s2 s3 hij
  multSs s1 s2 hij ≫ inv (multTs (k := k) (μ := μ) s1 s2 hij)

include s4 in
lemma mixedPhi_isIso : IsIso (mixedPhi (k := k) s1 s2 s3 hij) := by
  have := multTs_isIso (k := k) (μ := μ) s1 s2 s3 hij
  have := multSs_isIso (k := k) (μ := μ) s1 s2 s3 s4 hij
  unfold mixedPhi; infer_instance

include s4 in
lemma mixedPhi_tmul (p q : ℕ) :
    (mixedPhi (k := k) s1 s2 s3 hij).toLin (GrBimod.tmul (M := Ep k j ν ρ) (N := Fp k i ν μ)
      (zEs s1 p) (zFs s3 q)) =
      GrBimod.tmul (M := Fp k i ρ μ') (N := Ep k j μ μ') (zFs s2 q) (zEs s4 p) := by
  have := multTs_isIso (k := k) (μ := μ) s1 s2 s3 hij
  unfold mixedPhi
  rw [GrAlg.comp₂_toLin, LinearMap.comp_apply, multSs_zEs_zFs s1 s2 s3 s4 hij]
  rw [← GrAlg.comp₂_toLin_apply, IsIso.hom_inv_id]
  rfl

/-- `σ_ij = c · (mult_T⁻¹ ∘ mult_S) ⊗ P`, given the value `σ_ij(1 ⊗ 1 ⊗ y) = c · 1 ⊗ 1 ⊗ y`. -/
lemma sigmaLoc_eq_phi (P : Rinv k m (L μ) ⟶ C) (c : k)
    (hbase : ∀ y : P.carrier, (sigmaLoc s1 s2 s3 s4 P).toLin
      (GrBimod.tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 0)
        (GrBimod.tmul (M := Fp k i ν μ) (N := P) (zFs s3 0) y)) =
      c • GrBimod.tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0)
        (GrBimod.tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y)) :
    sigmaLoc s1 s2 s3 s4 P =
      c • ((α_ _ _ _).inv ≫ mixedPhi s1 s2 s3 hij ▷ P ≫ (α_ _ _ _).hom) := by
  apply GrBimod.hom_ext_apply
  intro t
  obtain ⟨y, rfl⟩ := EF_coords s1 s3 P t
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [sigmaLoc_basis hij c hbase p q (y p q)]
  simp only [smul₂_toLin, LinearMap.smul_apply, GrAlg.comp₂_toLin, LinearMap.comp_apply,
    GrAlg.associator_inv_toLin_tmul, GrAlg.whiskerRight_toLin_tmul, mixedPhi_tmul s1 s2 s3 s4 hij,
    GrAlg.associator_hom_toLin_tmul]

lemma isIso_neg_of_isIso {X Y : Rinv k m (L ρ) ⟶ C} (f : X ⟶ Y) [IsIso f] : IsIso (-f) :=
  ⟨⟨-inv f, by simp, by simp⟩⟩

include s4 hij in
/-- **The mixed crossing `σ_ij` (`i ≠ j`) is invertible** (local form). -/
theorem sigmaLoc_isIso (P : Rinv k m (L μ) ⟶ C) : IsIso (sigmaLoc s1 s2 s3 s4 P) := by
  have := mixedPhi_isIso (k := k) s1 s2 s3 s4 hij
  have hconj : IsIso ((α_ _ _ _).inv ≫ mixedPhi s1 s2 s3 hij ▷ P ≫ (α_ _ _ _).hom) := by
    infer_instance
  by_cases hup : (j : ℕ) = i + 1
  · rw [sigmaLoc_eq_phi s1 s2 s3 s4 hij P (-1) (fun y => by
      rw [neg_one_smul]; exact sigmaLoc_base_up s1 s2 s3 s4 P hup y), neg_one_smul]
    exact isIso_neg_of_isIso _
  · have hbase : ∀ y : P.carrier, (sigmaLoc s1 s2 s3 s4 P).toLin
        (GrBimod.tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 0)
          (GrBimod.tmul (M := Fp k i ν μ) (N := P) (zFs s3 0) y)) =
        (1 : k) • GrBimod.tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0)
          (GrBimod.tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y) := by
      intro y
      rw [one_smul]
      by_cases hdown : (i : ℕ) = j + 1
      · exact sigmaLoc_base_down s1 s2 s3 s4 P hdown y
      · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        exact sigmaLoc_base_far s1 s2 s3 s4 P (by omega) y
    rw [sigmaLoc_eq_phi s1 s2 s3 s4 hij P 1 hbase, one_smul]
    exact hconj

end Iso

end Vmn

end CatSW
