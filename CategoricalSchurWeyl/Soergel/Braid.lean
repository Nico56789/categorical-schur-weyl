/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BraidPieces

/-!
# The braid relations (R3)(3) for the Khovanov–Lauda datum (paper, Definition 4.2, Theorem 5.2)

We prove the braid relations of Definition 4.2 (R3)(3) for `DKL k n m`, in exactly the form of the
fields `braid_succ`, `braid_pred`, `braid_zero` of `KLExternal` (and of `KMData.IsTwoRep`):
`KL_braid_succ`, `KL_braid_pred`, `KL_braid_zero`.  In the paper's notation, for colours
`i, j, l`, as maps `E_i E_j E_l ⇒ E_l E_j E_i`,
`τ_jl E_i ∘ E_j τ_il ∘ τ_ij E_l - E_l τ_ij ∘ τ_il E_j ∘ E_i τ_jl` is `1` if `i = l`, `j = i + 1`,
`-1` if `i = l`, `j = i - 1`, and `0` otherwise.

Method (weight-local reduction):
* the two triple composites are written as 2-morphisms `LHSg`, `RHSg` of `GrAlg k`;
* on the weight piece `ν` they are, under the iterated piece isomorphisms `pieceIso3`, the local
  composites `braidLHS`, `braidRHS` (`piece_LHSg`, `piece_RHSg`), or zero when an intermediate
  weight is not a weak composition (`piece_LHSg_zero`, `piece_RHSg_zero`);
* the local identities (`localBraid_zero`, `localBraid_succ`, `localBraid_pred` and the boundary
  cases `localBraid_succ_bdry`, `localBraid_pred_bdry`) come from the formal braid relation
  `Braid.opC_braid` for the crossing operators on `k[X₀, X₁, X₂]`.

The boundary cases are: for `i = l`, `j = i + 1`, `μ_{i+1} = 1` the first composite vanishes and
the second one is `-1`; for `i = l`, `i = j + 1`, `μ_i = 0` the second composite vanishes and the
first one is `-1` (`μ` the weight of `M`).  In all other cases an intermediate weight exists as
soon as the source and target pieces are nonzero (`succ_of_missing`, `pred_of_missing`).
No discrepancy with the paper's formulas and signs was found.
-/

@[expose] public section

open CategoryTheory Limits Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod KLLocal ringBimod Braid

section Global

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-- The first triple composite `τ_jl E_i ∘ E_j τ_il ∘ τ_ij E_l` applied to `M`. -/
noncomputable abbrev LHSg (i j l : Fin n) (M : AA k n m ⟶ RR k m) :
    Ebimod k m i ≫ (Ebimod k m j ≫ (Ebimod k m l ≫ M)) ⟶
      Ebimod k m l ≫ (Ebimod k m j ≫ (Ebimod k m i ≫ M)) :=
  ((α_ (Ebimod k m i) (Ebimod k m j) (Ebimod k m l ≫ M)).inv ≫
      tauGlobal i j ▷ (Ebimod k m l ≫ M) ≫
        (α_ (Ebimod k m j) (Ebimod k m i) (Ebimod k m l ≫ M)).hom) ≫
    Ebimod k m j ◁ ((α_ (Ebimod k m i) (Ebimod k m l) M).inv ≫ tauGlobal i l ▷ M ≫
      (α_ (Ebimod k m l) (Ebimod k m i) M).hom) ≫
    ((α_ (Ebimod k m j) (Ebimod k m l) (Ebimod k m i ≫ M)).inv ≫
      tauGlobal j l ▷ (Ebimod k m i ≫ M) ≫
        (α_ (Ebimod k m l) (Ebimod k m j) (Ebimod k m i ≫ M)).hom)

/-- The second triple composite `E_l τ_ij ∘ τ_il E_j ∘ E_i τ_jl` applied to `M`. -/
noncomputable abbrev RHSg (i j l : Fin n) (M : AA k n m ⟶ RR k m) :
    Ebimod k m i ≫ (Ebimod k m j ≫ (Ebimod k m l ≫ M)) ⟶
      Ebimod k m l ≫ (Ebimod k m j ≫ (Ebimod k m i ≫ M)) :=
  Ebimod k m i ◁ ((α_ (Ebimod k m j) (Ebimod k m l) M).inv ≫ tauGlobal j l ▷ M ≫
      (α_ (Ebimod k m l) (Ebimod k m j) M).hom) ≫
    ((α_ (Ebimod k m i) (Ebimod k m l) (Ebimod k m j ≫ M)).inv ≫
      tauGlobal i l ▷ (Ebimod k m j ≫ M) ≫
        (α_ (Ebimod k m l) (Ebimod k m i) (Ebimod k m j ≫ M)).hom) ≫
    Ebimod k m l ◁ ((α_ (Ebimod k m i) (Ebimod k m j) M).inv ≫ tauGlobal i j ▷ M ≫
      (α_ (Ebimod k m j) (Ebimod k m i) M).hom)

variable {i j l : Fin n} {μ μl μi μj μjl μil μij ν : WeakComp n m}

omit [IsDomain k] in
lemma pieceMap_eq_of_square {X Y : AA k n m ⟶ RR k m} {f : X ⟶ Y} {w : WeakComp n m}
    {P Q : Rinv k m (L w) ⟶ RR k m} {e : piece X w ≅ P} {e' : piece Y w ≅ Q} {g : P ⟶ Q}
    (h : pieceMap f w ≫ e'.hom = e.hom ≫ g) : pieceMap f w = e.hom ≫ g ≫ e'.inv := by
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [IsDomain k] in
lemma pieceMap_comp3 {X Y Z W : AA k n m ⟶ RR k m} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (w : WeakComp n m) : pieceMap (f ≫ g ≫ h) w = pieceMap f w ≫ pieceMap g w ≫ pieceMap h w := by
  rw [pieceMap_comp, pieceMap_comp]

/-- **The first composite on a weight piece** (all intermediate weights exist). -/
theorem piece_LHSg (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (b1 : CatSW.StepRel i μ μi) (b2 : CatSW.StepRel j μi μij)
    (b3 : CatSW.StepRel l μij ν) (c1 : CatSW.StepRel i μl μil) (c2 : CatSW.StepRel l μi μil)
    (c3 : CatSW.StepRel j μil ν) (M : AA k n m ⟶ RR k m) :
    pieceMap (LHSg i j l M) ν = (pieceIso3 a1 a2 a3 M).hom ≫
      braidLHS a1 a2 a3 b1 b2 b3 c1 c2 c3 (piece M μ) ≫ (pieceIso3 b1 b2 b3 M).inv := by
  rw [LHSg, pieceMap_comp3,
    pieceMap_eq_of_square (piece_crossLeft a1 a2 a3 c1 c3 M),
    pieceMap_eq_of_square (piece_crossRight c3 a1 c1 b1 c2 M),
    pieceMap_eq_of_square (piece_crossLeft b1 c2 c3 b2 b3 M)]
  simp only [braidLHS, Category.assoc, Iso.inv_hom_id_assoc]

/-- **The second composite on a weight piece** (all intermediate weights exist). -/
theorem piece_RHSg (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (b1 : CatSW.StepRel i μ μi) (b2 : CatSW.StepRel j μi μij)
    (b3 : CatSW.StepRel l μij ν) (d1 : CatSW.StepRel j μ μj) (d2 : CatSW.StepRel l μj μjl)
    (d3 : CatSW.StepRel i μj μij) (M : AA k n m ⟶ RR k m) :
    pieceMap (RHSg i j l M) ν = (pieceIso3 a1 a2 a3 M).hom ≫
      braidRHS a1 a2 a3 b1 b2 b3 d1 d2 d3 (piece M μ) ≫ (pieceIso3 b1 b2 b3 M).inv := by
  rw [RHSg, pieceMap_comp3,
    pieceMap_eq_of_square (piece_crossRight a3 a1 a2 d1 d2 M),
    pieceMap_eq_of_square (piece_crossLeft d1 d2 a3 d3 b3 M),
    pieceMap_eq_of_square (piece_crossRight b3 d1 d3 b1 b2 M)]
  simp only [braidRHS, Category.assoc, Iso.inv_hom_id_assoc]

/-- The first composite vanishes on the piece `ν` when `μ + α_l + α_i` is not a weak
composition. -/
theorem piece_LHSg_zero (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (h : μl.1 i.succ = 0) (M : AA k n m ⟶ RR k m) :
    pieceMap (LHSg i j l M) ν = 0 := by
  have hz : IsZero (piece (Ebimod k m j ≫ (Ebimod k m i ≫ (Ebimod k m l ≫ M))) ν) := by
    apply isZero_piece3_of
    intro w0 w1 w2 t1 t2 t3
    have e : w0 = μ := ofComp_injective (by
      have e1 := ofComp_chain t1 t2 t3
      have e2 := ofComp_chain a1 a2 a3
      calc ofComp w0 = ofComp ν - (α l + α i + α j) := by rw [e1]; abel
        _ = ofComp μ := by rw [e2]; abel)
    subst e
    obtain rfl := Vmn.StepRel.right_unique (i := l) (μ := w0) t1 a1
    have := t2.pos
    omega
  rw [LHSg, pieceMap_comp3]
  convert zero_comp using 2
  exact hz.eq_of_tgt _ _

/-- The second composite vanishes on the piece `ν` when `μ + α_j` is not a weak composition. -/
theorem piece_RHSg_zero (a1 : CatSW.StepRel l μ μl) (a2 : CatSW.StepRel j μl μjl)
    (a3 : CatSW.StepRel i μjl ν) (h : μ.1 j.succ = 0) (M : AA k n m ⟶ RR k m) :
    pieceMap (RHSg i j l M) ν = 0 := by
  have hz : IsZero (piece (Ebimod k m i ≫ (Ebimod k m l ≫ (Ebimod k m j ≫ M))) ν) := by
    apply isZero_piece3_of
    intro w0 w1 w2 t1 t2 t3
    have e : w0 = μ := ofComp_injective (by
      have e1 := ofComp_chain t1 t2 t3
      have e2 := ofComp_chain a1 a2 a3
      calc ofComp w0 = ofComp ν - (α j + α l + α i) := by rw [e1]; abel
        _ = ofComp μ := by rw [e2]; abel)
    subst e
    have := t1.pos
    omega
  rw [RHSg, pieceMap_comp3]
  convert zero_comp using 2
  exact hz.eq_of_tgt _ _

end Global


/-! ### The global braid relations -/

section GlobalBraid

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j l : Fin n}

omit [IsDomain k] in
lemma pieceMap_sub'' {X Y : AA k n m ⟶ RR k m} (f g : X ⟶ Y) (w : WeakComp n m) :
    pieceMap (f - g) w = pieceMap f w - pieceMap g w :=
  (pieceFunctor (fun μ : WeakComp n m => Rinv k m (L μ)) (RR k m) w).map_sub

/-- Source and target of the braid relation sit over the same weight. -/
lemma bottom_eq {μ μ' μ1 μ2 μ1' μ2' ν : WeakComp n m} (a1 : CatSW.StepRel l μ μ1)
    (a2 : CatSW.StepRel j μ1 μ2) (a3 : CatSW.StepRel i μ2 ν) (b1 : CatSW.StepRel i μ' μ1')
    (b2 : CatSW.StepRel j μ1' μ2') (b3 : CatSW.StepRel l μ2' ν) : μ' = μ :=
  ofComp_injective (by
    have e1 := ofComp_chain a1 a2 a3
    have e2 := ofComp_chain b1 b2 b3
    calc ofComp μ' = ofComp ν - (α i + α j + α l) := by rw [e2]; abel
      _ = ofComp μ := by rw [e1]; abel)

/-- **(R3)(3), zero right-hand side, globally**: `LHSg = RHSg` unless `i = l`, `|i - j| = 1`. -/
theorem braid_zero_global (h : braidConst i j l = 0) (M : AA k n m ⟶ RR k m) :
    LHSg i j l M = RHSg i j l M := by
  apply GrBimod.hom_ext_piece
  intro ν
  rcases piece3_cases (a := i) (b := j) (c := l) M ν with hz | ⟨μ, μl, μjl, a1, a2, a3⟩
  · exact hz.eq_of_src _ _
  rcases piece3_cases (a := l) (b := j) (c := i) M ν with hz | ⟨μ', μi, μij, b1, b2, b3⟩
  · exact hz.eq_of_tgt _ _
  obtain rfl : μ = μ' := (bottom_eq a1 a2 a3 b1 b2 b3).symm
  by_cases hil : μl.1 i.succ = 0
  · obtain ⟨rfl, hj, -⟩ := succ_of_missing a1 a2 a3 b1 hil
    rw [braidConst, ite_eq_left ⟨rfl, hj⟩] at h
    exact absurd h one_ne_zero
  by_cases hj : μ.1 j.succ = 0
  · obtain ⟨rfl, hi, -⟩ := pred_of_missing a1 a2 b1 b2 hj
    rw [braidConst, ite_eq_right (by omega), ite_eq_left ⟨rfl, hi⟩] at h
    exact absurd h (by decide)
  obtain ⟨μil, c1⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hil)
  have c1' : CatSW.StepRel i μl μil := c1
  have c2 : CatSW.StepRel l μi μil := step_of_ofComp (by
    rw [ofComp_step c1', ofComp_step a1, ofComp_step b1]; abel)
  have c3 : CatSW.StepRel j μil ν := step_of_ofComp (by
    rw [ofComp_step a3, ofComp_step a2, ofComp_step c1']; abel)
  obtain ⟨μj, d1⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hj)
  have d1' : CatSW.StepRel j μ μj := d1
  have d2 : CatSW.StepRel l μj μjl := step_of_ofComp (by
    rw [ofComp_step a2, ofComp_step a1, ofComp_step d1']; abel)
  have d3 : CatSW.StepRel i μj μij := step_of_ofComp (by
    rw [ofComp_step b2, ofComp_step b1, ofComp_step d1']; abel)
  rw [piece_LHSg a1 a2 a3 b1 b2 b3 c1' c2 c3, piece_RHSg a1 a2 a3 b1 b2 b3 d1' d2 d3,
    localBraid_zero a1 a2 a3 b1 b2 b3 h c1' c2 c3 d1' d2 d3]

/-- **(R3)(3) for `i = l`, `j = i + 1`, globally**: `LHSg - RHSg = 1`. -/
theorem braid_succ_global (hup : (j : ℕ) = i + 1) (M : AA k n m ⟶ RR k m) :
    LHSg i j i M - RHSg i j i M = 𝟙 _ := by
  apply GrBimod.hom_ext_piece
  intro ν
  rw [pieceMap_sub'', pieceMap_id]
  rcases piece3_cases (a := i) (b := j) (c := i) M ν with hz | ⟨μ, μi, μij, a1, a2, a3⟩
  · exact hz.eq_of_src _ _
  by_cases hj : μ.1 j.succ = 0
  · obtain ⟨-, hi, -⟩ := pred_of_missing a1 a2 a1 a2 hj
    omega
  obtain ⟨μj, d1⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hj)
  have d1' : CatSW.StepRel j μ μj := d1
  have d2 : CatSW.StepRel i μj μij := step_of_ofComp (by
    rw [ofComp_step a2, ofComp_step a1, ofComp_step d1']; abel)
  by_cases hil : μi.1 i.succ = 0
  · obtain ⟨-, -, h1⟩ := succ_of_missing a1 a2 a3 a1 hil
    rw [piece_LHSg_zero a1 a2 a3 hil, piece_RHSg a1 a2 a3 a1 a2 a3 d1' d2 d2,
      localBraid_succ_bdry a1 a2 a3 d1' d2 _ hup h1]
    simp
  obtain ⟨μil, c1⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hil)
  have c1' : CatSW.StepRel i μi μil := c1
  have c3 : CatSW.StepRel j μil ν := step_of_ofComp (by
    rw [ofComp_step a3, ofComp_step a2, ofComp_step c1']; abel)
  rw [piece_LHSg a1 a2 a3 a1 a2 a3 c1' c1' c3, piece_RHSg a1 a2 a3 a1 a2 a3 d1' d2 d2,
    ← Preadditive.comp_sub, ← Preadditive.sub_comp, localBraid_succ a1 a2 a3 c1' c3 d1' d2 _ hup]
  simp

/-- **(R3)(3) for `i = l`, `j = i - 1`, globally**: `LHSg - RHSg = -1`. -/
theorem braid_pred_global (hdown : (i : ℕ) = j + 1) (M : AA k n m ⟶ RR k m) :
    LHSg i j i M - RHSg i j i M = -𝟙 _ := by
  apply GrBimod.hom_ext_piece
  intro ν
  rw [pieceMap_sub'', ← neg_one_smul k (𝟙 _), pieceMap_smul, pieceMap_id, neg_one_smul]
  rcases piece3_cases (a := i) (b := j) (c := i) M ν with hz | ⟨μ, μi, μij, a1, a2, a3⟩
  · exact hz.eq_of_src _ _
  by_cases hil : μi.1 i.succ = 0
  · obtain ⟨-, hj, -⟩ := succ_of_missing a1 a2 a3 a1 hil
    omega
  obtain ⟨μil, c1⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hil)
  have c1' : CatSW.StepRel i μi μil := c1
  have c3 : CatSW.StepRel j μil ν := step_of_ofComp (by
    rw [ofComp_step a3, ofComp_step a2, ofComp_step c1']; abel)
  by_cases hj : μ.1 j.succ = 0
  · obtain ⟨-, -, h0⟩ := pred_of_missing a1 a2 a1 a2 hj
    rw [piece_RHSg_zero a1 a2 a3 hj, piece_LHSg a1 a2 a3 a1 a2 a3 c1' c1' c3,
      localBraid_pred_bdry a1 a2 a3 c1' c3 _ hdown h0]
    simp
  obtain ⟨μj, d1⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hj)
  have d1' : CatSW.StepRel j μ μj := d1
  have d2 : CatSW.StepRel i μj μij := step_of_ofComp (by
    rw [ofComp_step a2, ofComp_step a1, ofComp_step d1']; abel)
  rw [piece_LHSg a1 a2 a3 a1 a2 a3 c1' c1' c3, piece_RHSg a1 a2 a3 a1 a2 a3 d1' d2 d2,
    ← Preadditive.comp_sub, ← Preadditive.sub_comp, localBraid_pred a1 a2 a3 c1' c3 d1' d2 _ hdown]
  simp

end GlobalBraid


/-! ### The braid relations for `DKL` -/

section Datum

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- **(R3)(3), `i = k ≠ j = i + 1`, for the Khovanov–Lauda datum**:
`τ_ji E_i ∘ E_j τ_ii ∘ τ_ij E_i - E_i τ_ij ∘ τ_ii E_j ∘ E_i τ_ji = 1`
(the field `braid_succ` of `KLExternal`, without hypothesis). -/
theorem KL_braid_succ : ∀ (i j : Fin n), j.val = i.val + 1 → ∀ M : Vcat k n m,
    (DKL k n m).τapp i j (((DKL k n m).E i).obj M) ≫
        ((DKL k n m).E j).map ((DKL k n m).τapp i i M) ≫
        (DKL k n m).τapp j i (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map ((DKL k n m).τapp j i M) ≫
        (DKL k n m).τapp i i (((DKL k n m).E j).obj M) ≫
        ((DKL k n m).E i).map ((DKL k n m).τapp i j M) = 𝟙 _ := by
  intro i j hup M
  apply ObjectProperty.hom_ext
  change LHSg i j i M.obj - RHSg i j i M.obj = 𝟙 _
  exact braid_succ_global hup M.obj

/-- **(R3)(3), `i = k ≠ j = i - 1`, for the Khovanov–Lauda datum**:
`τ_ji E_i ∘ E_j τ_ii ∘ τ_ij E_i - E_i τ_ij ∘ τ_ii E_j ∘ E_i τ_ji = -1`
(the field `braid_pred` of `KLExternal`, without hypothesis). -/
theorem KL_braid_pred : ∀ (i j : Fin n), i.val = j.val + 1 → ∀ M : Vcat k n m,
    (DKL k n m).τapp i j (((DKL k n m).E i).obj M) ≫
        ((DKL k n m).E j).map ((DKL k n m).τapp i i M) ≫
        (DKL k n m).τapp j i (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map ((DKL k n m).τapp j i M) ≫
        (DKL k n m).τapp i i (((DKL k n m).E j).obj M) ≫
        ((DKL k n m).E i).map ((DKL k n m).τapp i j M) = -𝟙 _ := by
  intro i j hdown M
  apply ObjectProperty.hom_ext
  change LHSg i j i M.obj - RHSg i j i M.obj = -𝟙 _
  exact braid_pred_global hdown M.obj

/-- **(R3)(3), all other cases, for the Khovanov–Lauda datum**:
`τ_jl E_i ∘ E_j τ_il ∘ τ_ij E_l - E_l τ_ij ∘ τ_il E_j ∘ E_i τ_jl = 0` unless `i = l` and
`|i - j| = 1` (the field `braid_zero` of `KLExternal`, without hypothesis). -/
theorem KL_braid_zero : ∀ (i j l : Fin n), ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)) →
    ∀ M : Vcat k n m,
    (DKL k n m).τapp i j (((DKL k n m).E l).obj M) ≫
        ((DKL k n m).E j).map ((DKL k n m).τapp i l M) ≫
        (DKL k n m).τapp j l (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map ((DKL k n m).τapp j l M) ≫
        (DKL k n m).τapp i l (((DKL k n m).E j).obj M) ≫
        ((DKL k n m).E l).map ((DKL k n m).τapp i j M) = 0 := by
  intro i j l hijl M
  apply ObjectProperty.hom_ext
  change LHSg i j l M.obj - RHSg i j l M.obj = 0
  rw [sub_eq_zero]
  refine braid_zero_global ?_ M.obj
  rw [braidConst, ite_eq_right (fun h => hijl ⟨h.1, Or.inl h.2⟩),
    ite_eq_right (fun h => hijl ⟨h.1, Or.inr h.2⟩)]

variable {k n m}

/-- With the braid relations proved, the external input to Theorem 5.2 reduces to the inversion
relations (R4). -/
theorem klExternal_of_R4 (sigma_iso : ∀ (i j : Fin n), i ≠ j → IsIso ((DKL k n m).σ i j))
    (rho_pos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c → ∀ M : Vcat k n m,
      (DKL k n m).wt lam M → (DKL k n m).RhoPosInvertibleAt i c M)
    (rho_neg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M : Vcat k n m,
      (DKL k n m).wt lam M → (DKL k n m).RhoNegInvertibleAt i c M) :
    KLExternal k n m where
  braid_succ := KL_braid_succ k n m
  braid_pred := KL_braid_pred k n m
  braid_zero := KL_braid_zero k n m
  sigma_iso := sigma_iso
  rho_pos := rho_pos
  rho_neg := rho_neg

end Datum

end Vmn

end CatSW
