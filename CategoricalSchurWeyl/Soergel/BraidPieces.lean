/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BraidLocal

/-!
# Weight pieces of the triple composites of global crossings

For `M : AA ⟶ RR` and a weight `ν` reached by three composable steps
`t1 : μ → μ1` (colour `c`), `t2 : μ1 → μ2` (colour `b`), `t3 : μ2 → ν` (colour `a`),
`pieceIso3 t1 t2 t3 M` identifies the weight-`ν` piece of `E_a E_b E_c M` with
`E_a(μ2){…} ⊗ E_b(μ1){…} ⊗ E_c(μ){…} ⊗ M_μ` (`EpieceIso` applied three times).

Under these identifications the global crossings acting on the first two, resp. the last two,
functors become the local crossings `crossL` (`piece_crossLeft`, `piece_crossRight`).  We also
record when such pieces vanish (`isZero_piece3_of`, `piece3_cases`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod KLLocal ringBimod Braid

section Pieces

variable {k : Type u} [CommRing k] {n m : ℕ} {a b c : Fin n} {μ μ1 μ2 ν : WeakComp n m}

/-- The iterated piece isomorphism
`(E_a ≫ E_b ≫ E_c ≫ M)_ν ≅ E_a(μ2){…} ⊗ (E_b(μ1){…} ⊗ (E_c(μ){…} ⊗ M_μ))`. -/
noncomputable def pieceIso3 (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 ν) (M : AA k n m ⟶ RR k m) :
    piece (Ebimod k m a ≫ (Ebimod k m b ≫ (Ebimod k m c ≫ M))) ν ≅
      Ep k a μ2 ν ≫ (Ep k b μ1 μ2 ≫ (Ep k c μ μ1 ≫ piece M μ)) :=
  EpieceIso t3 (Ebimod k m b ≫ (Ebimod k m c ≫ M)) ≪≫ tensorIso (Iso.refl _) (pieceIso2 t1 t2 M)

lemma pieceIso3_hom (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 ν) (M : AA k n m ⟶ RR k m) :
    (pieceIso3 t1 t2 t3 M).hom = (EpieceIso t3 (Ebimod k m b ≫ (Ebimod k m c ≫ M))).hom ≫
      Ep k a μ2 ν ◁ (pieceIso2 t1 t2 M).hom := rfl

lemma pieceIso3_hom' (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 ν) (M : AA k n m ⟶ RR k m) :
    (pieceIso3 t1 t2 t3 M).hom = (pieceIso2 t2 t3 (Ebimod k m c ≫ M)).hom ≫
      Ep k a μ2 ν ◁ Ep k b μ1 μ2 ◁ (EpieceIso t1 M).hom := by
  change _ ≫ GrBimod.whiskerLeft _ (_ ≫ GrBimod.whiskerLeft _ _) =
    (_ ≫ GrBimod.whiskerLeft _ _) ≫ GrBimod.whiskerLeft _ (GrBimod.whiskerLeft _ _)
  rw [GrBimod.whiskerLeft_comp, Category.assoc]

end Pieces


section Cross

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {x y z : Fin n}
  {w0 w μx μy μxy ν : WeakComp n m}

/-- **The crossing on the first two functors, on weight pieces**: under `pieceIso3`, the global
crossing `τ_xy E_z M` acts on the piece of weight `μxy` coming from `w0` as the local crossing
`crossL` on the first two tensor factors. -/
theorem piece_crossLeft (t : CatSW.StepRel z w0 w) (s1 : CatSW.StepRel y w μy)
    (s2 : CatSW.StepRel x μy μxy) (s3 : CatSW.StepRel x w μx) (s4 : CatSW.StepRel y μx μxy)
    (M : AA k n m ⟶ RR k m) :
    pieceMap ((α_ (Ebimod k m x) (Ebimod k m y) (Ebimod k m z ≫ M)).inv ≫
        tauGlobal x y ▷ (Ebimod k m z ≫ M) ≫
          (α_ (Ebimod k m y) (Ebimod k m x) (Ebimod k m z ≫ M)).hom) μxy ≫
        (pieceIso3 t s3 s4 M).hom =
      (pieceIso3 t s1 s2 M).hom ≫ crossL s1 s2 s3 s4 (Ep k z w0 w ≫ piece M w0) := by
  rw [pieceIso3_hom', pieceIso3_hom', ← Category.assoc, tauGlobal_piece s1 s2 s3 s4,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  rw [crossL, ← associator_naturality_right, ← whisker_exchange_assoc]
  exact (associator_inv_naturality_right_assoc _ _ _ _).symm

/-- **The crossing on the last two functors, on weight pieces**: under `pieceIso3`, the global
crossing `E_z τ_xy M` acts on the piece of weight `ν` as `E_z(μxy){…} ◁ crossL`. -/
theorem piece_crossRight (t : CatSW.StepRel z μxy ν) (s1 : CatSW.StepRel y w μy)
    (s2 : CatSW.StepRel x μy μxy) (s3 : CatSW.StepRel x w μx) (s4 : CatSW.StepRel y μx μxy)
    (M : AA k n m ⟶ RR k m) :
    pieceMap (Ebimod k m z ◁ ((α_ (Ebimod k m x) (Ebimod k m y) M).inv ≫
        tauGlobal x y ▷ M ≫ (α_ (Ebimod k m y) (Ebimod k m x) M).hom)) ν ≫
        (pieceIso3 s3 s4 t M).hom =
      (pieceIso3 s1 s2 t M).hom ≫ Ep k z μxy ν ◁ crossL s1 s2 s3 s4 (piece M w) := by
  rw [pieceIso3_hom, pieceIso3_hom, ← Category.assoc, GrAlg.whiskerLeft_def,
    EpieceIso_naturality t, Category.assoc, Category.assoc]
  congr 1
  rw [← GrAlg.whiskerLeft_def, ← Bicategory.whiskerLeft_comp, tauGlobal_piece s1 s2 s3 s4,
    Bicategory.whiskerLeft_comp]
  rfl

end Cross


/-! ### Vanishing pieces and weights -/

section Zero

variable {k : Type u} [CommRing k] {n m : ℕ} {a b c : Fin n} {ν : WeakComp n m}

/-- The piece of weight `ν` of `E_a E_b E_c M` vanishes unless `ν` is reached from some weight by
steps of colours `c`, `b`, `a`. -/
theorem isZero_piece3_of (M : AA k n m ⟶ RR k m)
    (h : ∀ w0 w1 w2 : WeakComp n m, CatSW.StepRel c w0 w1 → CatSW.StepRel b w1 w2 →
      CatSW.StepRel a w2 ν → False) :
    IsZero (piece (Ebimod k m a ≫ (Ebimod k m b ≫ (Ebimod k m c ≫ M))) ν) := by
  by_cases h3 : ν.1 a.castSucc = 0
  · exact isZero_piece_E _ h3
  obtain ⟨w2, t3⟩ := exists_stepRel_left_iff.2 (Nat.pos_of_ne_zero h3)
  refine IsZero.of_iso (isZero_tensor_right _ ?_) (EpieceIso t3 _)
  by_cases h2 : w2.1 b.castSucc = 0
  · exact isZero_piece_E _ h2
  obtain ⟨w1, t2⟩ := exists_stepRel_left_iff.2 (Nat.pos_of_ne_zero h2)
  refine IsZero.of_iso (isZero_tensor_right _ ?_) (EpieceIso t2 _)
  by_cases h1 : w1.1 c.castSucc = 0
  · exact isZero_piece_E _ h1
  obtain ⟨w0, t1⟩ := exists_stepRel_left_iff.2 (Nat.pos_of_ne_zero h1)
  exact (h w0 w1 w2 t1 t2 t3).elim

theorem piece3_cases (M : AA k n m ⟶ RR k m) (ν : WeakComp n m) :
    IsZero (piece (Ebimod k m a ≫ (Ebimod k m b ≫ (Ebimod k m c ≫ M))) ν) ∨
      ∃ (w0 w1 w2 : WeakComp n m) (_ : CatSW.StepRel c w0 w1) (_ : CatSW.StepRel b w1 w2),
        CatSW.StepRel a w2 ν := by
  by_cases hz : IsZero (piece (Ebimod k m a ≫ (Ebimod k m b ≫ (Ebimod k m c ≫ M))) ν)
  · exact Or.inl hz
  · refine Or.inr ?_
    by_contra hc
    exact hz (isZero_piece3_of M fun w0 w1 w2 t1 t2 t3 => hc ⟨w0, w1, w2, t1, t2, t3⟩)

end Zero

section Weights

variable {n m : ℕ} {a b c i j l : Fin n} {μ μ1 μ2 ν : WeakComp n m}

lemma ofComp_step {x : Fin n} {w w' : WeakComp n m} (t : CatSW.StepRel x w w') :
    ofComp w' = ofComp w + α x := stepRel_iff_ofComp.1 t

lemma step_of_ofComp {x : Fin n} {w w' : WeakComp n m} (h : ofComp w' = ofComp w + α x) :
    CatSW.StepRel x w w' := stepRel_iff_ofComp.2 h

lemma ofComp_chain (t1 : CatSW.StepRel c μ μ1) (t2 : CatSW.StepRel b μ1 μ2)
    (t3 : CatSW.StepRel a μ2 ν) : ofComp ν = ofComp μ + α c + α b + α a := by
  rw [ofComp_step t3, ofComp_step t2, ofComp_step t1]

/-- If `μ + α_l + α_j + α_i` is a weak composition, `μ + α_i` is one, but `μ + α_l + α_i` is
not, then `l = i`, `j = i + 1` and `μ_{i+1} = 1`. -/
lemma succ_of_missing {μl μjl μi : WeakComp n m} (a1 : CatSW.StepRel l μ μl)
    (a2 : CatSW.StepRel j μl μjl) (a3 : CatSW.StepRel i μjl ν) (b1 : CatSW.StepRel i μ μi)
    (h : μl.1 i.succ = 0) : l = i ∧ (j : ℕ) = i + 1 ∧ μ.1 i.succ = 1 := by
  have e1 := congrFun (ofComp_step a1) i.succ
  have e2 := congrFun (ofComp_step a2) i.succ
  have p1 := b1.pos
  have p3 := a3.pos
  simp only [Pi.add_apply, ofComp_apply, α_apply] at e1 e2
  have hl : i.succ = l.succ := by
    by_contra hne
    rw [ite_eq_right hne] at e1
    split_ifs at e1 <;> omega
  obtain rfl : i = l := Fin.succ_injective _ hl
  rw [ite_eq_right (castSucc_ne_succ i).symm, ite_eq_left rfl] at e1
  have hj : i.succ = j.castSucc := by
    by_contra hne
    rw [ite_eq_right hne] at e2
    split_ifs at e2 <;> omega
  refine ⟨rfl, ?_, by omega⟩
  have := congrArg Fin.val hj
  simp only [Fin.val_succ, Fin.val_castSucc] at this
  omega

/-- If `μ + α_l + α_j` and `μ + α_i + α_j` are weak compositions but `μ + α_j` is not, then
`l = i`, `i = j + 1` and `μ_i = 0`. -/
lemma pred_of_missing {μl μjl μi μij : WeakComp n m} (a1 : CatSW.StepRel l μ μl)
    (a2 : CatSW.StepRel j μl μjl) (b1 : CatSW.StepRel i μ μi) (b2 : CatSW.StepRel j μi μij)
    (h : μ.1 j.succ = 0) : l = i ∧ (i : ℕ) = j + 1 ∧ μ.1 i.castSucc = 0 := by
  have e1 := congrFun (ofComp_step b1) j.succ
  have e2 := congrFun (ofComp_step a1) j.succ
  have p1 := b2.pos
  have p2 := a2.pos
  simp only [Pi.add_apply, ofComp_apply, α_apply] at e1 e2
  have hi : j.succ = i.castSucc := by
    by_contra hne
    rw [ite_eq_right hne] at e1
    split_ifs at e1 <;> omega
  have hl : j.succ = l.castSucc := by
    by_contra hne
    rw [ite_eq_right hne] at e2
    split_ifs at e2 <;> omega
  obtain rfl : i = l := Fin.castSucc_injective _ (hi.symm.trans hl)
  refine ⟨rfl, ?_, by rw [← hi]; exact h⟩
  have := congrArg Fin.val hi
  simp only [Fin.val_succ, Fin.val_castSucc] at this
  omega

end Weights

end Vmn

end CatSW
