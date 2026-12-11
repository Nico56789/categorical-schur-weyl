/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLCrossingGlobal
public import CategoricalSchurWeyl.Soergel.VmnFunctor
public import CategoricalSchurWeyl.TwoRep.Relations

/-!
# The Khovanov–Lauda 2-representation datum on `𝒱_{m,n}` (paper, §5.2, Theorem 5.2)

* `τKL := tauGlobal`, `DKL := D τKL : KMData k (Fin n) (Wt n) (Vcat k n m)`, `ΦKL := Φ τKL`
  (with its monoidal structure, Proposition 6.4).
* Local relations between the dots and the local crossings (`local_*`), proved on the basis
  `ξ_i^a ⊗ ξ_j^b` from the paper's formulas, and (for `i = j`) through the Demazure operator.
* Global relations between `xGlobal` and `tauGlobal` (`tau_*`), from the local ones and the
  matrix description of `tauGlobal` (`incl_tauGlobal`).
* The quiver Hecke relations (R3)(1), (2) for `DKL`.
* `KLExternal` : the remaining fields of `KMData.IsTwoRep` (the braid relations (R3)(3) and the
  inversion relations (R4)), an external input ([KL3, Theorem 6.13], [KLerratum], [Br]).
* **Theorem 5.2** (`KL_isTwoRep`): `KLExternal → DKL.IsTwoRep α pairing`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod KLLocal ringBimod

section Lin

variable {k : Type u} [CommRing k] {A B : GrAlg k} {M N : A ⟶ B}

@[simp] lemma sub₂_toLin (f g : M ⟶ N) : (f - g).toLin = f.toLin - g.toLin := rfl

@[simp] lemma neg₂_toLin (f : M ⟶ N) : (-f).toLin = -f.toLin := rfl

end Lin

/-! ### Local relations (unshifted bimodules) -/

section LocalRel

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j : Fin n}
  {μ μi μj μij : WeakComp n m}

lemma colour_cases (hij : i ≠ j) :
    ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := by
  have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  omega

/-- (R3)(1), first equality, locally (`i ≠ j`): `crossing ∘ (ξ_i ⊗ 1) = (1 ⊗ ξ_i) ∘ crossing`. -/
theorem local_dot_cross_left (hij : i ≠ j) (s1 : CatSW.StepRel j μ μj)
    (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi) (s4 : CatSW.StepRel j μi μij) :
    dotE s2 ▷ CatSW.Bim k μ μj ≫ crossLocal k s1 s2 s3 s4 =
      crossLocal k s1 s2 s3 s4 ≫ CatSW.Bim k μi μij ◁ dotE s3 := by
  apply KLCross.hom_ext_basis s1 s2
  intro a b
  rcases colour_cases hij with hfar | hup | hdown
  · simp only [crossLocal_far s1 s2 s3 s4 hfar, GrAlg.comp₂_toLin_apply,
      GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE,
      KLCross.crossFar_tmul]
  · simp only [crossLocal_up s1 s2 s3 s4 hup, GrAlg.comp₂_toLin_apply,
      GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE,
      KLCross.crossUp_tmul, map_neg]
  · simp only [crossLocal_down s1 s2 s3 s4 hdown, GrAlg.comp₂_toLin_apply,
      GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE,
      KLCross.crossDown_tmul, map_sub]

/-- (R3)(1), second equality, locally (`i ≠ j`): `(ξ_j ⊗ 1) ∘ crossing = crossing ∘ (1 ⊗ ξ_j)`. -/
theorem local_dot_cross_right (hij : i ≠ j) (s1 : CatSW.StepRel j μ μj)
    (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi) (s4 : CatSW.StepRel j μi μij) :
    crossLocal k s1 s2 s3 s4 ≫ dotE s4 ▷ CatSW.Bim k μ μi =
      CatSW.Bim k μj μij ◁ dotE s1 ≫ crossLocal k s1 s2 s3 s4 := by
  apply KLCross.hom_ext_basis s1 s2
  intro a b
  rcases colour_cases hij with hfar | hup | hdown
  · simp only [crossLocal_far s1 s2 s3 s4 hfar, GrAlg.comp₂_toLin_apply,
      GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE,
      KLCross.crossFar_tmul]
  · simp only [crossLocal_up s1 s2 s3 s4 hup, GrAlg.comp₂_toLin_apply,
      GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE,
      KLCross.crossUp_tmul, map_neg]
  · simp only [crossLocal_down s1 s2 s3 s4 hdown, GrAlg.comp₂_toLin_apply,
      GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE,
      KLCross.crossDown_tmul, map_sub]

/-- (R3)(2), locally, `|i - j| > 1`: `τ_ji τ_ij = 1`. -/
theorem local_cross_sq_far (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) :
    crossLocal k s1 s2 s3 s4 ≫ crossLocal k s3 s4 s1 s2 = 𝟙 _ := by
  apply KLCross.hom_ext_basis s1 s2
  intro a b
  rw [crossLocal_far s1 s2 s3 s4 hfar, crossLocal_far s3 s4 s1 s2 (by omega)]
  simp only [GrAlg.comp₂_toLin_apply, KLCross.crossFar_tmul, GrAlg.id₂_toLin, LinearMap.id_apply]

/-- (R3)(2), locally, `j = i + 1`: `τ_ji τ_ij = x_i E_j - E_i x_j`. -/
theorem local_cross_sq_succ (hup : (j : ℕ) = i + 1)
    (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) :
    crossLocal k s1 s2 s3 s4 ≫ crossLocal k s3 s4 s1 s2 =
      dotE s2 ▷ CatSW.Bim k μ μj - CatSW.Bim k μj μij ◁ dotE s1 := by
  apply KLCross.hom_ext_basis s1 s2
  intro a b
  rw [crossLocal_up s1 s2 s3 s4 hup, crossLocal_down s3 s4 s1 s2 hup]
  simp only [GrAlg.comp₂_toLin_apply, KLCross.crossUp_tmul, KLCross.crossDown_tmul, map_neg,
    sub₂_toLin, LinearMap.sub_apply, GrAlg.whiskerRight_toLin_tmul,
    GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE, neg_sub]

/-- (R3)(2), locally, `j = i - 1`: `τ_ji τ_ij = E_i x_j - x_i E_j`. -/
theorem local_cross_sq_pred (hdown : (i : ℕ) = j + 1)
    (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) :
    crossLocal k s1 s2 s3 s4 ≫ crossLocal k s3 s4 s1 s2 =
      CatSW.Bim k μj μij ◁ dotE s1 - dotE s2 ▷ CatSW.Bim k μ μj := by
  apply KLCross.hom_ext_basis s1 s2
  intro a b
  rw [crossLocal_down s1 s2 s3 s4 hdown, crossLocal_up s3 s4 s1 s2 hdown]
  simp only [GrAlg.comp₂_toLin_apply, KLCross.crossUp_tmul, KLCross.crossDown_tmul,
    map_sub, sub₂_toLin, LinearMap.sub_apply, GrAlg.whiskerRight_toLin_tmul,
    GrAlg.whiskerLeft_toLin_tmul, KLCross.dotE_zE]
  abel

omit [IsDomain k] in
/-- For `j = i + 1` and `μ_{i+1} = 0` (so that `μ + α_i` is not a weak composition), the two dots
agree on `E_i(μ+α_j) ⊗ E_j(μ)`: the variables `ξ_i` and `ξ_j` coincide and form a one-element
block of `L(μ+α_j)`, so `ξ_i` moves across the tensor sign. -/
theorem local_dots_eq_of_zero (hup : (j : ℕ) = i + 1) (s1 : CatSW.StepRel j μ μj)
    (s2 : CatSW.StepRel i μj μij) (h0 : μ.1 i.succ = 0) :
    dotE s2 ▷ CatSW.Bim k μ μj = CatSW.Bim k μj μij ◁ dotE s1 := by
  have hij : i.succ = j.castSucc := Fin.ext (by simp; omega)
  have hcard : (blockOf (L μj) s2.q).card = 1 := by
    have := s2.card_Yb
    rw [StepRel.Yb, hij, s1.1, ← hij, h0] at this
    exact this
  have hb : blockOf (L μj) s2.q = {s2.q} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    have hq : s2.q ∈ blockOf (L μj) s2.q := self_mem_blockOf _ _
    rw [ha, Finset.mem_singleton] at hq
    rw [ha, hq]
  have hmem : (X s2.q : MvPolynomial (Fin m) k) ∈ invariants k m (L μj) := by
    have := esymmOn_blockOf_mem_invariants (k := k) (L μj) s2.q 1
    rwa [hb, esymmOn_singleton_one] at this
  have hq : s2.q = s1.q := by
    apply Fin.ext
    have hne : ¬ ((i : ℕ) + 1 = (j : ℕ) + 1) := by omega
    rw [s2.q_val, s1.q_val, s1.psum]
    simp only [hne, ↓reduceIte, add_zero]
    rw [hup,
      show (i : ℕ) + 1 + 1 = (i.succ : ℕ) + 1 by simp, partialSumNat_succ_of_lt, h0]
    simp
  apply GrAlg.hom₂_ext_comp
  intro x y
  rw [GrAlg.whiskerRight_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul]
  have e1 : (dotE s2).toLin x = (CatSW.Bim k μj μij).ract (Rinv.mk _ hmem) x :=
    ringBimod.ext (by rw [val_dotE, val_ract, Rinv.coe_mk, mul_comm])
  have e2 : (CatSW.Bim k μ μj).lact (Rinv.mk _ hmem) y = (dotE s1).toLin y :=
    ringBimod.ext (by rw [val_dotE, val_lact, Rinv.coe_mk, hq])
  rw [e1, GrBimod.tmul_ract, e2]

/-! #### The case `i = j` (nil-Hecke relations), through the Demazure operator -/

section Diag

variable (s1 : CatSW.StepRel i μ μi) (s2 : CatSW.StepRel i μi μij)

lemma multT_crossDiag (t : (CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi).carrier) :
    (KLCross.multT μ μi μij).toLin ((KLCross.crossDiag s1 s2).toLin t) =
      (KLCross.dem s1 s2).toLin ((KLCross.multT μ μi μij).toLin t) := by
  obtain ⟨t', ht'⟩ := KLCross.multT_surjective (k := k) s2
    ((KLCross.dem s1 s2).toLin ((KLCross.multT μ μi μij).toLin t))
  have : (KLCross.crossDiag s1 s2).toLin t = t' := by
    rw [KLCross.crossDiag, KLCross.factor_apply (t := t')]
    · rfl
    · rw [ht']; rfl
  rw [this, ht']

omit [IsDomain k] in
lemma val_multT_dotLeft (t : (CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi).carrier) :
    val ((KLCross.multT μ μi μij).toLin ((dotE s2 ▷ CatSW.Bim k μ μi).toLin t)) =
      X s2.q * val ((KLCross.multT μ μi μij).toLin t) := by
  induction t using tensor_induction with
  | tmul x y =>
    rw [GrAlg.whiskerRight_toLin_tmul, KLCross.val_multT_tmul, KLCross.val_multT_tmul, val_dotE,
      mul_assoc]
  | add x y hx hy => rw [map_add, map_add, val_add, hx, hy, map_add, val_add, mul_add]
  | zero => rw [map_zero, map_zero, val_zero, mul_zero]

omit [IsDomain k] in
lemma val_multT_dotRight (t : (CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi).carrier) :
    val ((KLCross.multT μ μi μij).toLin ((CatSW.Bim k μi μij ◁ dotE s1).toLin t)) =
      X s1.q * val ((KLCross.multT μ μi μij).toLin t) := by
  induction t using tensor_induction with
  | tmul x y =>
    rw [GrAlg.whiskerLeft_toLin_tmul, KLCross.val_multT_tmul, KLCross.val_multT_tmul, val_dotE]
    ring
  | add x y hx hy => rw [map_add, map_add, val_add, hx, hy, map_add, val_add, mul_add]
  | zero => rw [map_zero, map_zero, val_zero, mul_zero]

lemma val_multT_crossDiag (t : (CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi).carrier) :
    val ((KLCross.multT μ μi μij).toLin ((KLCross.crossDiag s1 s2).toLin t)) =
      divDiff s1.q s2.q (val ((KLCross.multT μ μi μij).toLin t)) := by
  rw [multT_crossDiag]; rfl

include s1 s2 in
/-- Two endomorphisms of `E_i(μ+α_i) ⊗ E_i(μ)` agree if they agree after multiplication into
`R^C` (which is injective). -/
lemma diag_ext {φ ψ : CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi ⟶ CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi}
    (h : ∀ t, val ((KLCross.multT μ μi μij).toLin (φ.toLin t)) =
      val ((KLCross.multT μ μi μij).toLin (ψ.toLin t))) : φ = ψ := by
  apply GrBimod.hom_ext
  apply LinearMap.ext
  intro t
  exact KLCross.multT_injective s2 (KLCross.diag_sameBlock s1 s2) (ringBimod.ext (h t))

lemma divDiff_X_mul_left {a b : Fin m} (hab : a ≠ b) (f : MvPolynomial (Fin m) k) :
    divDiff a b (X b * f) = f + X a * divDiff a b f := by
  apply divDiff_eq hab
  rw [map_mul, rename_X, Equiv.swap_apply_right]
  linear_combination (X a) * divDiff_spec a b f

lemma divDiff_X_mul_right {a b : Fin m} (hab : a ≠ b) (f : MvPolynomial (Fin m) k) :
    divDiff a b (X a * f) = X b * divDiff a b f - f := by
  apply divDiff_eq hab
  rw [map_mul, rename_X, Equiv.swap_apply_left]
  linear_combination (X b) * divDiff_spec a b f

lemma divDiff_divDiff {a b : Fin m} (hab : a ≠ b) (f : MvPolynomial (Fin m) k) :
    divDiff a b (divDiff a b f) = 0 := by
  have hinv : ∀ g : MvPolynomial (Fin m) k,
      rename (Equiv.swap a b) (rename (Equiv.swap a b) g) = g := fun g => by
    rw [rename_rename]
    have : (⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap a b)) = id := by
      funext x; simp
    rw [this, rename_id_apply]
  have hsym : rename (Equiv.swap a b) (divDiff a b f) = divDiff a b f := by
    apply mul_left_cancel₀ (X_sub_X_ne_zero (k := k) hab)
    have e := congrArg (rename (Equiv.swap a b)) (divDiff_spec a b f)
    rw [map_mul, map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
      map_sub, hinv] at e
    rw [divDiff_spec]
    linear_combination -e
  apply divDiff_eq hab
  rw [hsym, mul_zero, sub_self]

/-- (R3)(1), `i = j`, locally: `τ ∘ (ξ ⊗ 1) - (1 ⊗ ξ) ∘ τ = 1`. -/
theorem local_dot_cross_left_self :
    dotE s2 ▷ CatSW.Bim k μ μi ≫ KLCross.crossDiag s1 s2 -
      KLCross.crossDiag s1 s2 ≫ CatSW.Bim k μi μij ◁ dotE s1 = 𝟙 _ := by
  apply diag_ext s1 s2
  intro t
  rw [sub₂_toLin, LinearMap.sub_apply, map_sub, val_sub, GrAlg.comp₂_toLin_apply,
    GrAlg.comp₂_toLin_apply, val_multT_crossDiag, val_multT_dotLeft, val_multT_dotRight,
    val_multT_crossDiag, divDiff_X_mul_left (KLCross.diag_q_ne s1 s2), GrAlg.id₂_toLin,
    LinearMap.id_apply]
  ring

/-- (R3)(1), `i = j`, locally: `(ξ ⊗ 1) ∘ τ - τ ∘ (1 ⊗ ξ) = 1`. -/
theorem local_dot_cross_right_self :
    KLCross.crossDiag s1 s2 ≫ dotE s2 ▷ CatSW.Bim k μ μi -
      CatSW.Bim k μi μij ◁ dotE s1 ≫ KLCross.crossDiag s1 s2 = 𝟙 _ := by
  apply diag_ext s1 s2
  intro t
  rw [sub₂_toLin, LinearMap.sub_apply, map_sub, val_sub, GrAlg.comp₂_toLin_apply,
    GrAlg.comp₂_toLin_apply, val_multT_crossDiag, val_multT_dotLeft, val_multT_dotRight,
    val_multT_crossDiag, divDiff_X_mul_right (KLCross.diag_q_ne s1 s2), GrAlg.id₂_toLin,
    LinearMap.id_apply]
  ring

/-- (R3)(2), `i = j`, locally: `τ² = 0`. -/
theorem local_cross_sq_self :
    KLCross.crossDiag (k := k) s1 s2 ≫ KLCross.crossDiag s1 s2 = 0 := by
  apply diag_ext s1 s2
  intro t
  rw [GrAlg.comp₂_toLin_apply, val_multT_crossDiag, val_multT_crossDiag,
    divDiff_divDiff (k := k) (KLCross.diag_q_ne s1 s2), zero₂_toLin, LinearMap.zero_apply, map_zero,
    val_zero]

end Diag

end LocalRel

/-! ### Shifted local relations -/

section ShiftRel

variable {k : Type u} [CommRing k] {n m : ℕ} {A B B' C : GrAlg k}

lemma shift2_comp_sub_comp {B'' : GrAlg k} {X : A ⟶ B} {Y : B ⟶ C} {X' : A ⟶ B'} {Y' : B' ⟶ C}
    {X₁ : A ⟶ B''} {Y₁ : B'' ⟶ C} (s t s' t' s₁ t₁ : ℤ)
    (φ1 : X ≫ Y ⟶ X' ≫ Y') (ψ1 : X' ≫ Y' ⟶ X ≫ Y) (φ2 : X ≫ Y ⟶ X₁ ≫ Y₁)
    (ψ2 : X₁ ≫ Y₁ ⟶ X ≫ Y) :
    shift2 s t s' t' φ1 ≫ shift2 s' t' s t ψ1 - shift2 s t s₁ t₁ φ2 ≫ shift2 s₁ t₁ s t ψ2 =
      shift2 s t s t (φ1 ≫ ψ1 - φ2 ≫ ψ2) := by
  rw [shift2_comp, shift2_comp, shift2_sub]

/-- Transfer of an identity between unshifted 2-morphisms to their shifted versions (which are the
same maps on elements). -/
lemma shift_transfer {X : A ⟶ B} {Y : B ⟶ C} {X' : A ⟶ B'} {Y' : B' ⟶ C} {s t s' t' : ℤ}
    {φ ψ : sh X s ≫ sh Y t ⟶ sh X' s' ≫ sh Y' t'} (φ0 ψ0 : X ≫ Y ⟶ X' ≫ Y')
    (h1 : ∀ z : (sh X s ≫ sh Y t).carrier, φ.toLin z = φ0.toLin z)
    (h2 : ∀ z : (sh X s ≫ sh Y t).carrier, ψ.toLin z = ψ0.toLin z) (h : φ0 = ψ0) : φ = ψ :=
  GrBimod.hom_ext (LinearMap.ext fun z =>
    (h1 z).trans ((congrArg (fun f => f.toLin z) h).trans (h2 z).symm))

variable [IsDomain k] {i j : Fin n} {μ μi μj μij : WeakComp n m}

omit [IsDomain k] in
/-- The shifted dot on the left factor is the shift of the unshifted one. -/
lemma dotShift_whiskerRight {Z : GrAlg k} {ν : WeakComp n m} (hs : StepRel i μ ν)
    (Y : Rinv k m (L μ) ⟶ Z) (t : ℤ) :
    dotShift (k := k) hs ▷ sh Y t =
      shift2 (X := CatSW.Bim k μ ν) (X' := CatSW.Bim k μ ν) (Y := Y) (Y' := Y)
        ((μ.1 i.succ : ℤ) - 1) t ((μ.1 i.succ : ℤ) - 1) t (dotE hs ▷ Y) :=
  (shift2_whiskerRight _ _ _).symm

omit [IsDomain k] in
/-- The shifted dot on the right factor is the shift of the unshifted one. -/
lemma dotShift_whiskerLeft {Z : GrAlg k} {ν : WeakComp n m} (hs : StepRel i μ ν)
    (X : Z ⟶ Rinv k m (L ν)) (s : ℤ) :
    sh X s ◁ dotShift (k := k) hs =
      shift2 (X := X) (X' := X) (Y := CatSW.Bim k μ ν) (Y' := CatSW.Bim k μ ν)
        s ((μ.1 i.succ : ℤ) - 1) s ((μ.1 i.succ : ℤ) - 1) (X ◁ dotE hs) :=
  (shift2_whiskerLeft _ _ _).symm

lemma crossShift_eq (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (s3 : StepRel i μ μi)
    (s4 : StepRel j μi μij) :
    crossShift (k := k) s1 s2 s3 s4 =
      shift2 (X := CatSW.Bim k μj μij) (Y := CatSW.Bim k μ μj) (X' := CatSW.Bim k μi μij)
        (Y' := CatSW.Bim k μ μi) ((μj.1 i.succ : ℤ) - 1) ((μ.1 j.succ : ℤ) - 1)
        ((μi.1 j.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1) (crossLocal k s1 s2 s3 s4) := rfl

theorem shift_dot_cross_left (hij : i ≠ j) (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) :
    dotShift (k := k) s2 ▷ Ep k j μ μj ≫ crossShift s1 s2 s3 s4 =
      crossShift s1 s2 s3 s4 ≫ Ep k j μi μij ◁ dotShift (k := k) s3 := by
  rw [dotShift_whiskerRight, dotShift_whiskerLeft, crossShift_eq]
  exact (shift2_comp _ _ _ _ _ _ _ _).trans ((congrArg _ (local_dot_cross_left hij s1 s2 s3 s4)).trans
    (shift2_comp _ _ _ _ _ _ _ _).symm)

theorem shift_dot_cross_right (hij : i ≠ j) (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) :
    crossShift (k := k) s1 s2 s3 s4 ≫ dotShift (k := k) s4 ▷ Ep k i μ μi =
      Ep k i μj μij ◁ dotShift (k := k) s1 ≫ crossShift s1 s2 s3 s4 := by
  rw [dotShift_whiskerRight, dotShift_whiskerLeft, crossShift_eq]
  exact (shift2_comp _ _ _ _ _ _ _ _).trans ((congrArg _ (local_dot_cross_right hij s1 s2 s3 s4)).trans
    (shift2_comp _ _ _ _ _ _ _ _).symm)

theorem shift_cross_sq_far (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (s1 : StepRel j μ μj)
    (s2 : StepRel i μj μij) (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) :
    crossShift (k := k) s1 s2 s3 s4 ≫ crossShift s3 s4 s1 s2 = 𝟙 _ := by
  rw [crossShift_eq, crossShift_eq]
  exact (shift2_comp _ _ _ _ _ _ _ _).trans ((congrArg _ (local_cross_sq_far hfar s1 s2 s3 s4)).trans
    (shift2_id _ _))

theorem shift_cross_sq_succ (hup : (j : ℕ) = i + 1) (s1 : StepRel j μ μj)
    (s2 : StepRel i μj μij) (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) :
    crossShift (k := k) s1 s2 s3 s4 ≫ crossShift s3 s4 s1 s2 =
      dotShift (k := k) s2 ▷ Ep k j μ μj - Ep k i μj μij ◁ dotShift (k := k) s1 := by
  rw [crossShift_eq, crossShift_eq, dotShift_whiskerRight, dotShift_whiskerLeft]
  exact (shift2_comp _ _ _ _ _ _ _ _).trans ((congrArg _ (local_cross_sq_succ hup s1 s2 s3 s4)).trans
    (shift2_sub _ _ _ _ _ _))

theorem shift_cross_sq_pred (hdown : (i : ℕ) = j + 1) (s1 : StepRel j μ μj)
    (s2 : StepRel i μj μij) (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) :
    crossShift (k := k) s1 s2 s3 s4 ≫ crossShift s3 s4 s1 s2 =
      Ep k i μj μij ◁ dotShift (k := k) s1 - dotShift (k := k) s2 ▷ Ep k j μ μj := by
  rw [crossShift_eq, crossShift_eq, dotShift_whiskerRight, dotShift_whiskerLeft]
  exact (shift2_comp _ _ _ _ _ _ _ _).trans
    ((congrArg _ (local_cross_sq_pred hdown s1 s2 s3 s4)).trans (shift2_sub _ _ _ _ _ _))

omit [IsDomain k] in
theorem shift_dots_eq_of_zero (hup : (j : ℕ) = i + 1) (s1 : StepRel j μ μj)
    (s2 : StepRel i μj μij) (h0 : μ.1 i.succ = 0) :
    dotShift (k := k) s2 ▷ Ep k j μ μj - Ep k i μj μij ◁ dotShift (k := k) s1 = 0 := by
  rw [dotShift_whiskerRight, dotShift_whiskerLeft]
  exact (shift2_sub _ _ _ _ _ _).symm.trans
    ((congrArg _ (sub_eq_zero.2 (local_dots_eq_of_zero hup s1 s2 h0))).trans (shift2_zero _ _ _ _))

section Diag

variable (s1 : CatSW.StepRel i μ μi) (s2 : CatSW.StepRel i μi μij)

theorem shift_dot_cross_left_self :
    dotShift (k := k) s2 ▷ Ep k i μ μi ≫ crossShift s1 s2 s1 s2 -
      crossShift s1 s2 s1 s2 ≫ Ep k i μi μij ◁ dotShift (k := k) s1 = 𝟙 _ := by
  have hl : dotE s2 ▷ CatSW.Bim k μ μi ≫ crossLocal k s1 s2 s1 s2 -
      crossLocal k s1 s2 s1 s2 ≫ CatSW.Bim k μi μij ◁ dotE s1 = 𝟙 _ := by
    rw [crossLocal_diag]; exact local_dot_cross_left_self s1 s2
  have e1 := dotShift_whiskerRight (k := k) s2 (Bim k μ μi) ((μ.1 i.succ : ℤ) - 1)
  have e2 := dotShift_whiskerLeft (k := k) s1 (Bim k μi μij) ((μi.1 i.succ : ℤ) - 1)
  rw [e1, e2]
  exact (shift2_comp_sub_comp _ _ _ _ _ _ _ _ _ _).trans ((congrArg _ hl).trans (shift2_id _ _))

theorem shift_dot_cross_right_self :
    crossShift (k := k) s1 s2 s1 s2 ≫ dotShift (k := k) s2 ▷ Ep k i μ μi -
      Ep k i μi μij ◁ dotShift (k := k) s1 ≫ crossShift s1 s2 s1 s2 = 𝟙 _ := by
  have hl : crossLocal k s1 s2 s1 s2 ≫ dotE s2 ▷ CatSW.Bim k μ μi -
      CatSW.Bim k μi μij ◁ dotE s1 ≫ crossLocal k s1 s2 s1 s2 = 𝟙 _ := by
    rw [crossLocal_diag]; exact local_dot_cross_right_self s1 s2
  have e1 := dotShift_whiskerRight (k := k) s2 (Bim k μ μi) ((μ.1 i.succ : ℤ) - 1)
  have e2 := dotShift_whiskerLeft (k := k) s1 (Bim k μi μij) ((μi.1 i.succ : ℤ) - 1)
  rw [e1, e2]
  exact (shift2_comp_sub_comp _ _ _ _ _ _ _ _ _ _).trans ((congrArg _ hl).trans (shift2_id _ _))

theorem shift_cross_sq_self :
    crossShift (k := k) s1 s2 s1 s2 ≫ crossShift s1 s2 s1 s2 = 0 := by
  have hl : crossLocal k s1 s2 s1 s2 ≫ crossLocal k s1 s2 s1 s2 = 0 := by
    rw [crossLocal_diag]; exact local_cross_sq_self s1 s2
  exact (shift2_comp _ _ _ _ _ _ _ _).trans ((congrArg _ hl).trans (shift2_zero _ _ _ _))

end Diag

end ShiftRel

/-! ### Global relations between `xGlobal` and `tauGlobal` -/

section GlobalRel

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i j : Fin n}

/-- Given a composable pair `μ → μ+α_j → μ+α_j+α_i`, either `μ + α_i` is a weak composition (and
then the square closes), or `μ_{i+1} = 0`. -/
lemma square_or_zero {μ μj μij : WeakComp n m} (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    (∃ μi, ∃ (_ : StepRel i μ μi), StepRel j μi μij) ∨ μ.1 i.succ = 0 := by
  by_cases h : μ.1 i.succ = 0
  · exact Or.inr h
  · left
    have hp : 0 < μ.1 i.succ := Nat.pos_of_ne_zero h
    have s3 := StepRel.of_addAlpha (i := i) hp
    refine ⟨addAlpha μ i hp, s3, ?_⟩
    rw [stepRel_iff_ofComp] at s1 s2 s3 ⊢
    rw [s2, s1, s3]
    abel

/-- (R3)(1), first equality, `i ≠ j`, globally: `τ_ij ∘ x_i E_j = E_j x_i ∘ τ_ij`. -/
theorem tau_dot_left (hij : i ≠ j) :
    xGlobal i ▷ Ebimod k m j ≫ tauGlobal i j =
      tauGlobal (k := k) (m := m) i j ≫ Ebimod k m j ◁ xGlobal i := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [incl_xLeft_assoc]
  rcases square_or_zero s1 s2 with ⟨μi, s3, s4⟩ | h0
  · rw [incl_tauGlobal s1 s2 s3 s4, incl_tauGlobal_assoc s1 s2 s3 s4, incl_xRight s3 s4,
      ← Category.assoc, ← Category.assoc, ← pinchMap_comp, ← pinchMap_comp,
      shift_dot_cross_left hij s1 s2 s3 s4]
  · rw [incl_tauGlobal_eq_zero s1 s2 h0, comp_zero, incl_tauGlobal_eq_zero_assoc s1 s2 h0,
      zero_comp]

/-- (R3)(1), second equality, `i ≠ j`, globally: `x_j E_i ∘ τ_ij = τ_ij ∘ E_i x_j`. -/
theorem tau_dot_right (hij : i ≠ j) :
    tauGlobal (k := k) (m := m) i j ≫ xGlobal j ▷ Ebimod k m i =
      Ebimod k m i ◁ xGlobal j ≫ tauGlobal i j := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [incl_xRight_assoc]
  rcases square_or_zero s1 s2 with ⟨μi, s3, s4⟩ | h0
  · rw [incl_tauGlobal_assoc s1 s2 s3 s4, incl_tauGlobal s1 s2 s3 s4, incl_xLeft s3 s4,
      ← Category.assoc, ← Category.assoc, ← pinchMap_comp, ← pinchMap_comp,
      shift_dot_cross_right hij s1 s2 s3 s4]
  · rw [incl_tauGlobal_eq_zero s1 s2 h0, comp_zero, incl_tauGlobal_eq_zero_assoc s1 s2 h0,
      zero_comp]

/-- `μ + α_i` exists if `μ + α_j + α_i` does and `j ≠ i + 1`. -/
lemma pos_of_not_succ {μ μj μij : WeakComp n m} (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (h : (j : ℕ) ≠ i + 1) (hij : i ≠ j) : μ.1 i.succ ≠ 0 := by
  have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  have e := CatSW.StepRel.part_eq s1 i.succ (by simp; omega) (by simp; omega)
  have := s2.pos
  omega

/-- (R3)(2), `|i - j| > 1`, globally: `τ_ji ∘ τ_ij = 1`. -/
theorem tau_sq_far (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    tauGlobal (k := k) (m := m) i j ≫ tauGlobal j i = 𝟙 _ := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rcases square_or_zero s1 s2 with ⟨μi, s3, s4⟩ | h0
  · rw [incl_tauGlobal_assoc s1 s2 s3 s4, incl_tauGlobal s3 s4 s1 s2, ← Category.assoc,
      ← pinchMap_comp, shift_cross_sq_far hfar s1 s2 s3 s4, pinchMap_id, Category.id_comp,
      Category.comp_id]
  · exact absurd h0 (pos_of_not_succ s1 s2 (by omega) (fun h => by subst h; omega))

/-- (R3)(2), `j = i + 1`, globally: `τ_ji ∘ τ_ij = x_i E_j - E_i x_j`. -/
theorem tau_sq_succ (hup : (j : ℕ) = i + 1) :
    tauGlobal (k := k) (m := m) i j ≫ tauGlobal j i =
      xGlobal i ▷ Ebimod k m j - Ebimod k m i ◁ xGlobal j := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [Preadditive.comp_sub, incl_xLeft, incl_xRight, ← Preadditive.sub_comp, ← pinchMap_sub']
  rcases square_or_zero s1 s2 with ⟨μi, s3, s4⟩ | h0
  · rw [incl_tauGlobal_assoc s1 s2 s3 s4, incl_tauGlobal s3 s4 s1 s2, ← Category.assoc,
      ← pinchMap_comp, shift_cross_sq_succ hup s1 s2 s3 s4]
  · rw [incl_tauGlobal_eq_zero_assoc s1 s2 h0, zero_comp, shift_dots_eq_of_zero hup s1 s2 h0,
      pinchMap_zero, zero_comp]

/-- (R3)(2), `j = i - 1`, globally: `τ_ji ∘ τ_ij = E_i x_j - x_i E_j`. -/
theorem tau_sq_pred (hdown : (i : ℕ) = j + 1) :
    tauGlobal (k := k) (m := m) i j ≫ tauGlobal j i =
      Ebimod k m i ◁ xGlobal j - xGlobal i ▷ Ebimod k m j := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [Preadditive.comp_sub, incl_xLeft, incl_xRight, ← Preadditive.sub_comp, ← pinchMap_sub']
  rcases square_or_zero s1 s2 with ⟨μi, s3, s4⟩ | h0
  · rw [incl_tauGlobal_assoc s1 s2 s3 s4, incl_tauGlobal s3 s4 s1 s2, ← Category.assoc,
      ← pinchMap_comp, shift_cross_sq_pred hdown s1 s2 s3 s4]
  · exact absurd h0 (pos_of_not_succ s1 s2 (by omega) (fun h => by subst h; omega))

/-- (R3)(1), first equality, `i = j`, globally: `τ_ii ∘ x_i E_i - E_i x_i ∘ τ_ii = 1`. -/
theorem tau_dot_left_self (i : Fin n) :
    xGlobal i ▷ Ebimod k m i ≫ tauGlobal i i -
      tauGlobal (k := k) (m := m) i i ≫ Ebimod k m i ◁ xGlobal i = 𝟙 _ := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [Preadditive.comp_sub, incl_xLeft_assoc, incl_tauGlobal s1 s2 s1 s2,
    incl_tauGlobal_assoc s1 s2 s1 s2, incl_xRight s1 s2, ← Category.assoc, ← Category.assoc,
    ← pinchMap_comp, ← pinchMap_comp, ← Preadditive.sub_comp, ← pinchMap_sub',
    shift_dot_cross_left_self s1 s2, pinchMap_id, Category.id_comp, Category.comp_id]

/-- (R3)(1), second equality, `i = j`, globally: `x_i E_i ∘ τ_ii - τ_ii ∘ E_i x_i = 1`. -/
theorem tau_dot_right_self (i : Fin n) :
    tauGlobal (k := k) (m := m) i i ≫ xGlobal i ▷ Ebimod k m i -
      Ebimod k m i ◁ xGlobal i ≫ tauGlobal i i = 𝟙 _ := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [Preadditive.comp_sub, incl_tauGlobal_assoc s1 s2 s1 s2, incl_xLeft s1 s2,
    incl_xRight_assoc, incl_tauGlobal s1 s2 s1 s2, ← Category.assoc, ← Category.assoc,
    ← pinchMap_comp, ← pinchMap_comp, ← Preadditive.sub_comp, ← pinchMap_sub',
    shift_dot_cross_right_self s1 s2, pinchMap_id, Category.id_comp, Category.comp_id]

/-- (R3)(2), `i = j`, globally: `τ_ii² = 0`. -/
theorem tau_sq_self (i : Fin n) :
    tauGlobal (k := k) (m := m) i i ≫ tauGlobal i i = 0 := by
  apply hom_ext_incl
  intro μ μj μij s1 s2
  rw [incl_tauGlobal_assoc s1 s2 s1 s2, incl_tauGlobal s1 s2 s1 s2, ← Category.assoc,
    ← pinchMap_comp, shift_cross_sq_self s1 s2, pinchMap_zero, zero_comp, comp_zero]

end GlobalRel

/-! ### Conjugation by associators -/

section Conj

variable {k : Type u} [CommRing k] {a c : GrAlg k} {f g : a ⟶ a} {h : a ⟶ c}

/-- `α⁻¹ ≫ P ▷ h ≫ α` for `P : f ≫ g ⟶ g' ≫ f'`: the action of a 2-morphism between composites on
`f ≫ (g ≫ h)`. -/
noncomputable abbrev conj {f' g' : a ⟶ a} (P : f ≫ g ⟶ f' ≫ g') (h : a ⟶ c) :
    f ≫ g ≫ h ⟶ f' ≫ g' ≫ h :=
  (α_ f g h).inv ≫ P ▷ h ≫ (α_ f' g' h).hom

lemma conj_comp {f' g' f'' g'' : a ⟶ a} (P : f ≫ g ⟶ f' ≫ g') (Q : f' ≫ g' ⟶ f'' ≫ g'') :
    conj P h ≫ conj Q h = conj (P ≫ Q) h := by
  simp [conj]

lemma conj_sub {f' g' : a ⟶ a} (P Q : f ≫ g ⟶ f' ≫ g') :
    conj P h - conj Q h = conj (P - Q) h := by
  have : (P - Q) ▷ h = P ▷ h - Q ▷ h := tensorHom_sub_left P Q (𝟙 h)
  simp [conj, this, Preadditive.comp_sub, Preadditive.sub_comp]

lemma conj_id : conj (𝟙 (f ≫ g)) h = 𝟙 _ := by simp [conj]

lemma conj_zero {f' g' : a ⟶ a} : conj (0 : f ≫ g ⟶ f' ≫ g') h = 0 := by
  have : (0 : f ≫ g ⟶ f' ≫ g') ▷ h = 0 := tensorHom_zero_left (𝟙 h)
  simp [conj, this]

lemma whiskerRight_eq_conj (η : f ⟶ f) : η ▷ (g ≫ h) = conj (η ▷ g) h := by
  simp [conj]

lemma whiskerLeft_whiskerRight_eq_conj (θ : g ⟶ g) : f ◁ (θ ▷ h) = conj (f ◁ θ) h := by
  simp [conj]

end Conj

/-! ### The Khovanov–Lauda datum on `𝒱_{m,n}` -/

section Datum

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- The crossings `𝕍_{m,n}(τ_ij)` of §5.2 (`tauGlobal`): on `ξ_i^a ⊗ ξ_j^b ∈ E_i(μ+α_j) ⊗ E_j(μ)`,
* `|i-j| > 1`: `ξ_i^a ⊗ ξ_j^b ↦ ξ_j^b ⊗ ξ_i^a`;
* `i = j`: `ξ_i^a ⊗ ξ_i^b ↦ ∑_{f=0}^{a-1} ξ_i^{a+b-1-f} ⊗ ξ_i^f - ∑_{g=0}^{b-1} ξ_i^{a+b-1-g} ⊗ ξ_i^g`;
* `j = i+1`: `ξ_i^a ⊗ ξ_{i+1}^b ↦ -ξ_{i+1}^b ⊗ ξ_i^a`;
* `j = i-1`: `ξ_i^a ⊗ ξ_{i-1}^b ↦ ξ_{i-1}^b ⊗ ξ_i^{a+1} - ξ_{i-1}^{b+1} ⊗ ξ_i^a`. -/
noncomputable abbrev τKL :
    ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i :=
  fun i j => tauGlobal i j

/-- **The Khovanov–Lauda 2-representation datum on `𝒱_{m,n}`** (paper §5.2):
`𝕍(E_i 1_λ) = E_i(μ){μ_{i+1}-1}`, `𝕍(F_i 1_λ) = F_i(μ){μ_i-1}`, the dot "multiplication by
`ξ_i`", the unit `1 ↦ ∑_{f=0}^{a}(-1)^{a-f}(ξ'_i)^f ⊗ e_{a-f}(X)`, the counit
`ξ_i^p ⊗ (ξ'_i)^q ↦ h_{p+q+1-a}(X)`, and the crossings `τKL`. -/
noncomputable abbrev DKL : KMData k (Fin n) (Wt n) (Vcat k n m) := D (τKL k n m)

/-- The functor `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ (- ⊗_R B, ζ^B)`, for the Khovanov–Lauda datum. -/
noncomputable abbrev ΦKL : Bcat k m ⥤ StrEquivEnd (DKL k n m) := Φ (τKL k n m)

/-- **Proposition 6.4** for the Khovanov–Lauda datum: `ΦKL` is monoidal. -/
noncomputable instance : (ΦKL k n m).Monoidal := inferInstanceAs (Φ (τKL k n m)).Monoidal

variable {k n m}

lemma DKL_E_wt : ∀ (i : Fin n) (lam : Wt n) (M : Vcat k n m), (DKL k n m).wt lam M →
    (DKL k n m).wt (lam + α i) (((DKL k n m).E i).obj M) := D_hE _

lemma DKL_F_wt : ∀ (i : Fin n) (lam : Wt n) (M : Vcat k n m), (DKL k n m).wt lam M →
    (DKL k n m).wt (lam - α i) (((DKL k n m).F i).obj M) := D_hF _

theorem DKL_dot_cross_left (i j : Fin n) (hij : i ≠ j) (M : Vcat k n m) :
    ((DKL k n m).x i).app (((DKL k n m).E j).obj M) ≫ (DKL k n m).τapp i j M -
      (DKL k n m).τapp i j M ≫ ((DKL k n m).E j).map (((DKL k n m).x i).app M) = 0 := by
  apply ObjectProperty.hom_ext
  change xGlobal i ▷ (Ebimod k m j ≫ M.obj) ≫ conj (tauGlobal i j) M.obj -
    conj (tauGlobal i j) M.obj ≫ Ebimod k m j ◁ (xGlobal i ▷ M.obj) = 0
  rw [whiskerRight_eq_conj, whiskerLeft_whiskerRight_eq_conj, conj_comp, conj_comp, conj_sub,
    tau_dot_left hij, sub_self, conj_zero]

theorem DKL_dot_cross_left_self (i : Fin n) (M : Vcat k n m) :
    ((DKL k n m).x i).app (((DKL k n m).E i).obj M) ≫ (DKL k n m).τapp i i M -
      (DKL k n m).τapp i i M ≫ ((DKL k n m).E i).map (((DKL k n m).x i).app M) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change xGlobal i ▷ (Ebimod k m i ≫ M.obj) ≫ conj (tauGlobal i i) M.obj -
    conj (tauGlobal i i) M.obj ≫ Ebimod k m i ◁ (xGlobal i ▷ M.obj) = 𝟙 _
  rw [whiskerRight_eq_conj, whiskerLeft_whiskerRight_eq_conj, conj_comp, conj_comp, conj_sub,
    tau_dot_left_self i, conj_id]

theorem DKL_dot_cross_right (i j : Fin n) (hij : i ≠ j) (M : Vcat k n m) :
    (DKL k n m).τapp i j M ≫ ((DKL k n m).x j).app (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map (((DKL k n m).x j).app M) ≫ (DKL k n m).τapp i j M = 0 := by
  apply ObjectProperty.hom_ext
  change conj (tauGlobal i j) M.obj ≫ xGlobal j ▷ (Ebimod k m i ≫ M.obj) -
    Ebimod k m i ◁ (xGlobal j ▷ M.obj) ≫ conj (tauGlobal i j) M.obj = 0
  rw [whiskerRight_eq_conj, whiskerLeft_whiskerRight_eq_conj, conj_comp, conj_comp, conj_sub,
    tau_dot_right hij, sub_self, conj_zero]

theorem DKL_dot_cross_right_self (i : Fin n) (M : Vcat k n m) :
    (DKL k n m).τapp i i M ≫ ((DKL k n m).x i).app (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map (((DKL k n m).x i).app M) ≫ (DKL k n m).τapp i i M = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change conj (tauGlobal i i) M.obj ≫ xGlobal i ▷ (Ebimod k m i ≫ M.obj) -
    Ebimod k m i ◁ (xGlobal i ▷ M.obj) ≫ conj (tauGlobal i i) M.obj = 𝟙 _
  rw [whiskerRight_eq_conj, whiskerLeft_whiskerRight_eq_conj, conj_comp, conj_comp, conj_sub,
    tau_dot_right_self i, conj_id]

theorem DKL_cross_sq_self (i : Fin n) (M : Vcat k n m) :
    (DKL k n m).τapp i i M ≫ (DKL k n m).τapp i i M = 0 := by
  apply ObjectProperty.hom_ext
  change conj (tauGlobal i i) M.obj ≫ conj (tauGlobal i i) M.obj = 0
  rw [conj_comp, tau_sq_self i, conj_zero]

theorem DKL_cross_sq_succ (i j : Fin n) (hup : j.val = i.val + 1) (M : Vcat k n m) :
    (DKL k n m).τapp i j M ≫ (DKL k n m).τapp j i M =
      ((DKL k n m).x i).app (((DKL k n m).E j).obj M) -
        ((DKL k n m).E i).map (((DKL k n m).x j).app M) := by
  apply ObjectProperty.hom_ext
  change conj (tauGlobal i j) M.obj ≫ conj (tauGlobal j i) M.obj =
    xGlobal i ▷ (Ebimod k m j ≫ M.obj) - Ebimod k m i ◁ (xGlobal j ▷ M.obj)
  rw [conj_comp, tau_sq_succ hup, whiskerRight_eq_conj, whiskerLeft_whiskerRight_eq_conj,
    conj_sub]

theorem DKL_cross_sq_pred (i j : Fin n) (hdown : i.val = j.val + 1) (M : Vcat k n m) :
    (DKL k n m).τapp i j M ≫ (DKL k n m).τapp j i M =
      ((DKL k n m).E i).map (((DKL k n m).x j).app M) -
        ((DKL k n m).x i).app (((DKL k n m).E j).obj M) := by
  apply ObjectProperty.hom_ext
  change conj (tauGlobal i j) M.obj ≫ conj (tauGlobal j i) M.obj =
    Ebimod k m i ◁ (xGlobal j ▷ M.obj) - xGlobal i ▷ (Ebimod k m j ≫ M.obj)
  rw [conj_comp, tau_sq_pred hdown, whiskerRight_eq_conj, whiskerLeft_whiskerRight_eq_conj,
    conj_sub]

theorem DKL_cross_sq_far (i j : Fin n) (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (M : Vcat k n m) : (DKL k n m).τapp i j M ≫ (DKL k n m).τapp j i M = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change conj (tauGlobal i j) M.obj ≫ conj (tauGlobal j i) M.obj = 𝟙 _
  rw [conj_comp, tau_sq_far hfar, conj_id]

end Datum

/-! ### Theorem 5.2 -/

section Theorem

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- **The external input to Theorem 5.2**: the fields of `KMData.IsTwoRep` for `DKL` that are not
proved here, namely the braid relations (R3)(3) and the inversion relations (R4).  The paper
deduces them by comparison with the equivariant 2-representation `Γ^G_m` of Khovanov–Lauda
([KL3, Theorem 6.13], with the erratum [KLerratum]); the invertibility of `σ_ij` and `ρ_{i,λ}`
(integrability) is [KL3, §6] / [Br].  The quiver Hecke relations (R3)(1), (2) and the weight
conditions (R2) are proved in this file (`DKL_*`, `DKL_E_wt`, `DKL_F_wt`). -/
structure KLExternal : Prop where
  /-- (R3)(3), `i = k ≠ j = i + 1` ([KL3, Theorem 6.13], [KLerratum]) -/
  braid_succ : ∀ (i j : Fin n), j.val = i.val + 1 → ∀ M : Vcat k n m,
    (DKL k n m).τapp i j (((DKL k n m).E i).obj M) ≫
        ((DKL k n m).E j).map ((DKL k n m).τapp i i M) ≫
        (DKL k n m).τapp j i (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map ((DKL k n m).τapp j i M) ≫
        (DKL k n m).τapp i i (((DKL k n m).E j).obj M) ≫
        ((DKL k n m).E i).map ((DKL k n m).τapp i j M) = 𝟙 _
  /-- (R3)(3), `i = k ≠ j = i - 1` ([KL3, Theorem 6.13], [KLerratum]) -/
  braid_pred : ∀ (i j : Fin n), i.val = j.val + 1 → ∀ M : Vcat k n m,
    (DKL k n m).τapp i j (((DKL k n m).E i).obj M) ≫
        ((DKL k n m).E j).map ((DKL k n m).τapp i i M) ≫
        (DKL k n m).τapp j i (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map ((DKL k n m).τapp j i M) ≫
        (DKL k n m).τapp i i (((DKL k n m).E j).obj M) ≫
        ((DKL k n m).E i).map ((DKL k n m).τapp i j M) = -𝟙 _
  /-- (R3)(3), all other cases ([KL3, Theorem 6.13], [KLerratum]) -/
  braid_zero : ∀ (i j l : Fin n), ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)) →
    ∀ M : Vcat k n m,
    (DKL k n m).τapp i j (((DKL k n m).E l).obj M) ≫
        ((DKL k n m).E j).map ((DKL k n m).τapp i l M) ≫
        (DKL k n m).τapp j l (((DKL k n m).E i).obj M) -
      ((DKL k n m).E i).map ((DKL k n m).τapp j l M) ≫
        (DKL k n m).τapp i l (((DKL k n m).E j).obj M) ≫
        ((DKL k n m).E l).map ((DKL k n m).τapp i j M) = 0
  /-- (R4): `σ_ij` is invertible for `i ≠ j` ([KL3, §6], [Br]) -/
  sigma_iso : ∀ (i j : Fin n), i ≠ j → IsIso ((DKL k n m).σ i j)
  /-- (R4): `ρ_{i,λ}` is invertible on `𝒱_λ` when `⟨λ, α_i^∨⟩ ≥ 0` ([KL3, §6], [Br]) -/
  rho_pos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c → ∀ M : Vcat k n m,
    (DKL k n m).wt lam M → (DKL k n m).RhoPosInvertibleAt i c M
  /-- (R4): `ρ_{i,λ}` is invertible on `𝒱_λ` when `⟨λ, α_i^∨⟩ ≤ 0` ([KL3, §6], [Br]) -/
  rho_neg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M : Vcat k n m,
    (DKL k n m).wt lam M → (DKL k n m).RhoNegInvertibleAt i c M

variable {k n m}

/-- **Theorem 5.2** (`thm:KL-2rep`): the assignments of §5.2 define a 2-representation of
`𝒜_{n+1}` on `𝒱_{m,n}`, i.e. `DKL` satisfies Definition 4.2 (R1)–(R4).  The weight conditions
and the quiver Hecke relations (R3)(1), (2) are proved here from the explicit formulas; the braid
relations (R3)(3) and the inversion relations (R4) are the external hypothesis `KLExternal`
([KL3, Theorem 6.13], [KLerratum], [Br]). -/
theorem KL_isTwoRep (h : KLExternal k n m) : (DKL k n m).IsTwoRep α pairing where
  E_wt := DKL_E_wt
  F_wt := DKL_F_wt
  dot_cross_left := DKL_dot_cross_left
  dot_cross_left_self := DKL_dot_cross_left_self
  dot_cross_right := DKL_dot_cross_right
  dot_cross_right_self := DKL_dot_cross_right_self
  cross_sq_self := DKL_cross_sq_self
  cross_sq_succ := DKL_cross_sq_succ
  cross_sq_pred := DKL_cross_sq_pred
  cross_sq_far := DKL_cross_sq_far
  braid_succ := h.braid_succ
  braid_pred := h.braid_pred
  braid_zero := h.braid_zero
  sigma_iso := h.sigma_iso
  rho_pos := h.rho_pos
  rho_neg := h.rho_neg

end Theorem

end Vmn

end CatSW
