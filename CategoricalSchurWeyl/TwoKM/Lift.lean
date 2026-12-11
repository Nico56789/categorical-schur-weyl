/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.Defs
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.BigOperators.Fin

/-!
# 2-representations of `𝒜_{n+1}` from Definition 4.2 (`KMData` + `IsTwoRep`)

Let `D : KMData k (Fin n) Λ V` be a 2-representation datum on a `k`-linear category
`𝒱 = ⨁_λ 𝒱_λ` satisfying the relations of Definition 4.2 (`hD : D.IsTwoRep α pairing`).
We construct the corresponding 2-representation of the 2-Kac–Moody algebra
`𝒜_{n+1} = TwoKM k n Λ α pairing` of Definition 4.1: a pseudofunctor

  `CatSW.TwoKM.lift hD : TwoKM k n Λ α pairing ⥤ᵖ Cat`

sending the weight `λ` to the full subcategory `𝒱_λ` (`D.wt λ`), a 1-morphism (a word `W`)
to the restriction of the functor `W.functor D`, the generators `x_i`, `τ_ij`, `η_i`, `ε_i` to
the restrictions of `D.x i`, `D.τ i j`, `D.η i`, `D.ε i`, and the formal inverses of the
inversion relations to the inverses provided by `hD` (`sigma_iso`, `rho_pos`, `rho_neg`; the
latter are object-wise existence statements, the inverses are chosen object by object, and they
are automatically natural because inverse matrices are unique, `CatSW.matrix_inv_comm`).
Its structure isomorphisms `mapId`, `mapComp` are identities (it is a "strict 2-functor").

## Main results

* `CatSW.TwoKM.interp hD p` : the family of morphisms `W(M) ⟶ W'(M)` (`M ∈ 𝒱_λ`) attached to a
  formal 2-morphism `p : Pre k α pairing λ W W'`;
* `CatSW.TwoKM.interp_diag` : this family is a diagram in the sense of `CatSW.Diag`
  (`TwoRep/Diagrams.lean`) with no central elements — this ties the inductive class `Diag` to
  actual 2-morphisms of `𝒜_{n+1}`; in particular (`interp_naturality`) it is natural;
* `CatSW.TwoKM.interp_congr` : `interp` respects the relations of Definition 4.1 (this is where
  the relations (R3), (R4) of Definition 4.2 are used);
* `CatSW.TwoKM.lift hD` : the pseudofunctor;
* `CatSW.TwoKM.lift_map₂_add`, `lift_map₂_smul` : it is `k`-linear on 2-morphisms;
* simp lemmas `lift_map₂_x`, `lift_map₂_τ`, `lift_map₂_η`, `lift_map₂_ε`, … for its values on
  the generators, and `lift_map₂_isDiag` (every 2-morphism of `𝒜_{n+1}` is sent to a `Diag`).

The converse (every `Diag` with no central elements is the image of a 2-morphism of `𝒜_{n+1}`)
is `CatSW.TwoKM.diag_iff_exists_hom₂` in `TwoKM/DiagBridge.lean`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory

universe w u v u'

namespace TwoKM

variable {k : Type w} [CommRing k] {n : ℕ} {Λ : Type u} [AddCommGroup Λ] {α : Fin n → Λ}
  {pairing : Λ → Fin n → ℤ}
  {V : Type u'} [Category.{v} V] [Preadditive V] [Linear k V]
  {D : KMData k (Fin n) Λ V}

/-! ### Weights -/

/-- A word `W` maps `𝒱_λ` to `𝒱_{λ + W.shift α}`. -/
theorem wt_shift (hD : D.IsTwoRep α pairing) (U : Word (Fin n)) {a : Λ} {M : V}
    (hM : D.wt a M) : D.wt (a + U.shift α) ((U.functor D).obj M) := by
  induction U generalizing a M with
  | one => simpa using hM
  | E i => exact hD.E_wt i a M hM
  | F i =>
      have := hD.F_wt i a M hM
      rwa [sub_eq_add_neg] at this
  | comp W W' ihW ihW' =>
      have := ihW (ihW' hM)
      rw [show a + (W.comp W').shift α = a + W'.shift α + W.shift α by
        simp only [shift_comp]; abel]
      exact this

/-! ### The chosen inverses of `ρ_{i,λ}` -/

section Inverses

omit [AddCommGroup Λ] in
lemma pairing_eq_toNat {a : Λ} {i : Fin n} (h : 0 ≤ pairing a i) :
    pairing a i = ((pairing a i).toNat : ℤ) := by omega

omit [AddCommGroup Λ] in
lemma pairing_eq_neg_toNat {a : Λ} {i : Fin n} (h : pairing a i ≤ 0) :
    pairing a i = -((-pairing a i).toNat : ℤ) := by omega

variable (hD : D.IsTwoRep α pairing)
include hD

/-- `ρ_{i,λ}` is invertible at `M` (case `⟨λ, α_i^∨⟩ ≥ 0`). -/
lemma rhoPosAt (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) (M : V) (hM : D.wt a M) :
    D.RhoPosInvertibleAt i (pairing a i).toNat M :=
  hD.rho_pos i a _ (pairing_eq_toNat h) M hM

/-- `ρ_{i,λ}` is invertible at `M` (case `⟨λ, α_i^∨⟩ ≤ 0`). -/
lemma rhoNegAt (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) (M : V) (hM : D.wt a M) :
    D.RhoNegInvertibleAt i (-pairing a i).toNat M :=
  hD.rho_neg i a _ (pairing_eq_neg_toNat h) M hM

/-- The chosen `σ`-component of `ρ_{i,λ}^{-1}` at `M` (case `⟨λ, α_i^∨⟩ ≥ 0`). -/
noncomputable def rhoPosσ (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) (M : V) (hM : D.wt a M) :
    (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M) :=
  (rhoPosAt hD i a h M hM).choose

/-- The chosen other components of `ρ_{i,λ}^{-1}` at `M` (case `⟨λ, α_i^∨⟩ ≥ 0`). -/
noncomputable def rhoPosγ (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) (M : V) (hM : D.wt a M) :
    Fin (pairing a i).toNat → (M ⟶ (D.E i).obj ((D.F i).obj M)) :=
  (rhoPosAt hD i a h M hM).choose_spec.choose

lemma rhoPos_spec (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) (M : V) (hM : D.wt a M) :
    (D.σ i i).app M ≫ rhoPosσ hD i a h M hM +
        ∑ m : Fin (pairing a i).toNat, (D.capDots i m).app M ≫ rhoPosγ hD i a h M hM m = 𝟙 _ ∧
      rhoPosσ hD i a h M hM ≫ (D.σ i i).app M = 𝟙 _ ∧
      (∀ m : Fin (pairing a i).toNat, rhoPosσ hD i a h M hM ≫ (D.capDots i m).app M = 0) ∧
      (∀ m : Fin (pairing a i).toNat, rhoPosγ hD i a h M hM m ≫ (D.σ i i).app M = 0) ∧
      (∀ m m' : Fin (pairing a i).toNat, rhoPosγ hD i a h M hM m ≫ (D.capDots i m').app M =
        if m = m' then 𝟙 M else 0) :=
  (rhoPosAt hD i a h M hM).choose_spec.choose_spec

/-- The chosen `σ`-component of `ρ_{i,λ}^{-1}` at `M` (case `⟨λ, α_i^∨⟩ ≤ 0`). -/
noncomputable def rhoNegσ (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) (M : V) (hM : D.wt a M) :
    (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M) :=
  (rhoNegAt hD i a h M hM).choose

/-- The chosen other components of `ρ_{i,λ}^{-1}` at `M` (case `⟨λ, α_i^∨⟩ ≤ 0`). -/
noncomputable def rhoNegδ (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) (M : V) (hM : D.wt a M) :
    Fin (-pairing a i).toNat → ((D.F i).obj ((D.E i).obj M) ⟶ M) :=
  (rhoNegAt hD i a h M hM).choose_spec.choose

lemma rhoNeg_spec (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) (M : V) (hM : D.wt a M) :
    rhoNegσ hD i a h M hM ≫ (D.σ i i).app M +
        ∑ m : Fin (-pairing a i).toNat, rhoNegδ hD i a h M hM m ≫ (D.cupDots i m).app M = 𝟙 _ ∧
      (D.σ i i).app M ≫ rhoNegσ hD i a h M hM = 𝟙 _ ∧
      (∀ m : Fin (-pairing a i).toNat, (D.σ i i).app M ≫ rhoNegδ hD i a h M hM m = 0) ∧
      (∀ m : Fin (-pairing a i).toNat, (D.cupDots i m).app M ≫ rhoNegσ hD i a h M hM = 0) ∧
      (∀ m m' : Fin (-pairing a i).toNat, (D.cupDots i m).app M ≫ rhoNegδ hD i a h M hM m' =
        if m = m' then 𝟙 M else 0) :=
  (rhoNegAt hD i a h M hM).choose_spec.choose_spec

/-- The chosen `σ`-component of `ρ_{i,λ}^{-1}` at `M` (both cases). -/
noncomputable def rhoInvApp (i : Fin n) (a : Λ) (M : V) (hM : D.wt a M) :
    (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M) :=
  if h : 0 ≤ pairing a i then rhoPosσ hD i a h M hM else rhoNegσ hD i a (by omega) M hM

lemma rhoInvApp_pos (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) (M : V) (hM : D.wt a M) :
    rhoInvApp hD i a M hM = rhoPosσ hD i a h M hM := dite_eq_left h

/-- When `⟨λ, α_i^∨⟩ ≤ 0`, the chosen `σ`-component is also a valid choice for the negative case
(when `⟨λ, α_i^∨⟩ = 0` both cases apply; the inverse of `σ_ii` is unique). -/
lemma rhoInvApp_neg_spec (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) (M : V) (hM : D.wt a M) :
    rhoInvApp hD i a M hM ≫ (D.σ i i).app M +
        ∑ m : Fin (-pairing a i).toNat, rhoNegδ hD i a h M hM m ≫ (D.cupDots i m).app M =
          𝟙 _ ∧
      (D.σ i i).app M ≫ rhoInvApp hD i a M hM = 𝟙 _ ∧
      (∀ m : Fin (-pairing a i).toNat, (D.cupDots i m).app M ≫ rhoInvApp hD i a M hM = 0) := by
  by_cases h0 : 0 ≤ pairing a i
  · obtain ⟨s1, s2, -, -, -⟩ := rhoPos_spec hD i a h0 M hM
    rw [rhoInvApp_pos hD i a h0]
    have e1 : ∑ m : Fin (pairing a i).toNat, (D.capDots i m).app M ≫ rhoPosγ hD i a h0 M hM m
        = 0 := by
      apply Finset.sum_eq_zero; intro m _; exact absurd m.2 (by omega)
    have e2 : ∑ m : Fin (-pairing a i).toNat, rhoNegδ hD i a h M hM m ≫ (D.cupDots i m).app M
        = 0 := by
      apply Finset.sum_eq_zero; intro m _; exact absurd m.2 (by omega)
    exact ⟨by rw [e2, add_zero, s2], by rwa [e1, add_zero] at s1,
      fun m => absurd m.2 (by omega)⟩
  · obtain ⟨s1, s2, -, s4, -⟩ := rhoNeg_spec hD i a h M hM
    unfold rhoInvApp
    rw [dite_eq_right h0]
    exact ⟨s1, s2, s4⟩

/-- The chosen entries form a two-sided inverse of `ρ_{i,λ}` (case `⟨λ, α_i^∨⟩ ≤ 0`), with the
`σ`-entry `rhoInvApp` common to both cases. -/
lemma rhoNeg_inverse (i : Fin n) (a : Λ) (h0 : pairing a i ≤ 0) (M : V) (hM : D.wt a M) :
    D.IsRhoNegInverseAt i (-pairing a i).toNat M (rhoInvApp hD i a M hM)
      (fun m => rhoNegδ hD i a h0 M hM m) := by
  obtain ⟨-, -, s3, -, s5⟩ := rhoNeg_spec hD i a h0 M hM
  obtain ⟨t1, t2, t3⟩ := rhoInvApp_neg_spec hD i a h0 M hM
  exact ⟨t1, t2, s3, t3, s5⟩

/-- The chosen entries form a two-sided inverse of `ρ_{i,λ}` (case `⟨λ, α_i^∨⟩ ≥ 0`), with the
`σ`-entry `rhoInvApp` common to both cases. -/
lemma rhoPos_inverse (i : Fin n) (a : Λ) (h0 : 0 ≤ pairing a i) (M : V) (hM : D.wt a M) :
    D.IsRhoPosInverseAt i (pairing a i).toNat M (rhoInvApp hD i a M hM)
      (fun m => rhoPosγ hD i a h0 M hM m) := by
  rw [rhoInvApp_pos hD i a h0]
  exact rhoPos_spec hD i a h0 M hM

end Inverses

/-! ### Interpretation of formal 2-morphisms -/

variable (hD : D.IsTwoRep α pairing)

/-- The family of morphisms `W(M) ⟶ W'(M)` (`M ∈ 𝒱_λ`) attached to a formal 2-morphism
`p : W 1_λ ⇒ W' 1_λ` of `𝒜_{n+1}`. -/
noncomputable def interp : {a : Λ} → {W W' : Word (Fin n)} → Pre k α pairing a W W' →
    WtFamily D a W W'
  | _, _, _, .id _ _ => fun _ _ => 𝟙 _
  | _, _, _, .vcomp p q => fun M h => interp p M h ≫ interp q M h
  | _, _, _, .whiskerLeft U hU p => fun M h =>
      interp p ((U.functor D).obj M) (hU ▸ wt_shift hD U h)
  | _, _, _, .whiskerRight U p => fun M h => (U.functor D).map (interp p M h)
  | _, _, _, .assoc _ _ _ _ => fun _ _ => 𝟙 _
  | _, _, _, .assocInv _ _ _ _ => fun _ _ => 𝟙 _
  | _, _, _, .leftUnitor _ _ => fun _ _ => 𝟙 _
  | _, _, _, .leftUnitorInv _ _ => fun _ _ => 𝟙 _
  | _, _, _, .rightUnitor _ _ => fun _ _ => 𝟙 _
  | _, _, _, .rightUnitorInv _ _ => fun _ _ => 𝟙 _
  | _, _, _, .zero _ _ _ => fun _ _ => 0
  | _, _, _, .add p q => fun M h => interp p M h + interp q M h
  | _, _, _, .smul c p => fun M h => c • interp p M h
  | _, _, _, .dot i _ => fun M _ => (D.x i).app M
  | _, _, _, .cross i j _ => fun M _ => (D.τ i j).app M
  | _, _, _, .cup i _ => fun M _ => (D.η i).app M
  | _, _, _, .cap i _ => fun M _ => (D.ε i).app M
  | _, _, _, .sigmaInv i j hij _ => fun M _ =>
      (haveI := hD.sigma_iso i j hij; inv (D.σ i j)).app M
  | _, _, _, .rhoInv i a => fun M h => rhoInvApp hD i a M h
  | _, _, _, .rhoInvPos i a m hm => fun M h => rhoPosγ hD i a (by omega) M h ⟨m, hm⟩
  | _, _, _, .rhoInvNeg i a m hm => fun M h => rhoNegδ hD i a (by omega) M h ⟨m, hm⟩

section InterpLemmas

variable {a : Λ} {W W' : Word (Fin n)} (M : V) (hM : D.wt a M)

@[simp] lemma interp_id : interp hD (.id a W : Pre k α pairing _ _ _) M hM = 𝟙 _ := rfl
@[simp] lemma interp_vcomp {W'' : Word (Fin n)} (p : Pre k α pairing a W W')
    (q : Pre k α pairing a W' W'') :
    interp hD (p.vcomp q) M hM = interp hD p M hM ≫ interp hD q M hM := rfl
@[simp] lemma interp_whiskerRight (U : Word (Fin n)) (p : Pre k α pairing a W W') :
    interp hD (.whiskerRight U p) M hM = (U.functor D).map (interp hD p M hM) := rfl
lemma interp_whiskerLeft {b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b)
    (p : Pre k α pairing b W W') (h' : D.wt b ((U.functor D).obj M)) :
    interp hD (.whiskerLeft U hU p) M hM = interp hD p ((U.functor D).obj M) h' := rfl
@[simp] lemma interp_zero : interp hD (.zero a W W' : Pre k α pairing _ _ _) M hM = 0 := rfl
@[simp] lemma interp_add (p q : Pre k α pairing a W W') :
    interp hD (p.add q) M hM = interp hD p M hM + interp hD q M hM := rfl
@[simp] lemma interp_smul (c : k) (p : Pre k α pairing a W W') :
    interp hD (p.smul c) M hM = c • interp hD p M hM := rfl
@[simp] lemma interp_rhoInv (i : Fin n) :
    interp hD (.rhoInv i a : Pre k α pairing _ _ _) M hM = rhoInvApp hD i a M hM := rfl
@[simp] lemma interp_sigmaInv (i j : Fin n) (hij : i ≠ j) :
    interp hD (.sigmaInv i j hij a : Pre k α pairing _ _ _) M hM =
      (haveI := hD.sigma_iso i j hij; inv (D.σ i j)).app M := rfl
lemma interp_rhoInvPos (i : Fin n) (m : ℕ) (hm : m < (pairing a i).toNat)
    (h0 : 0 ≤ pairing a i) :
    interp hD (.rhoInvPos i a m hm : Pre k α pairing _ _ _) M hM =
      rhoPosγ hD i a h0 M hM ⟨m, hm⟩ := rfl
lemma interp_rhoInvNeg (i : Fin n) (m : ℕ) (hm : m < (-pairing a i).toNat)
    (h0 : pairing a i ≤ 0) :
    interp hD (.rhoInvNeg i a m hm : Pre k α pairing _ _ _) M hM =
      rhoNegδ hD i a h0 M hM ⟨m, hm⟩ := rfl
@[simp] lemma interp_sub (p q : Pre k α pairing a W W') :
    interp hD (p.sub q) M hM = interp hD p M hM - interp hD q M hM := by
  simp [Pre.sub, interp, sub_eq_add_neg]

@[simp] lemma interp_sigma (i j : Fin n) :
    interp hD (Pre.sigma i j a : Pre k α pairing _ _ _) M hM = (D.σ i j).app M := by
  simp [Pre.sigma, interp, KMData.σ]

@[simp] lemma interp_capDots (i : Fin n) (m : ℕ) :
    interp hD (Pre.capDots i a m : Pre k α pairing _ _ _) M hM = (D.capDots i m).app M := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [Pre.capDots, interp_vcomp, ih, KMData.capDots, NatTrans.comp_app]
      rfl

@[simp] lemma interp_cupDots (i : Fin n) (m : ℕ) :
    interp hD (Pre.cupDots i a m : Pre k α pairing _ _ _) M hM = (D.cupDots i m).app M := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [Pre.cupDots, interp_vcomp, ih, KMData.cupDots, NatTrans.comp_app]
      rfl

@[simp] lemma interp_finSum (c : ℕ) (f : Fin c → Pre k α pairing a W W') :
    interp hD (Pre.finSum c f) M hM = ∑ m : Fin c, interp hD (f m) M hM := by
  induction c with
  | zero => simp [Pre.finSum]
  | succ c ih => simp [Pre.finSum, ih, Fin.sum_univ_castSucc]

@[simp] lemma interp_delta (m m' : ℕ) :
    interp hD (Pre.delta a m m' : Pre k α pairing _ _ _) M hM = if m = m' then 𝟙 M else 0 := by
  unfold Pre.delta; split_ifs <;> rfl

end InterpLemmas

/-! ### Every formal 2-morphism is a diagram -/

/-- The empty system of central elements. -/
def noCentral (D : KMData k (Fin n) Λ V) : CentralSystem D := fun _ => ∅

omit [AddCommGroup Λ] in
lemma noCentral_isNatural : (noCentral D).IsNatural := by
  intro lam z hz
  exact absurd hz (Set.notMem_empty z)

/-- One step of the proof that a formal 2-morphism without formal inverses is a `Diag`. -/
macro "diag_step" hD:term : tactic => `(tactic| first
  | exact Diag.id _ _
  | exact Diag.dot _ _
  | exact Diag.cross _ _ _
  | exact Diag.cup _ _
  | exact Diag.cap _ _
  | exact Diag.zero _ _ _
  | exact Diag.assoc_hom _ _ _ _
  | exact Diag.assoc_inv _ _ _ _
  | exact Diag.leftUnit_hom _ _
  | exact Diag.leftUnit_inv _ _
  | exact Diag.rightUnit_hom _ _
  | exact Diag.rightUnit_inv _ _
  | apply Diag.comp
  | apply Diag.add
  | apply Diag.smul
  | apply Diag.whiskerLeft
  | refine Diag.whiskerRight _ (fun M h => wt_shift $hD _ h) ?_)

theorem diag_interp_sigma (i j : Fin n) (a : Λ) :
    Diag D pairing (noCentral D) a _ _ (interp hD (Pre.sigma i j a : Pre k α pairing _ _ _)) := by
  unfold Pre.sigma
  repeat' diag_step hD

theorem diag_interp_capDots (i : Fin n) (a : Λ) (m : ℕ) :
    Diag D pairing (noCentral D) a _ _ (interp hD (Pre.capDots i a m : Pre k α pairing _ _ _)) := by
  induction m with
  | zero => exact Diag.cap _ _
  | succ m ih =>
      unfold Pre.capDots
      apply Diag.comp _ ih
      repeat' diag_step hD

theorem diag_interp_cupDots (i : Fin n) (a : Λ) (m : ℕ) :
    Diag D pairing (noCentral D) a _ _ (interp hD (Pre.cupDots i a m : Pre k α pairing _ _ _)) := by
  induction m with
  | zero => exact Diag.cup _ _
  | succ m ih =>
      unfold Pre.cupDots
      apply Diag.comp ih
      repeat' diag_step hD

include hD in
/-- The diagram `σ_ij` as a family. -/
theorem diag_sigma (i j : Fin n) (a : Λ) :
    Diag D pairing (noCentral D) a (.comp (.E j) (.F i)) (.comp (.F i) (.E j))
      (fun M _ => (D.σ i j).app M) :=
  LocalFullness.diag_of_eq (diag_interp_sigma hD i j a) (fun M h => interp_sigma hD M h i j)

include hD in
theorem diag_capDots (i : Fin n) (a : Λ) (m : ℕ) :
    Diag D pairing (noCentral D) a (.comp (.E i) (.F i)) .one (fun M _ => (D.capDots i m).app M) :=
  LocalFullness.diag_of_eq (diag_interp_capDots hD i a m) (fun M h => interp_capDots hD M h i m)

include hD in
theorem diag_cupDots (i : Fin n) (a : Λ) (m : ℕ) :
    Diag D pairing (noCentral D) a .one (.comp (.F i) (.E i)) (fun M _ => (D.cupDots i m).app M) :=
  LocalFullness.diag_of_eq (diag_interp_cupDots hD i a m) (fun M h => interp_cupDots hD M h i m)

/-- The inverse of `σ_ij` (`i ≠ j`) is a diagram. -/
theorem diag_sigmaInv (i j : Fin n) (hij : i ≠ j) (a : Λ) :
    Diag D pairing (noCentral D) a (.comp (.F i) (.E j)) (.comp (.E j) (.F i))
      (fun M _ => (haveI := hD.sigma_iso i j hij; inv (D.σ i j)).app M) := by
  have := hD.sigma_iso i j hij
  exact Diag.sigmaInv i j hij _ (fun M _ => by simp) (fun M _ => by simp)

section Rho

variable (i : Fin n) (a : Λ)

/-- The row matrix `ρ_{i,λ} = σ_ii ⊕ ⨁_m ε_i (x_i F_i)^m` (case `⟨λ, α_i^∨⟩ ≥ 0`). -/
def rhoPosA : ∀ (_ : Unit) (b : Option (Fin (pairing a i).toNat)),
    WtFamily D a (.comp (.E i) (.F i)) (b.elim (.comp (.F i) (.E i)) fun _ => .one)
  | _, none => fun M _ => (D.σ i i).app M
  | _, some m => fun M _ => (D.capDots i m).app M

/-- The chosen inverse of `ρ_{i,λ}` (case `⟨λ, α_i^∨⟩ ≥ 0`). -/
noncomputable def rhoPosA' (h0 : 0 ≤ pairing a i) : ∀ (b : Option (Fin (pairing a i).toNat))
    (_ : Unit), WtFamily D a (b.elim (.comp (.F i) (.E i)) fun _ => .one) (.comp (.E i) (.F i))
  | none, _ => fun M h => rhoPosσ hD i a h0 M h
  | some m, _ => fun M h => rhoPosγ hD i a h0 M h m

/-- The column matrix `ρ_{i,λ} = σ_ii ⊕ ⨁_m (F_i x_i)^m η_i` (case `⟨λ, α_i^∨⟩ ≤ 0`). -/
def rhoNegA : ∀ (b : Option (Fin (-pairing a i).toNat)) (_ : Unit),
    WtFamily D a (b.elim (.comp (.E i) (.F i)) fun _ => .one) (.comp (.F i) (.E i))
  | none, _ => fun M _ => (D.σ i i).app M
  | some m, _ => fun M _ => (D.cupDots i m).app M

/-- The chosen inverse of `ρ_{i,λ}` (case `⟨λ, α_i^∨⟩ ≤ 0`). -/
noncomputable def rhoNegA' (h0 : pairing a i ≤ 0) : ∀ (_ : Unit)
    (b : Option (Fin (-pairing a i).toNat)),
    WtFamily D a (.comp (.F i) (.E i)) (b.elim (.comp (.E i) (.F i)) fun _ => .one)
  | _, none => fun M h => rhoInvApp hD i a M h
  | _, some m => fun M h => rhoNegδ hD i a h0 M h m

omit [AddCommGroup Λ] in
lemma ne_some_of_ne {c : ℕ} {m m' : Fin c} (h : (some m : Option (Fin c)) ≠ some m') : m ≠ m' :=
  fun e => h (congrArg some e)

theorem diag_rhoPos (h0 : 0 ≤ pairing a i) (b₀ : Option (Fin (pairing a i).toNat)) :
    Diag D pairing (noCentral D) a _ _ (rhoPosA' hD i a h0 b₀ ()) := by
  have hc : pairing a i = ((pairing a i).toNat : ℕ) := pairing_eq_toNat h0
  have hinv := fun M h => rhoPos_spec hD i a h0 M h
  cases b₀ with
  | none =>
      exact Diag.rhoPosInv i _ hc (fun M h => rhoPosσ hD i a h0 M h)
        (fun m M h => rhoPosγ hD i a h0 M h m) hinv
  | some m =>
      exact Diag.rhoPosInvDot i _ hc (fun M h => rhoPosσ hD i a h0 M h)
        (fun m M h => rhoPosγ hD i a h0 M h m) hinv m

theorem diag_rhoNeg (h0 : pairing a i ≤ 0) (b₀ : Option (Fin (-pairing a i).toNat)) :
    Diag D pairing (noCentral D) a _ _ (rhoNegA' hD i a h0 () b₀) := by
  have hc : pairing a i = -(((-pairing a i).toNat : ℕ) : ℤ) := pairing_eq_neg_toNat h0
  have hinv := rhoNeg_inverse hD i a h0
  cases b₀ with
  | none =>
      exact Diag.rhoNegInv i _ hc (fun M h => rhoInvApp hD i a M h)
        (fun m M h => rhoNegδ hD i a h0 M h m) hinv
  | some m =>
      exact Diag.rhoNegInvDot i _ hc (fun M h => rhoInvApp hD i a M h)
        (fun m M h => rhoNegδ hD i a h0 M h m) hinv m

end Rho

/-- **Every 2-morphism of `𝒜_{n+1}` is a diagram**: the family attached to a formal 2-morphism
belongs to the inductive class `CatSW.Diag` (with no central elements). -/
theorem interp_diag {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
    Diag D pairing (noCentral D) a W W' (interp hD p) := by
  induction p with
  | id a W => exact Diag.id _ _
  | vcomp p q ihp ihq => exact Diag.comp ihp ihq
  | whiskerLeft U hU p ihp => exact Diag.whiskerRight U _ ihp
  | whiskerRight U p ihp => exact Diag.whiskerLeft U ihp
  | assoc a f g h => exact Diag.assoc_inv _ _ _ _
  | assocInv a f g h => exact Diag.assoc_hom _ _ _ _
  | leftUnitor a f => exact Diag.rightUnit_hom _ _
  | leftUnitorInv a f => exact Diag.rightUnit_inv _ _
  | rightUnitor a f => exact Diag.leftUnit_hom _ _
  | rightUnitorInv a f => exact Diag.leftUnit_inv _ _
  | zero a W W' => exact Diag.zero _ _ _
  | add p q ihp ihq => exact Diag.add ihp ihq
  | smul c p ihp => exact Diag.smul c ihp
  | dot i a => exact Diag.dot _ _
  | cross i j a => exact Diag.cross _ _ _
  | cup i a => exact Diag.cup _ _
  | cap i a => exact Diag.cap _ _
  | sigmaInv i j hij a => exact diag_sigmaInv hD i j hij a
  | rhoInv i a =>
      by_cases h0 : 0 ≤ pairing a i
      · exact LocalFullness.diag_of_eq (diag_rhoPos hD i a h0 none)
          (fun M h => (rhoInvApp_pos hD i a h0 M h).symm)
      · exact diag_rhoNeg hD i a (by omega) none
  | rhoInvPos i a m hm => exact diag_rhoPos hD i a (by omega) (some ⟨m, hm⟩)
  | rhoInvNeg i a m hm => exact diag_rhoNeg hD i a (by omega) (some ⟨m, hm⟩)

/-- The family attached to a formal 2-morphism is natural. -/
theorem interp_naturality {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W')
    (M M' : V) (h : D.wt a M) (h' : D.wt a M') (f : M ⟶ M') :
    interp hD p M h ≫ (W'.functor D).map f = (W.functor D).map f ≫ interp hD p M' h' :=
  Diag.naturality noCentral_isNatural (interp_diag hD p) M M' h h' f

/-! ### `interp` respects the relations of Definition 4.1 -/

/-- **The relations of Definition 4.1 hold in the 2-representation**: `interp` is constant on
the classes of the relation `Rel`.  The quiver Hecke and inversion relations are exactly the
fields of `KMData.IsTwoRep` (Definition 4.2), the adjunction relations are the triangle
identities of `D.adj i`. -/
theorem interp_congr {a : Λ} {W W' : Word (Fin n)} {p q : Pre k α pairing a W W'}
    (r : Rel k α pairing p q) : interp hD p = interp hD q := by
  induction r
  case whisker_exchange f g h i hf hg p q =>
    funext M hM
    exact interp_naturality hD q _ _ _ _ (interp hD p M hM)
  case add_comm p q => funext M hM; exact add_comm _ _
  case dot_cross_left i j hij a =>
    funext M hM; rw [interp_sub]; exact hD.dot_cross_left i j hij M
  case dot_cross_left_self i a =>
    funext M hM; rw [interp_sub]; exact hD.dot_cross_left_self i M
  case dot_cross_right i j hij a =>
    funext M hM; rw [interp_sub]; exact hD.dot_cross_right i j hij M
  case dot_cross_right_self i a =>
    funext M hM; rw [interp_sub]; exact hD.dot_cross_right_self i M
  case cross_sq_self i a => funext M hM; exact hD.cross_sq_self i M
  case cross_sq_succ i j hh a =>
    funext M hM; rw [interp_sub]; exact hD.cross_sq_succ i j hh M
  case cross_sq_pred i j hh a =>
    funext M hM; rw [interp_sub]; exact hD.cross_sq_pred i j hh M
  case cross_sq_far i j hh a => funext M hM; exact hD.cross_sq_far i j hh M
  case braid_succ i j hh a =>
    funext M hM
    rw [interp_sub]
    refine Eq.trans ?_ ((hD.braid_succ i j hh M).trans ?_)
    · simp [Pre.braidL, Pre.braidR, interp]; rfl
    · rfl
  case braid_pred i j hh a =>
    funext M hM
    rw [interp_sub]
    refine Eq.trans ?_ ((hD.braid_pred i j hh M).trans (neg_one_smul k _).symm)
    simp [Pre.braidL, Pre.braidR, interp]; rfl
  case braid_zero i j l hh a =>
    funext M hM
    rw [interp_sub]
    refine Eq.trans ?_ ((hD.braid_zero i j l hh M).trans ?_)
    · simp [Pre.braidL, Pre.braidR, interp]; rfl
    · rfl
  case sigma_hom_inv i j hij a => funext M hM; simp
  case sigma_inv_hom i j hij a => funext M hM; simp
  case rhoPos_1 i a h0 =>
    funext M hM
    simp only [interp_add, interp_vcomp, interp_sigma, interp_finSum, interp_capDots,
      interp_rhoInv, rhoInvApp_pos hD i a h0, interp_id]
    exact (rhoPos_spec hD i a h0 M hM).1
  case rhoPos_2 i a h0 =>
    funext M hM
    simp only [interp_vcomp, interp_sigma, interp_rhoInv, rhoInvApp_pos hD i a h0, interp_id]
    exact (rhoPos_spec hD i a h0 M hM).2.1
  case rhoPos_3 i a m hm =>
    funext M hM
    have h0 : 0 ≤ pairing a i := by omega
    simp only [interp_vcomp, interp_capDots, interp_rhoInv, rhoInvApp_pos hD i a h0, interp_zero]
    exact (rhoPos_spec hD i a h0 M hM).2.2.1 ⟨m, hm⟩
  case rhoPos_4 i a m hm =>
    funext M hM
    have h0 : 0 ≤ pairing a i := by omega
    simp only [interp_vcomp, interp_sigma, interp_rhoInvPos hD M hM i m hm h0, interp_zero]
    exact (rhoPos_spec hD i a h0 M hM).2.2.2.1 ⟨m, hm⟩
  case rhoPos_5 i a m hm m' hm' =>
    funext M hM
    have h0 : 0 ≤ pairing a i := by omega
    simp only [interp_vcomp, interp_capDots, interp_rhoInvPos hD M hM i m hm h0, interp_delta]
    exact ((rhoPos_spec hD i a h0 M hM).2.2.2.2 ⟨m, hm⟩ ⟨m', hm'⟩).trans (by simp [Fin.ext_iff])
  case rhoNeg_1 i a h0 =>
    funext M hM
    simp only [interp_add, interp_vcomp, interp_sigma, interp_finSum, interp_cupDots,
      interp_rhoInv, interp_id]
    exact (rhoInvApp_neg_spec hD i a h0 M hM).1
  case rhoNeg_2 i a h0 =>
    funext M hM
    simp only [interp_vcomp, interp_sigma, interp_rhoInv, interp_id]
    exact (rhoInvApp_neg_spec hD i a h0 M hM).2.1
  case rhoNeg_3 i a m hm =>
    funext M hM
    have h0 : pairing a i ≤ 0 := by omega
    simp only [interp_vcomp, interp_sigma, interp_rhoInvNeg hD M hM i m hm h0, interp_zero]
    exact (rhoNeg_spec hD i a h0 M hM).2.2.1 ⟨m, hm⟩
  case rhoNeg_4 i a m hm =>
    funext M hM
    have h0 : pairing a i ≤ 0 := by omega
    simp only [interp_vcomp, interp_cupDots, interp_rhoInv, interp_zero]
    exact (rhoInvApp_neg_spec hD i a h0 M hM).2.2 ⟨m, hm⟩
  case rhoNeg_5 i a m hm m' hm' =>
    funext M hM
    have h0 : pairing a i ≤ 0 := by omega
    simp only [interp_vcomp, interp_cupDots, interp_rhoInvNeg hD M hM i m' hm' h0, interp_delta]
    exact ((rhoNeg_spec hD i a h0 M hM).2.2.2.2 ⟨m, hm⟩ ⟨m', hm'⟩).trans (by simp [Fin.ext_iff])
  all_goals
    funext M hM
    simp_all [interp, add_assoc, mul_smul, add_smul, Pre.zigzagE, Pre.zigzagF]
  all_goals rfl

/-! ### The pseudofunctor `𝒜_{n+1} ⥤ᵖ Cat` -/

section Pseudofunctor

variable {a b b' c : TwoKM k n Λ α pairing}

/-- The functor `𝒱_a ⥤ 𝒱_b` attached to a 1-morphism `f : a ⟶ b` of `𝒜_{n+1}`: the restriction
of `(word f).functor D`. -/
def liftFunctor (f : a ⟶ b) :
    (D.wt (weight a)).FullSubcategory ⥤ (D.wt (weight b)).FullSubcategory :=
  (D.wt (weight b)).lift ((D.wt (weight a)).ι ⋙ (word f).functor D)
    (fun X => wt_eq f ▸ wt_shift hD (word f) X.property)

@[simp] lemma liftFunctor_obj_obj (f : a ⟶ b) (X : (D.wt (weight a)).FullSubcategory) :
    ((liftFunctor hD f).obj X).obj = ((word f).functor D).obj X.obj := rfl

@[simp] lemma liftFunctor_map_hom (f : a ⟶ b) {X Y : (D.wt (weight a)).FullSubcategory}
    (φ : X ⟶ Y) : ((liftFunctor hD f).map φ).hom = ((word f).functor D).map φ.hom := rfl

/-- The natural transformation attached to a formal 2-morphism. -/
noncomputable def liftNatTrans {f g : a ⟶ b} (p : Pre k α pairing (weight a) (word f) (word g)) :
    liftFunctor hD f ⟶ liftFunctor hD g where
  app X := ObjectProperty.homMk (interp hD p X.obj X.property)
  naturality X Y φ := by
    ext
    exact (interp_naturality hD p _ _ _ _ φ.hom).symm

@[simp] lemma liftNatTrans_app_hom {f g : a ⟶ b}
    (p : Pre k α pairing (weight a) (word f) (word g)) (X : (D.wt (weight a)).FullSubcategory) :
    ((liftNatTrans hD p).app X).hom = interp hD p X.obj X.property := rfl

/-- The action of the 2-representation on 2-morphisms (before bundling into `Cat`). -/
noncomputable def liftMap₂ {f g : a ⟶ b} (η : f ⟶ g) : liftFunctor hD f ⟶ liftFunctor hD g :=
  Quot.lift (liftNatTrans hD) (fun p q r => by
    ext X
    simp [interp_congr hD r]) η

@[simp] lemma liftMap₂_mk {f g : a ⟶ b} (p : Pre k α pairing (weight a) (word f) (word g)) :
    liftMap₂ hD (mk p : f ⟶ g) = liftNatTrans hD p := rfl

@[simp] lemma liftMap₂_app_hom {f g : a ⟶ b} (p : Pre k α pairing (weight a) (word f) (word g))
    (X : (D.wt (weight a)).FullSubcategory) :
    ((liftMap₂ hD (mk p : f ⟶ g)).app X).hom = interp hD p X.obj X.property := rfl

/-- The (identity) structure isomorphism `lift (𝟙 a) ≅ 𝟙`. -/
def liftMapId (a : TwoKM k n Λ α pairing) :
    (liftFunctor hD (𝟙 a)).toCatHom ≅ 𝟙 (Cat.of (D.wt (weight a)).FullSubcategory) :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The (identity) structure isomorphism `lift (f ≫ g) ≅ lift f ≫ lift g`. -/
def liftMapComp (f : a ⟶ b) (g : b ⟶ c) :
    (liftFunctor hD (f ≫ g)).toCatHom ≅ (liftFunctor hD f).toCatHom ≫ (liftFunctor hD g).toCatHom :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp] lemma liftMapId_hom_app_hom (a : TwoKM k n Λ α pairing)
    (X : (D.wt (weight a)).FullSubcategory) :
    ((liftMapId hD a).hom.toNatTrans.app X).hom = 𝟙 X.obj := rfl
@[simp] lemma liftMapId_inv_app_hom (a : TwoKM k n Λ α pairing)
    (X : (D.wt (weight a)).FullSubcategory) :
    ((liftMapId hD a).inv.toNatTrans.app X).hom = 𝟙 X.obj := rfl
@[simp] lemma liftMapComp_hom_app_hom (f : a ⟶ b) (g : b ⟶ c)
    (X : (D.wt (weight a)).FullSubcategory) :
    ((liftMapComp hD f g).hom.toNatTrans.app X).hom = 𝟙 _ := rfl
@[simp] lemma liftMapComp_inv_app_hom (f : a ⟶ b) (g : b ⟶ c)
    (X : (D.wt (weight a)).FullSubcategory) :
    ((liftMapComp hD f g).inv.toNatTrans.app X).hom = 𝟙 _ := rfl

omit [AddCommGroup Λ] in
@[simp] lemma cat_associator_hom_app_hom {a b c d : Λ}
    (F : Cat.of (D.wt a).FullSubcategory ⟶ Cat.of (D.wt b).FullSubcategory)
    (G : Cat.of (D.wt b).FullSubcategory ⟶ Cat.of (D.wt c).FullSubcategory)
    (H : Cat.of (D.wt c).FullSubcategory ⟶ Cat.of (D.wt d).FullSubcategory)
    (X : (D.wt a).FullSubcategory) :
    ((α_ F G H).hom.toNatTrans.app X).hom = 𝟙 _ := rfl

omit [AddCommGroup Λ] in
@[simp] lemma cat_leftUnitor_hom_app_hom {a b : Λ}
    (F : Cat.of (D.wt a).FullSubcategory ⟶ Cat.of (D.wt b).FullSubcategory)
    (X : (D.wt a).FullSubcategory) :
    ((λ_ F).hom.toNatTrans.app X).hom = 𝟙 _ := rfl

omit [AddCommGroup Λ] in
@[simp] lemma cat_rightUnitor_hom_app_hom {a b : Λ}
    (F : Cat.of (D.wt a).FullSubcategory ⟶ Cat.of (D.wt b).FullSubcategory)
    (X : (D.wt a).FullSubcategory) :
    ((ρ_ F).hom.toNatTrans.app X).hom = 𝟙 _ := rfl

/-- **The 2-representation of `𝒜_{n+1}` defined by a 2-representation datum** (Definition 4.2
`⟹` a 2-functor `𝒜_{n+1} → 𝔆𝔞𝔱`): `λ ↦ 𝒱_λ`, `E_i 1_λ ↦ E_i|_{𝒱_λ}`, `F_i 1_λ ↦ F_i|_{𝒱_λ}`,
`x_i ↦ x_i`, `τ_ij ↦ τ_ij`, `η_i ↦ η_i`, `ε_i ↦ ε_i`, and the formal inverses to the inverses
provided by (R4).  The structure isomorphisms `mapId`, `mapComp` are identities. -/
noncomputable def lift : TwoKM k n Λ α pairing ⥤ᵖ Cat.{v, u'} where
  obj a := Cat.of (D.wt (weight a)).FullSubcategory
  map f := (liftFunctor hD f).toCatHom
  map₂ η := (liftMap₂ hD η).toCatHom₂
  map₂_id f := by ext X; rfl
  map₂_comp := by
    rintro a b f g h ⟨p⟩ ⟨q⟩
    ext X; rfl
  mapId a := liftMapId hD a
  mapComp f g := liftMapComp hD f g
  map₂_whisker_left := by
    rintro a b c f g h ⟨p⟩
    ext X
    apply ObjectProperty.hom_ext
    simp
    rfl
  map₂_whisker_right := by
    rintro a b c f g ⟨p⟩ h
    ext X
    apply ObjectProperty.hom_ext
    simp
    rfl
  map₂_associator := by
    intro a b c d f g h
    ext X
    apply ObjectProperty.hom_ext
    simp
    rfl
  map₂_left_unitor := by
    intro a b f
    ext X
    apply ObjectProperty.hom_ext
    simp
    rfl
  map₂_right_unitor := by
    intro a b f
    ext X
    apply ObjectProperty.hom_ext
    simp
    rfl

@[simp] lemma lift_obj (a : TwoKM k n Λ α pairing) :
    (lift hD).obj a = Cat.of (D.wt (weight a)).FullSubcategory := rfl

@[simp] lemma lift_map (f : a ⟶ b) : (lift hD).map f = (liftFunctor hD f).toCatHom := rfl

@[simp] lemma lift_map₂ {f g : a ⟶ b} (η : f ⟶ g) :
    (lift hD).map₂ η = (liftMap₂ hD η).toCatHom₂ := rfl

/-! ### `k`-linearity on 2-morphisms -/

theorem liftMap₂_add {f g : a ⟶ b} (η θ : f ⟶ g) :
    liftMap₂ hD (η + θ) = liftMap₂ hD η + liftMap₂ hD θ := by
  rcases η with ⟨p⟩; rcases θ with ⟨q⟩
  ext X
  rfl

theorem liftMap₂_smul {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    liftMap₂ hD (r • η) = r • liftMap₂ hD η := by
  rcases η with ⟨p⟩
  ext X
  rfl

/-- The action of the 2-representation on 2-morphisms is `k`-linear. -/
noncomputable def liftMap₂Linear (f g : a ⟶ b) :
    (f ⟶ g) →ₗ[k] (liftFunctor hD f ⟶ liftFunctor hD g) where
  toFun := liftMap₂ hD
  map_add' := liftMap₂_add hD
  map_smul' := liftMap₂_smul hD

/-- `k`-linearity of `lift` on 2-morphisms (sums). -/
theorem lift_map₂_add {f g : a ⟶ b} (η θ : f ⟶ g) :
    ((lift hD).map₂ (η + θ)).toNatTrans =
      (liftMap₂ hD η + liftMap₂ hD θ : liftFunctor hD f ⟶ liftFunctor hD g) :=
  liftMap₂_add hD η θ

/-- `k`-linearity of `lift` on 2-morphisms (scalars). -/
theorem lift_map₂_smul {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    ((lift hD).map₂ (r • η)).toNatTrans =
      (r • liftMap₂ hD η : liftFunctor hD f ⟶ liftFunctor hD g) :=
  liftMap₂_smul hD r η

/-! ### Values on the generators -/

section GeneratorValues

variable (X : (D.wt (weight a)).FullSubcategory)

@[simp] lemma lift_map_E_obj (i : Fin n) (h : weight a + α i = weight b) :
    (((lift hD).map (E i a b h)).toFunctor.obj X).obj = (D.E i).obj X.obj := rfl

@[simp] lemma lift_map_F_obj (i : Fin n) (h : weight a - α i = weight b) :
    (((lift hD).map (F i a b h)).toFunctor.obj X).obj = (D.F i).obj X.obj := rfl

@[simp] lemma lift_map_E_map (i : Fin n) (h : weight a + α i = weight b)
    {X Y : (D.wt (weight a)).FullSubcategory} (φ : X ⟶ Y) :
    (((lift hD).map (E i a b h)).toFunctor.map φ).hom = (D.E i).map φ.hom := rfl

@[simp] lemma lift_map_F_map (i : Fin n) (h : weight a - α i = weight b)
    {X Y : (D.wt (weight a)).FullSubcategory} (φ : X ⟶ Y) :
    (((lift hD).map (F i a b h)).toFunctor.map φ).hom = (D.F i).map φ.hom := rfl

@[simp] lemma lift_map₂_x (i : Fin n) (h : weight a + α i = weight b) :
    (((lift hD).map₂ (x i h)).toNatTrans.app X).hom = (D.x i).app X.obj := rfl

@[simp] lemma lift_map₂_τ (i j : Fin n) (h₁ : weight a + α j = weight b)
    (h₂ : weight b + α i = weight c) (h₃ : weight a + α i = weight b')
    (h₄ : weight b' + α j = weight c) :
    (((lift hD).map₂ (τ i j h₁ h₂ h₃ h₄)).toNatTrans.app X).hom = (D.τ i j).app X.obj := rfl

@[simp] lemma lift_map₂_η (i : Fin n) (h₁ : weight a + α i = weight b)
    (h₂ : weight b - α i = weight a) :
    (((lift hD).map₂ (η i h₁ h₂)).toNatTrans.app X).hom = (D.η i).app X.obj := rfl

@[simp] lemma lift_map₂_ε (i : Fin n) (h₁ : weight a - α i = weight b)
    (h₂ : weight b + α i = weight a) :
    (((lift hD).map₂ (ε i h₁ h₂)).toNatTrans.app X).hom = (D.ε i).app X.obj := rfl

@[simp] lemma lift_map₂_σInv (i j : Fin n) (hij : i ≠ j) (h₁ : weight a + α j = weight b)
    (h₂ : weight b - α i = weight c) (h₃ : weight a - α i = weight b')
    (h₄ : weight b' + α j = weight c) :
    (((lift hD).map₂ (σInv i j hij h₁ h₂ h₃ h₄)).toNatTrans.app X).hom =
      (haveI := hD.sigma_iso i j hij; inv (D.σ i j)).app X.obj := rfl

/-- The formal inverse of `ρ_{i,λ}` goes to the (chosen) inverse of `ρ_{i,λ}`. -/
lemma lift_map₂_ρInv (i : Fin n) (h₁ : weight a + α i = weight b)
    (h₂ : weight b - α i = weight a) (h₃ : weight a - α i = weight b')
    (h₄ : weight b' + α i = weight a) :
    (((lift hD).map₂ (ρInv i h₁ h₂ h₃ h₄)).toNatTrans.app X).hom =
      rhoInvApp hD i (weight a) X.obj X.property := rfl

lemma lift_map₂_ρInvPos (i : Fin n) (m : ℕ) (hm : m < (pairing (weight a) i).toNat)
    (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a)
    (h0 : 0 ≤ pairing (weight a) i) :
    (((lift hD).map₂ (ρInvPos i m hm h₁ h₂)).toNatTrans.app X).hom =
      rhoPosγ hD i (weight a) h0 X.obj X.property ⟨m, hm⟩ := rfl

lemma lift_map₂_ρInvNeg (i : Fin n) (m : ℕ) (hm : m < (-pairing (weight a) i).toNat)
    (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a)
    (h0 : pairing (weight a) i ≤ 0) :
    (((lift hD).map₂ (ρInvNeg i m hm h₁ h₂)).toNatTrans.app X).hom =
      rhoNegδ hD i (weight a) h0 X.obj X.property ⟨m, hm⟩ := rfl

end GeneratorValues

/-- **Every 2-morphism of `𝒜_{n+1}` acts by a diagram**: the components of the image of a
2-morphism `η : f ⟶ g` of `𝒜_{n+1}` under `lift hD` form a family in the inductive class
`CatSW.Diag` (`TwoRep/Diagrams.lean`, with no central elements). -/
theorem lift_map₂_isDiag {f g : a ⟶ b} (η : f ⟶ g) :
    Diag D pairing (noCentral D) (weight a) (word f) (word g)
      (fun M h => (((lift hD).map₂ η).toNatTrans.app ⟨M, h⟩).hom) := by
  rcases η with ⟨p⟩
  exact interp_diag hD p

end Pseudofunctor

end TwoKM

end CatSW
