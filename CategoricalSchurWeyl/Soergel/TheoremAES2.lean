/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremAES1
public import CategoricalSchurWeyl.DoubleCentralizer.Central
public import CategoricalSchurWeyl.DoubleCentralizer.LocalFullness

/-!
# Theorem A, essential surjectivity (2): central elements (Lemma 6.10)

The central elements of `𝒱_{m,n}` are the left multiplications `λ_p^M`, `p ∈ R^{L(μ)}`, on the
objects `M` of weight `μ` (`Vmn.lamp`, Soergel/CentralLocal.lean).  We define

* `lampV p M : M ⟶ M` (`λ_p^M` as a morphism of `𝒱_{m,n}`);
* the central system `Zsys τ : CentralSystem (D τ)`: for a weight `lam`, `Zsys τ lam` is the set of
  families `z` such that for every weak composition `μ` with `ofComp μ = lam` there is
  `p ∈ R^{L(μ)}` with `z M = λ_p^M` for all `M` of weight `lam`.  Since `ofComp` is injective,
  for `lam = ofComp μ` these are exactly the families `λ_p`; for `lam` outside the support (where
  all objects are zero) the condition is empty and `Zsys τ lam` contains every family.

and prove

* `Zsys_isNatural` (`hZnat`);
* `hbase`: every `𝒢`-linear endomorphism of the identity functor of `𝒱_lam`
  (`𝒢 = Set.range (Φ τ).obj`) is in `Zsys τ lam` (from `Vmn.central_eq_lamp`);
* `respectsCentral` (**Lemma 6.10**, `lem:Rlinear`, needs `n ≥ 1`): every strongly equivariant
  endofunctor `G` of `𝒱_{m,n}` satisfies `G(λ_p^M) = λ_p^{G(M)}`.

## Proof of Lemma 6.10

The `p` respected by `G` form a subalgebra (`respSub`); by `invariants_eq_adjoin_esymm` it
suffices to treat `e_r` of a block (`respLamp_all`, with the combinatorial `blockOf_cases`).
For a block `i + 1` (first variable `ξ`) we apply `StrEquivEnd.map_central_of_charPoly` with
`X = E_i` and the dot (`respLamp_E`): the relation (6.1) is `E_global_rel` (from the local
`E_local_rel`, through `EpieceIso`/`xGlobal_piece`) and the freeness is `E_global_indep`
(from `KLLocal.E_tensor_unique`).  For the first block (last variable `ξ'`) we use `X = F_1`
(`n ≥ 1`) and the downward dot `downDot` (`respLamp_F`); `downDot_piece` shows that on weight
pieces it is the multiplication by `ξ` on `F_i(ν)` (`dotFShift`): the local computation
`local_downDot` is the dual basis identity `KLLocal.dual_basis_right` applied to the explicit
unit `KLLocal.cupLocal_one`, and `downDot_piece_aux` transports it through
`cupGlobal_piece`, `capGlobal_piece`, `EpieceIso_inv_xGlobal`, `FpieceIso_naturality`.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-! ### The relation (6.1) and freeness for the dot of `E_i` -/

omit [IsDomain k] in
/-- Powers of `f ▷ P` on pure tensors. -/
lemma endPow_whiskerRight_toLin_tmul {A B C : GrAlg k} {X : A ⟶ B} (f : X ⟶ X) (P : B ⟶ C)
    (r : ℕ) (x : X) (y : P) :
    (endPow (f ▷ P) r).toLin (tmul x y) = tmul ((f.toLin)^[r] x) y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (f ▷ P).toLin ((endPow (f ▷ P) r).toLin (tmul x y)) = _
    rw [ih]; rfl

section Elocal

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

omit [IsDomain k] in
lemma val_dotE_iterate (r : ℕ) (x : CatSW.Bim k μ ν) :
    ringBimod.val ((KLLocal.dotE (k := k) hs).toLin^[r] x) =
      (MvPolynomial.X hs.q) ^ r * ringBimod.val x := by
  induction r with
  | zero => rw [Function.iterate_zero, pow_zero, one_mul]; rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine (KLLocal.val_dotE hs _).trans ?_
    rw [ih, pow_succ]; ring

omit [IsDomain k] in
/-- The relation (6.1) for the dot of `E_i(μ)`, at the level of elements. -/
lemma dotE_iterate_card (x : CatSW.Bim k μ ν) :
    (KLLocal.dotE (k := k) hs).toLin^[μ.1 i.succ] x =
      ∑ r : Fin (μ.1 i.succ), ((-1 : k) ^ (μ.1 i.succ - r + 1)) •
        (CatSW.Bim k μ ν).ract (Rinv.esymm (L μ) hs.q (μ.1 i.succ - r))
          ((KLLocal.dotE (k := k) hs).toLin^[r] x) := by
  apply ringBimod.ext
  simp only [ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_ract, val_dotE_iterate,
    Rinv.coe_esymm]
  have := distinguished_pow_eq (k := k) (T := blockOf (L μ) hs.q) (q := hs.q) (self_mem_blockOf _ _)
  rw [show (blockOf (L μ) hs.q).card = μ.1 i.succ from hs.card_Yb] at this
  rw [this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

omit [IsDomain k] in
/-- The relation (6.1) on `E_i(μ){t} ⊗ P`. -/
lemma E_local_rel {C : GrAlg k} (P : Rinv k m (L μ) ⟶ C) :
    endPow (dotShift hs ▷ P) (μ.1 i.succ) = ∑ r : Fin (μ.1 i.succ),
      endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ lmul P (((-1 : k) ^ (μ.1 i.succ - r + 1)) •
        Rinv.esymm (L μ) hs.q (μ.1 i.succ - r))) := by
  apply GrAlg.hom₂_ext_comp
  intro x y
  rw [endPow_whiskerRight_toLin_tmul, sum₂_toLin, LinearMap.sum_apply]
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.whiskerLeft_toLin_tmul,
    endPow_whiskerRight_toLin_tmul, lmul_toLin, map_smul, LinearMap.smul_apply,
    tmul_smul_right]
  change tmul (M := Ep k i μ ν) (N := P) ((KLLocal.dotE (k := k) hs).toLin^[μ.1 i.succ] x) y = _
  rw [dotE_iterate_card hs x]
  refine (tmul_sum_left (M := Ep k i μ ν) (N := P) _ _ _).trans
    (Finset.sum_congr rfl fun r _ => ?_)
  refine (tmul_smul_left (M := Ep k i μ ν) (N := P) _ _ _).trans ?_
  congr 1
  exact tmul_ract (M := Ep k i μ ν) (N := P) _ _ _

omit [IsDomain k] in
lemma dotE_iterate_zE_zero (r : ℕ) :
    (KLLocal.dotE (k := k) hs).toLin^[r] (KLLocal.zE hs 0) = KLLocal.zE hs r := by
  apply ringBimod.ext
  rw [val_dotE_iterate]
  simp [KLLocal.zE]

/-- Uniqueness of the coefficients of `1, x, …, x^{b-1}` on `E_i(μ){t} ⊗ P`. -/
lemma E_local_indep {C : GrAlg k} (P : Rinv k m (L μ) ⟶ C) (β β' : Fin (μ.1 i.succ) → (P ⟶ P))
    (h : ∑ r : Fin (μ.1 i.succ), endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ β r) =
      ∑ r : Fin (μ.1 i.succ), endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ β' r)) : β = β' := by
  funext r
  apply GrBimod.hom_ext_apply
  intro y
  have key : ∀ (r : ℕ) (γ : P ⟶ P),
      (endPow (dotShift hs ▷ P) r ≫ (Ep k i μ ν ◁ γ)).toLin
        (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) y) =
      tmul (M := CatSW.Bim k μ ν) (N := P) (KLLocal.zE hs r) (γ.toLin y) := by
    intro r γ
    rw [GrAlg.comp₂_toLin, LinearMap.comp_apply]
    refine (congrArg (Ep k i μ ν ◁ γ).toLin
      (endPow_whiskerRight_toLin_tmul (dotShift hs) P r _ _)).trans ?_
    change tmul (M := Ep k i μ ν) (N := P)
      ((KLLocal.dotE (k := k) hs).toLin^[r] (KLLocal.zE hs 0)) (γ.toLin y) = _
    rw [dotE_iterate_zE_zero]
    rfl
  have e := congrArg (fun f => f.toLin (tmul (M := Ep k i μ ν) (N := P) (KLLocal.zE hs 0) y)) h
  simp only [sum₂_toLin, LinearMap.sum_apply, key] at e
  have e' := KLLocal.E_tensor_unique hs P (fun r => (β r).toLin y) (fun r => (β' r).toLin y) e
  exact congrFun e' r

omit [IsDomain k] in
lemma pieceMap_endPow {A : WeakComp n m → GrAlg k} {B : GrAlg k} {M : GrBimod (GrAlg.pi A) B}
    (f : M ⟶ M) (ν : WeakComp n m) (r : ℕ) :
    pieceMap (endPow f r) ν = endPow (pieceMap f ν) r :=
  map_endPow (pieceFunctor A B ν) f r

omit [IsDomain k] in
lemma pieceMap_sum {A : WeakComp n m → GrAlg k} {B : GrAlg k} {M M' : GrBimod (GrAlg.pi A) B}
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ M')) (ν : WeakComp n m) :
    pieceMap (∑ j ∈ s, f j) ν = ∑ j ∈ s, pieceMap (f j) ν :=
  (pieceFunctor A B ν).map_sum f s

omit [IsDomain k] in
lemma E_piece_pow (M : AA k n m ⟶ RR k m) (r : ℕ) :
    pieceMap (endPow (xGlobal i ▷ M) r) ν ≫ (EpieceIso hs M).hom =
      (EpieceIso hs M).hom ≫ endPow (dotShift hs ▷ piece M μ) r := by
  rw [pieceMap_endPow]
  exact (endPow_comm (xGlobal_piece hs M).symm r).symm

omit [IsDomain k] in
lemma E_piece_sum (M : AA k n m ⟶ RR k m) (β : Fin (μ.1 i.succ) → (M ⟶ M)) :
    pieceMap (∑ r : Fin (μ.1 i.succ), endPow (xGlobal i ▷ M) r ≫ (Ebimod k m i ◁ β r)) ν ≫
        (EpieceIso hs M).hom =
      (EpieceIso hs M).hom ≫ ∑ r : Fin (μ.1 i.succ),
        endPow (dotShift hs ▷ piece M μ) r ≫ (Ep k i μ ν ◁ pieceMap (β r) μ) := by
  rw [pieceMap_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pieceMap_comp, Category.assoc]
  erw [EpieceIso_naturality hs (β r)]
  rw [← Category.assoc, E_piece_pow, Category.assoc]
  rfl

omit [IsDomain k] in
lemma pieceMap_lamp (p : Rinv k m (L μ)) (M : AA k n m ⟶ RR k m) :
    pieceMap (lamp p M) μ = lmul (piece M μ) p := by
  rw [lamp, pieceMap_lmul, GrAlg.pi.single_apply_self]

omit [IsDomain k] in
lemma E_global_rel (M : AA k n m ⟶ RR k m) (hM : wtZ k m (ofComp μ) M) :
    endPow (xGlobal i ▷ M) (μ.1 i.succ) = ∑ r : Fin (μ.1 i.succ),
      endPow (xGlobal i ▷ M) r ≫ (Ebimod k m i ◁ lamp (((-1 : k) ^ (μ.1 i.succ - r + 1)) •
        Rinv.esymm (L μ) hs.q (μ.1 i.succ - r)) M) := by
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = ν
  · subst hν
    rw [← cancel_mono (EpieceIso hs M).hom, E_piece_pow, E_piece_sum]
    simp only [pieceMap_lamp]
    rw [E_local_rel hs (piece M μ)]
  · have hz : Limits.IsZero (piece (Ebimod k m i ≫ M) ν') := by
      refine wtZ.E hM i ν' fun he => hν (ofComp_injective ?_)
      rw [he, (stepRel_iff_ofComp (i := i)).1 hs]
    exact hz.eq_of_src _ _

include hs in
lemma E_global_indep (N : AA k n m ⟶ RR k m) (hN : wtZ k m (ofComp μ) N)
    (β β' : Fin (μ.1 i.succ) → (N ⟶ N))
    (h : ∑ r : Fin (μ.1 i.succ), endPow (xGlobal i ▷ N) r ≫ (Ebimod k m i ◁ β r) =
      ∑ r : Fin (μ.1 i.succ), endPow (xGlobal i ▷ N) r ≫ (Ebimod k m i ◁ β' r)) : β = β' := by
  have hloc := E_local_indep hs (piece N μ) (fun r => pieceMap (β r) μ)
    (fun r => pieceMap (β' r) μ) (by
      rw [← cancel_epi (EpieceIso hs N).hom, ← E_piece_sum, ← E_piece_sum, h])
  funext r
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = μ
  · subst hν; exact congrFun hloc r
  · exact (hN ν' fun he => hν (ofComp_injective he)).eq_of_src _ _

end Elocal

/-! ### The relation (6.1) and freeness for multiplication by `ξ'` on `F_i` -/

section Flocal

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

/-- Multiplication by the distinguished variable `ξ` on `F_i(ν){t} = Fp k i μ ν` (the
"downward dot", see `downDot_piece`). -/
noncomputable def dotFShift : Fp k i μ ν ⟶ Fp k i μ ν :=
  (shiftIso (CatSW.Bim k ν μ) _).hom ≫ KLLocal.dotF hs ≫ (shiftIso (CatSW.Bim k ν μ) _).inv

omit [IsDomain k] in
@[simp] lemma dotFShift_toLin :
    (dotFShift (k := k) hs).toLin = (KLLocal.dotF (k := k) hs).toLin := rfl

omit [IsDomain k] in
lemma val_dotF_iterate (r : ℕ) (x : CatSW.Bim k ν μ) :
    ringBimod.val ((KLLocal.dotF (k := k) hs).toLin^[r] x) =
      (MvPolynomial.X hs.q) ^ r * ringBimod.val x := by
  induction r with
  | zero => rw [Function.iterate_zero, pow_zero, one_mul]; rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine (KLLocal.val_dotF hs _).trans ?_
    rw [ih, pow_succ]; ring

omit [IsDomain k] in
/-- The relation (6.1) for `ξ` on `F_i(ν)`, at the level of elements. -/
lemma dotF_iterate_card (x : CatSW.Bim k ν μ) :
    (KLLocal.dotF (k := k) hs).toLin^[μ.1 i.castSucc + 1] x =
      ∑ r : Fin (μ.1 i.castSucc + 1), ((-1 : k) ^ (μ.1 i.castSucc + 1 - r + 1)) •
        (CatSW.Bim k ν μ).ract (Rinv.esymm (L ν) hs.q (μ.1 i.castSucc + 1 - r))
          ((KLLocal.dotF (k := k) hs).toLin^[r] x) := by
  apply ringBimod.ext
  simp only [ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_ract, val_dotF_iterate,
    Rinv.coe_esymm]
  have := distinguished_pow_eq (k := k) (T := blockOf (L ν) hs.q) (q := hs.q)
    (self_mem_blockOf _ _)
  rw [show (blockOf (L ν) hs.q).card = μ.1 i.castSucc + 1 from hs.card_Zb] at this
  rw [this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

omit [IsDomain k] in
/-- The relation (6.1) on `F_i(ν){t} ⊗ P`. -/
lemma F_local_rel {C : GrAlg k} (P : Rinv k m (L ν) ⟶ C) :
    endPow (dotFShift hs ▷ P) (μ.1 i.castSucc + 1) = ∑ r : Fin (μ.1 i.castSucc + 1),
      endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ lmul P
        (((-1 : k) ^ (μ.1 i.castSucc + 1 - r + 1)) •
          Rinv.esymm (L ν) hs.q (μ.1 i.castSucc + 1 - r))) := by
  apply GrAlg.hom₂_ext_comp
  intro x y
  rw [endPow_whiskerRight_toLin_tmul, sum₂_toLin, LinearMap.sum_apply]
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.whiskerLeft_toLin_tmul,
    endPow_whiskerRight_toLin_tmul, lmul_toLin, map_smul, LinearMap.smul_apply,
    tmul_smul_right]
  change tmul (M := Fp k i μ ν) (N := P)
    ((KLLocal.dotF (k := k) hs).toLin^[μ.1 i.castSucc + 1] x) y = _
  rw [dotF_iterate_card hs x]
  refine (tmul_sum_left (M := Fp k i μ ν) (N := P) _ _ _).trans
    (Finset.sum_congr rfl fun r _ => ?_)
  refine (tmul_smul_left (M := Fp k i μ ν) (N := P) _ _ _).trans ?_
  congr 1
  exact tmul_ract (M := Fp k i μ ν) (N := P) _ _ _

omit [IsDomain k] in
lemma dotF_iterate_zF_zero (r : ℕ) :
    (KLLocal.dotF (k := k) hs).toLin^[r] (KLLocal.zF hs 0) = KLLocal.zF hs r := by
  apply ringBimod.ext
  rw [val_dotF_iterate]
  simp [KLLocal.zF]

/-- Uniqueness of the coefficients of `1, ξ, …, ξ^{b-1}` on `F_i(ν){t} ⊗ P`. -/
lemma F_local_indep {C : GrAlg k} (P : Rinv k m (L ν) ⟶ C)
    (β β' : Fin (μ.1 i.castSucc + 1) → (P ⟶ P))
    (h : ∑ r : Fin (μ.1 i.castSucc + 1), endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ β r) =
      ∑ r : Fin (μ.1 i.castSucc + 1), endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ β' r)) :
    β = β' := by
  funext r
  apply GrBimod.hom_ext_apply
  intro y
  have key : ∀ (r : ℕ) (γ : P ⟶ P),
      (endPow (dotFShift hs ▷ P) r ≫ (Fp k i μ ν ◁ γ)).toLin
        (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) y) =
      tmul (M := CatSW.Bim k ν μ) (N := P) (KLLocal.zF hs r) (γ.toLin y) := by
    intro r γ
    rw [GrAlg.comp₂_toLin, LinearMap.comp_apply]
    refine (congrArg (Fp k i μ ν ◁ γ).toLin
      (endPow_whiskerRight_toLin_tmul (dotFShift hs) P r _ _)).trans ?_
    change tmul (M := Fp k i μ ν) (N := P)
      ((KLLocal.dotF (k := k) hs).toLin^[r] (KLLocal.zF hs 0)) (γ.toLin y) = _
    rw [dotF_iterate_zF_zero]
    rfl
  have e := congrArg (fun f => f.toLin (tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs 0) y)) h
  simp only [sum₂_toLin, LinearMap.sum_apply, key] at e
  have e' := KLLocal.F_tensor_unique hs P (fun r => (β r).toLin y) (fun r => (β' r).toLin y) e
  exact congrFun e' r

end Flocal

/-! ### Central elements -/

/-- `λ_p^M` as an endomorphism in `𝒱_{m,n}`. -/
noncomputable def lampV {μ : WeakComp n m} (p : Rinv k m (L μ)) (M : Vcat k n m) : M ⟶ M :=
  ObjectProperty.homMk (lamp p M.obj)

omit [IsDomain k] in
@[simp] lemma lampV_hom {μ : WeakComp n m} (p : Rinv k m (L μ)) (M : Vcat k n m) :
    (lampV p M).hom = lamp p M.obj := rfl

/-- The central system of `𝒱_{m,n}`: left multiplications by polynomials `p ∈ R^{L(μ)}` on the
objects of weight `μ` (see the module docstring for weights outside the support). -/
def Zsys : CentralSystem (D τ) := fun lam =>
  {z | ∀ μ : WeakComp n m, ofComp μ = lam →
    ∃ p : Rinv k m (L μ), ∀ (M : Vcat k n m) (h : (D τ).wt lam M), z M h = lampV p M}

omit [IsDomain k] in
lemma lampV_mul {μ : WeakComp n m} (p q : Rinv k m (L μ)) (M : Vcat k n m) :
    lampV (p * q) M = lampV q M ≫ lampV p M :=
  ObjectProperty.hom_ext _ (lamp_mul p q M.obj)

omit [IsDomain k] in
lemma lampV_add {μ : WeakComp n m} (p q : Rinv k m (L μ)) (M : Vcat k n m) :
    lampV (p + q) M = lampV p M + lampV q M :=
  ObjectProperty.hom_ext _ (lamp_add p q M.obj)

omit [IsDomain k] in
lemma lampV_algebraMap {μ : WeakComp n m} (c : k) {M : Vcat k n m}
    (hM : wtZ k m (ofComp μ) M.obj) :
    lampV (algebraMap k (Rinv k m (L μ)) c) M = c • 𝟙 M := by
  apply ObjectProperty.hom_ext
  change lamp _ M.obj = c • 𝟙 M.obj
  rw [Algebra.algebraMap_eq_smul_one, lamp_smul, lamp_one hM]

omit [IsDomain k] in
lemma Vcat_endPow_hom {X : Vcat k n m} (f : X ⟶ X) (r : ℕ) : (endPow f r).hom = endPow f.hom r :=
  map_endPow (PV k n m).ι f r

omit [IsDomain k] in
lemma Vcat_sum_hom {X Y : Vcat k n m} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ j ∈ s, f j).hom = ∑ j ∈ s, (f j).hom :=
  (PV k n m).ι.map_sum f s

/-- The central elements are natural (`hZnat`). -/
theorem Zsys_isNatural : (Zsys τ).IsNatural := by
  intro lam z hz M M' h h' f
  by_cases hl : ∃ μ : WeakComp n m, ofComp μ = lam
  · obtain ⟨μ, hμ⟩ := hl
    obtain ⟨p, hp⟩ := hz μ hμ
    rw [hp M h, hp M' h']
    exact ObjectProperty.hom_ext _ (lamp_naturality p f.hom)
  · have hM := D_hzero τ lam (fun ⟨μ, hμ⟩ => hl ⟨μ, hμ⟩) M h
    exact hM.eq_of_src _ _

/-- `hbase`: the `𝒢`-linear endomorphisms of the identity of `𝒱_lam` are central elements. -/
theorem hbase (lam : Wt n) :
    LinFamily (Set.range (Φ τ).obj) lam .one .one ⊆ Zsys τ lam := by
  rintro z ⟨hnat, hcomp⟩ μ rfl
  obtain ⟨p, hp⟩ := central_eq_lamp (k := k) μ
    (fun M hM => (z ⟨M, hM.1⟩ hM.2).hom)
    (fun M M' hM hM' f => congrArg (fun f => f.hom)
      (hnat ⟨M, hM.1⟩ ⟨M', hM'.1⟩ hM.2 hM'.2 (ObjectProperty.homMk f)))
    (fun M hM B hB hMB => by
      have e := hcomp ((Φ τ).obj ⟨B, hB⟩) ⟨_, rfl⟩ ⟨M, hM.1⟩ hM.2
      simp only [StrEquivEnd.ζW_one_hom_app] at e
      exact (congrArg (fun f => f.hom) e).symm)
  exact ⟨p, fun M h => ObjectProperty.hom_ext _ (hp M.obj ⟨M.property, h⟩)⟩

/-- `G` respects the left multiplication by `p` on objects of weight `μ`. -/
def RespLamp (G : StrEquivEnd (D τ)) {μ : WeakComp n m} (p : Rinv k m (L μ)) : Prop :=
  ∀ (M : Vcat k n m) (_ : (D τ).wt (ofComp μ) M), G.G.map (lampV p M) = lampV p (G.G.obj M)

/-- The polynomials `p` such that `G` respects `λ_p` form a subalgebra of `R^{L(μ)}` (`G` is
additive and `k`-linear, and `p ↦ λ_p` is a `k`-algebra map). -/
def respSub (G : StrEquivEnd (D τ)) (μ : WeakComp n m) : Subalgebra k (Rinv k m (L μ)) where
  carrier := {p | RespLamp τ G p}
  mul_mem' {p q} hp hq M h := by
    simp only [Set.mem_ofPred_eq] at hp hq
    rw [lampV_mul, G.G.map_comp, hp M h, hq M h, lampV_mul]
  add_mem' {p q} hp hq M h := by
    simp only [Set.mem_ofPred_eq] at hp hq
    rw [lampV_add, G.G.map_add, hp M h, hq M h, lampV_add]
  algebraMap_mem' c M h := by
    rw [lampV_algebraMap c h, lampV_algebraMap c (G.map_wt _ M h), Functor.map_smul,
      CategoryTheory.Functor.map_id]

/-- Lemma 6.10, `E`-case: `G` respects `λ_{e_r}` for the elementary symmetric polynomials of the
block `i + 1` of `μ` (our indexing), whose first variable `ξ = xi μ i h` is singled out by
`E_i(μ)`.  Proof: the abstract Lemma 6.10 (`StrEquivEnd.map_central_of_charPoly`) with `X = E_i`,
`x` the dot, `d = μ_{i+1}`, `c_r = (-1)^{d-r+1} λ_{e_{d-r}}` (the relation (6.1),
`E_global_rel`) and the freeness of `E_i(μ) ⊗ M` (`E_global_indep`). -/
theorem respLamp_E (G : StrEquivEnd (D τ)) (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ)
    (r : ℕ) (hr : 1 ≤ r) (hrb : r ≤ μ.1 i.succ) :
    RespLamp τ G (Rinv.esymm (L μ) (xi μ i h) r) := by
  have hs : CatSW.StepRel i μ (addAlpha μ i h) := StepRel.of_addAlpha h
  let b := μ.1 i.succ
  let cE : Fin b → Rinv k m (L μ) := fun r =>
    ((-1 : k) ^ (b - r + 1)) • Rinv.esymm (L μ) hs.q (b - r)
  have key := fun r => G.map_central_of_charPoly (ofComp μ) (.E i) (fun M _ => ((D τ).x i).app M)
    (Diag.dot (pairing := pairing) _ i) b (fun r M _ => lampV (cE r) M)
    (fun M hM => ObjectProperty.hom_ext _ (by
      erw [Vcat_endPow_hom, Vcat_sum_hom]
      refine (E_global_rel hs M.obj hM).trans (Finset.sum_congr rfl fun r _ => ?_)
      rw [ObjectProperty.FullSubcategory.comp_hom]
      erw [Vcat_endPow_hom]
      rfl))
    (fun N hN β β' hβ => by
      have e := congrArg (fun f => f.hom) hβ
      simp only [Vcat_sum_hom, ObjectProperty.FullSubcategory.comp_hom] at e
      have e' : ∑ r : Fin b, endPow (xGlobal i ▷ N.obj) r ≫ (Ebimod k m i ◁ (β r).hom) =
          ∑ r : Fin b, endPow (xGlobal i ▷ N.obj) r ≫ (Ebimod k m i ◁ (β' r).hom) := by
        refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (e.trans
          (Finset.sum_congr rfl fun r _ => ?_))
        · erw [Vcat_endPow_hom]; rfl
        · erw [Vcat_endPow_hom]; rfl
      have := E_global_indep hs N.obj hN (fun r => (β r).hom) (fun r => (β' r).hom) e'
      funext r
      exact ObjectProperty.hom_ext _ (congrFun this r)) r
  -- `key ⟨b - r, _⟩` says that `G` respects `(-1)^(r+1) e_r`
  have hmem : cE ⟨b - r, by omega⟩ ∈ respSub τ G μ := fun M hM => key _ M hM
  have hc : cE ⟨b - r, by omega⟩ = ((-1 : k) ^ (r + 1)) • Rinv.esymm (L μ) (xi μ i h) r := by
    simp only [cE]
    congr 2 <;> omega
  rw [hc] at hmem
  have := (respSub τ G μ).smul_mem hmem ((-1 : k) ^ (r + 1))
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this

/-! ### The downward dot on weight pieces -/

section DownLocal

variable {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν)

/-- The local mate of the dot is the multiplication by `ξ` on `F_i(ν)`. -/
lemma local_downDot {C : GrAlg k} (P : Rinv k m (L ν) ⟶ C) :
    (λ_ (Fp k i μ ν ≫ P)).inv ≫ cupShift hs ▷ (Fp k i μ ν ≫ P) ≫
      (α_ (Fp k i μ ν) (Ep k i μ ν) (Fp k i μ ν ≫ P)).hom ≫
      Fp k i μ ν ◁ (dotShift hs ▷ (Fp k i μ ν ≫ P)) ≫
      Fp k i μ ν ◁ ((α_ (Ep k i μ ν) (Fp k i μ ν) P).inv ≫ capShift hs ▷ P ≫ (λ_ P).hom) =
    dotFShift hs ▷ P := by
  apply GrAlg.hom₂_ext_comp
  intro f p
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.leftUnitor_inv_toLin,
    GrAlg.whiskerRight_toLin_tmul]
  have hcup : (cupShift hs).toLin (1 : Rinv k m (L μ)) =
      ∑ j ∈ Finset.range (μ.1 i.castSucc + 1), ((-1 : k) ^ (μ.1 i.castSucc - j)) •
        tmul (M := Fp k i μ ν) (N := Ep k i μ ν) (KLLocal.zF hs j)
          (KLLocal.eXE hs (μ.1 i.castSucc - j)) := by
    have h2 : (cupShift hs).toLin (1 : Rinv k m (L μ)) =
        ((shiftIso (Bim k ν μ) _).inv ▷ Bim k μ ν ≫ Fp k i μ ν ◁ (shiftIso (Bim k μ ν) _).inv).toLin
          ((KLLocal.cupLocal hs).toLin (1 : Rinv k m (L μ))) := rfl
    rw [h2]
    refine (congrArg (DFunLike.coe ((shiftIso (Bim k ν μ) _).inv ▷ Bim k μ ν ≫
      Fp k i μ ν ◁ (shiftIso (Bim k μ ν) _).inv).toLin) (KLLocal.cupLocal_one (k := k) hs)).trans ?_
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (map_smul _ _ _).trans ?_
    rfl
  let T := (α_ (Fp k i μ ν) (Ep k i μ ν) (Fp k i μ ν ≫ P)).hom ≫
      Fp k i μ ν ◁ (dotShift hs ▷ (Fp k i μ ν ≫ P)) ≫
      Fp k i μ ν ◁ ((α_ (Ep k i μ ν) (Fp k i μ ν) P).inv ≫ capShift hs ▷ P ≫ (λ_ P).hom)
  let a := μ.1 i.castSucc
  let cap : ℕ → Rinv k m (L ν) := fun j =>
    (KLLocal.capLocal hs).toLin (tmul (M := CatSW.Bim k μ ν) (N := CatSW.Bim k ν μ)
      ((KLLocal.dotE hs).toLin (KLLocal.eXE hs (a - j))) f)
  have e1 : T.toLin (tmul (M := Fp k i μ ν ≫ Ep k i μ ν) (N := Fp k i μ ν ≫ P)
      ((cupShift hs).toLin (1 : Rinv k m (L μ))) (tmul f p)) =
      ∑ j ∈ Finset.range (a + 1), ((-1 : k) ^ (a - j)) •
        tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs j) (P.lact (cap j) p) := by
    rw [hcup]
    refine (congrArg T.toLin (tmul_sum_left (M := Fp k i μ ν ≫ Ep k i μ ν)
      (N := Fp k i μ ν ≫ P) _ _ _)).trans ?_
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (congrArg T.toLin (tmul_smul_left (M := Fp k i μ ν ≫ Ep k i μ ν)
      (N := Fp k i μ ν ≫ P) _ _ _)).trans ?_
    refine (map_smul _ _ _).trans ?_
    rfl
  refine e1.trans ?_
  have e2 : ∀ j, tmul (M := Fp k i μ ν) (N := P) (KLLocal.zF hs j) (P.lact (cap j) p) =
      tmul (M := Fp k i μ ν) (N := P) ((CatSW.Bim k ν μ).ract (cap j) (KLLocal.zF hs j)) p :=
    fun j => (tmul_ract (M := Fp k i μ ν) (N := P) _ _ _).symm
  refine (Finset.sum_congr rfl fun j _ => congrArg (((-1 : k) ^ (a - j)) • ·) (e2 j)).trans ?_
  refine ((tmul_sum_left (M := Fp k i μ ν) (N := P) _ _ _).trans
    (Finset.sum_congr rfl fun j _ => tmul_smul_left (M := Fp k i μ ν) (N := P) _ _ _)).symm.trans ?_
  change tmul (M := Fp k i μ ν) (N := P) _ p = tmul (M := Fp k i μ ν) (N := P)
    ((KLLocal.dotF hs).toLin f) p
  congr 1
  apply ringBimod.ext
  refine (ringBimod.val_sum _ _).trans ?_
  have hc := KLLocal.dual_basis_right hs (KLLocal.val_mul_mem (KLLocal.zE hs 1) f)
  have e3 : ∀ j, ringBimod.val (((-1 : k) ^ (a - j)) •
      (CatSW.Bim k ν μ).ract (cap j) (KLLocal.zF hs j)) =
      (-1) ^ (a - j) * MvPolynomial.X (CatSW.StepRel.q hs) ^ j * KLLocal.trP hs
        (esymmOn (CatSW.StepRel.Xb hs) (a - j) * (ringBimod.val (KLLocal.zE hs 1) * ringBimod.val (show CatSW.Bim k ν μ from f))) := by
    intro j
    rw [ringBimod.val_smul, ringBimod.val_ract]
    change ((-1 : k) ^ (a - j)) • (MvPolynomial.X (CatSW.StepRel.q hs) ^ j * KLLocal.trP hs
      (MvPolynomial.X (CatSW.StepRel.q hs) * esymmOn (CatSW.StepRel.Xb hs) (a - j) * ringBimod.val (show CatSW.Bim k ν μ from f))) = _
    rw [MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
    simp only [KLLocal.zE, ringBimod.val_mk, pow_one]
    rw [show MvPolynomial.X (CatSW.StepRel.q hs) * esymmOn (CatSW.StepRel.Xb hs) (a - j) * ringBimod.val (show CatSW.Bim k ν μ from f) =
      esymmOn (CatSW.StepRel.Xb hs) (a - j) * (MvPolynomial.X (CatSW.StepRel.q hs) * ringBimod.val (show CatSW.Bim k ν μ from f)) by ring]
    ring
  refine (Finset.sum_congr rfl fun j _ => e3 j).trans (hc.trans ?_)
  simp only [KLLocal.zE, ringBimod.val_mk, pow_one]
  rfl

omit [IsDomain k] in
/-- Naturality of the mate construction in the object it is applied to. -/
lemma mate_natural {B : Type*} [Bicategory B] {a b c : B} {F' : a ⟶ b} {E' : b ⟶ a}
    (cup : 𝟙 a ⟶ F' ≫ E') (dot : E' ⟶ E') {X Y : a ⟶ c} (φ : X ⟶ Y) :
    (λ_ X).inv ≫ cup ▷ X ≫ (α_ F' E' X).hom ≫ F' ◁ (dot ▷ X) ≫ F' ◁ (E' ◁ φ) =
      φ ≫ (λ_ Y).inv ≫ cup ▷ Y ≫ (α_ F' E' Y).hom ≫ F' ◁ (dot ▷ Y) := by
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whisker_exchange, Bicategory.whiskerLeft_comp,
    ← Bicategory.associator_naturality_right_assoc, ← Bicategory.whisker_exchange_assoc,
    ← Bicategory.leftUnitor_inv_naturality_assoc]

/-- `downDot_piece` at the level of bimodules (the downward dot of `𝒱_{m,n}` unfolded). -/
theorem downDot_piece_aux (Mo : AA k n m ⟶ RR k m) :
    pieceMap (((λ_ (Fbimod k m i ≫ Mo)).inv ≫ cupGlobal i ▷ (Fbimod k m i ≫ Mo) ≫
      (α_ (Fbimod k m i) (Ebimod k m i) (Fbimod k m i ≫ Mo)).hom) ≫
      Fbimod k m i ◁ (xGlobal i ▷ (Fbimod k m i ≫ Mo)) ≫
      Fbimod k m i ◁ ((α_ (Ebimod k m i) (Fbimod k m i) Mo).inv ≫ capGlobal i ▷ Mo ≫
        (λ_ Mo).hom)) μ ≫ (FpieceIso hs Mo).hom =
      (FpieceIso hs Mo).hom ≫ (dotFShift hs ▷ pc Mo ν) := by
  let X := Fbimod k m i ≫ Mo
  let Fb := Fbimod k m i
  let Eb := Ebimod k m i
  let ε := (α_ Eb Fb Mo).inv ≫ capGlobal i ▷ Mo ≫ (λ_ Mo).hom
  let φ := FpieceIso hs Mo
  let P := pc Mo ν
  have h1 : (λ_ (pc X μ)).inv ≫ cupShift hs ▷ pc X μ ≫
      (α_ (Fp k i μ ν) (Ep k i μ ν) (pc X μ)).hom ≫
      Fp k i μ ν ◁ (EpieceIso hs X).inv ≫ (FpieceIso hs (Eb ≫ X)).inv =
      pieceMap ((λ_ X).inv ≫ cupGlobal i ▷ X ≫ (α_ Fb Eb X).hom) μ := cupGlobal_piece hs X
  have h2 : pieceMap (Fb ◁ (xGlobal i ▷ X)) μ ≫ (FpieceIso hs (Eb ≫ X)).hom =
      (FpieceIso hs (Eb ≫ X)).hom ≫ Fp k i μ ν ◁ pieceMap (xGlobal i ▷ X) ν :=
    FpieceIso_naturality hs _
  have h3 : pieceMap (Fb ◁ ε) μ ≫ φ.hom =
      (FpieceIso hs (Eb ≫ X)).hom ≫ Fp k i μ ν ◁ pieceMap ε ν :=
    FpieceIso_naturality hs _
  have h4 : (EpieceIso hs X).inv ≫ pieceMap (xGlobal i ▷ X) ν =
      dotShift hs ▷ pc X μ ≫ (EpieceIso hs X).inv := EpieceIso_inv_xGlobal hs X
  have h5 : Ep k i μ ν ◁ φ.inv ≫ (EpieceIso hs X).inv ≫ pieceMap ε ν =
      (α_ (Ep k i μ ν) (Fp k i μ ν) P).inv ≫ capShift hs ▷ P ≫ (λ_ P).hom :=
    capGlobal_piece hs Mo
  have h5' : (EpieceIso hs X).inv ≫ pieceMap ε ν = Ep k i μ ν ◁ φ.hom ≫
      (α_ (Ep k i μ ν) (Fp k i μ ν) P).inv ≫ capShift hs ▷ P ≫ (λ_ P).hom := by
    rw [← h5, ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  change pieceMap (((λ_ X).inv ≫ cupGlobal i ▷ X ≫ (α_ Fb Eb X).hom) ≫
      Fb ◁ (xGlobal i ▷ X) ≫ Fb ◁ ε) μ ≫ φ.hom = φ.hom ≫ (dotFShift hs ▷ P)
  rw [pieceMap_comp ((λ_ X).inv ≫ cupGlobal i ▷ X ≫ (α_ Fb Eb X).hom),
    pieceMap_comp (Fb ◁ (xGlobal i ▷ X)), Category.assoc, Category.assoc, h3,
    ← Category.assoc (pieceMap (Fb ◁ (xGlobal i ▷ X)) μ), h2, ← h1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, reassoc_of% h4, h5',
    Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  rw [← local_downDot hs P]
  rw [reassoc_of% (mate_natural (cupShift hs) (dotShift hs) φ.hom)]
  rfl

end DownLocal

/-! ### The downward dot -/

/-- The "downward dot" on `F_i(M)`: `(F_i ε_i) ∘ (F_i x_i F_i) ∘ (η_i F_i)` (paper, proof of
Lemma 6.10), the mate of the dot `x_i` under the adjunction `E_i ⊣ F_i`. -/
noncomputable def downDot (i : Fin n) (M : Vcat k n m) :
    ((D τ).F i).obj M ⟶ ((D τ).F i).obj M :=
  ((D τ).η i).app (((D τ).F i).obj M) ≫
    ((D τ).F i).map (((D τ).x i).app (((D τ).F i).obj M)) ≫ ((D τ).F i).map (((D τ).ε i).app M)

/-- The downward dot is a diagram (without central elements). -/
theorem diag_downDot (i : Fin n) (lam : Wt n) :
    Diag (D τ) pairing (CentralSystem.empty _) lam (.F i) (.F i) (fun M _ => downDot τ i M) := by
  have hU : ∀ M, (D τ).wt lam M → (D τ).wt (lam - α i) (((Word.F i).functor (D τ)).obj M) :=
    fun M h => D_hF τ i lam M h
  have d1 := (Diag.leftUnit_inv (pairing := pairing)
      (Z := CentralSystem.empty (D τ)) lam (.F i)).comp
    ((Diag.cup (lam - α i) i).whiskerRight (.F i) hU)
  have d2 := (d1.comp (Diag.assoc_hom lam (.F i) (.E i) (.F i))).comp
    (((Diag.dot (lam - α i) i).whiskerRight (.F i) hU).whiskerLeft (.F i))
  have d := (d2.comp ((Diag.cap lam i).whiskerLeft (.F i))).comp (Diag.rightUnit_hom lam (.F i))
  exact LocalFullness.diag_of_eq d (fun M hM => by simp [downDot])

/-- **The downward dot acts on `F_i(ν)` by multiplication by `ξ`** (paper, proof of Lemma 6.10:
"since the formula for the counit depends only on `p + q`, … the downward dot acts on `F_i(μ)` by
multiplication by `ξ'_i`"): on the weight piece `μ` of `F_i ≫ M`
(`FpieceIso : piece (F_i ≫ M) μ ≅ F_i(ν){t} ⊗ M_ν`), the downward dot is `dotFShift ▷ M_ν`. -/
theorem downDot_piece {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν)
    (M : Vcat k n m) :
    pieceMap (downDot τ i M).hom μ ≫ (FpieceIso hs M.obj).hom =
      (FpieceIso hs M.obj).hom ≫ (dotFShift hs ▷ piece M.obj ν) :=
  downDot_piece_aux hs M.obj

section Fglobal

variable {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν)

lemma F_piece_pow (M : Vcat k n m) (r : ℕ) :
    pieceMap (endPow (downDot τ i M) r).hom μ ≫ (FpieceIso hs M.obj).hom =
      (FpieceIso hs M.obj).hom ≫ endPow (dotFShift hs ▷ piece M.obj ν) r := by
  erw [Vcat_endPow_hom]
  rw [pieceMap_endPow]
  exact (endPow_comm (downDot_piece τ hs M).symm r).symm

lemma F_piece_sum (M : Vcat k n m) (β : Fin (μ.1 i.castSucc + 1) → (M ⟶ M)) :
    pieceMap (∑ r : Fin (μ.1 i.castSucc + 1),
        endPow (downDot τ i M) r ≫ ((D τ).F i).map (β r)).hom μ ≫ (FpieceIso hs M.obj).hom =
      (FpieceIso hs M.obj).hom ≫ ∑ r : Fin (μ.1 i.castSucc + 1),
        endPow (dotFShift hs ▷ piece M.obj ν) r ≫ (Fp k i μ ν ◁ pieceMap (β r).hom ν) := by
  rw [Vcat_sum_hom, pieceMap_sum]
  refine (Preadditive.sum_comp _ _ _).trans ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, pieceMap_comp]
  refine (Category.assoc _ _ _).trans ?_
  erw [FpieceIso_naturality hs (β r).hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (F_piece_pow τ hs M r)).trans ?_
  exact Category.assoc _ _ _

lemma F_global_rel (M : Vcat k n m) (hM : wtZ k m (ofComp ν) M.obj) :
    endPow (downDot τ i M) (μ.1 i.castSucc + 1) = ∑ r : Fin (μ.1 i.castSucc + 1),
      endPow (downDot τ i M) r ≫ ((D τ).F i).map (lampV
        (((-1 : k) ^ (μ.1 i.castSucc + 1 - r + 1)) •
          Rinv.esymm (L ν) (CatSW.StepRel.q hs) (μ.1 i.castSucc + 1 - r)) M) := by
  apply ObjectProperty.hom_ext
  apply hom_ext_piece
  intro μ'
  by_cases hμ : μ' = μ
  · subst hμ
    refine (cancel_mono (FpieceIso hs M.obj).hom).1 ?_
    refine (F_piece_pow τ hs M _).trans (Eq.trans ?_ (F_piece_sum τ hs M _).symm)
    simp only [lampV_hom, pieceMap_lamp]
    rw [F_local_rel hs (piece M.obj ν)]
  · have hz : Limits.IsZero (piece (Fbimod k m i ≫ M.obj) μ') := by
      refine wtZ.F hM i μ' fun he => hμ (ofComp_injective ?_)
      rw [he, (stepRel_iff_ofComp (i := i)).1 hs, add_sub_cancel_right]
    exact hz.eq_of_src _ _

include hs in
lemma F_global_indep (N : Vcat k n m) (hN : wtZ k m (ofComp ν) N.obj)
    (β β' : Fin (μ.1 i.castSucc + 1) → (N ⟶ N))
    (h : ∑ r : Fin (μ.1 i.castSucc + 1), endPow (downDot τ i N) r ≫ ((D τ).F i).map (β r) =
      ∑ r : Fin (μ.1 i.castSucc + 1), endPow (downDot τ i N) r ≫ ((D τ).F i).map (β' r)) :
    β = β' := by
  have hloc := F_local_indep hs (piece N.obj ν) (fun r => pieceMap (β r).hom ν)
    (fun r => pieceMap (β' r).hom ν) (by
      rw [← cancel_epi (FpieceIso hs N.obj).hom, ← F_piece_sum τ hs N, ← F_piece_sum τ hs N, h])
  funext r
  apply ObjectProperty.hom_ext
  apply hom_ext_piece
  intro ν'
  by_cases hν : ν' = ν
  · subst hν; exact congrFun hloc r
  · exact (hN ν' fun he => hν (ofComp_injective he)).eq_of_src _ _

end Fglobal

/-- Lemma 6.10, `F`-case: `G` respects `λ_{e_r}` for the elementary symmetric polynomials of the
block `i` of `μ` (our indexing), whose last variable `ξ' = xi' μ i h` is singled out by
`F_i(μ)`.  Proof: the abstract Lemma 6.10 with `X = F_i`, `x` the downward dot
(`diag_downDot`, `downDot_piece`), and the relation (6.1) and freeness for `F_i(μ)`. -/
theorem respLamp_F (G : StrEquivEnd (D τ)) (μ : WeakComp n m) (i : Fin n)
    (h : 0 < μ.1 i.castSucc) (r : ℕ) (hr : 1 ≤ r) (hrb : r ≤ μ.1 i.castSucc) :
    RespLamp τ G (Rinv.esymm (L μ) (xi' μ i h) r) := by
  have hs : StepRel i (subAlpha μ i h) μ := (stepRel_iff_subAlpha (i := i)).2 ⟨h, rfl⟩
  let b := (subAlpha μ i h).1 i.castSucc + 1
  have hb : b = μ.1 i.castSucc := by simp only [b, subAlpha_castSucc]; omega
  let cF : Fin b → Rinv k m (L μ) := fun r =>
    ((-1 : k) ^ (b - r + 1)) • Rinv.esymm (L μ) (CatSW.StepRel.q hs) (b - r)
  have key := fun r => G.map_central_of_charPoly (ofComp μ) (.F i) (fun M _ => downDot τ i M)
    (diag_downDot τ i _) b (fun r M _ => lampV (cF r) M)
    (fun M hM => F_global_rel τ hs M hM)
    (fun N hN β β' hβ => F_global_indep τ hs N hN β β' hβ) r
  have hmem : cF ⟨b - r, by omega⟩ ∈ respSub τ G μ := fun M hM => key _ M hM
  have hq : CatSW.StepRel.q hs = xi' μ i h := xi_subAlpha μ i h _
  have hc : cF ⟨b - r, by omega⟩ = ((-1 : k) ^ (r + 1)) • Rinv.esymm (L μ) (xi' μ i h) r := by
    simp only [cF, hq]
    congr 2 <;> omega
  rw [hc] at hmem
  have := (respSub τ G μ).smul_mem hmem ((-1 : k) ^ (r + 1))
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this

/-- Every variable lies in a block of `μ` whose first variable is some `ξ_i = xi μ i h` or
(first block) whose last variable is `ξ'_0 = xi' μ 0 h`. -/
theorem blockOf_cases (hn : 1 ≤ n) (μ : WeakComp n m) (a : Fin m) :
    (∃ i h, blockOf (L μ) a = blockOf (L μ) (xi μ i h)) ∨
      (∃ i h, blockOf (L μ) a = blockOf (L μ) (xi' μ i h)) := by
  obtain ⟨l, h1, h2, -, -⟩ := (sameBlock_L_iff_interval μ a a).1 (SameBlock.refl a)
  have hsucc := partialSum_succ μ l
  induction l using Fin.cases with
  | zero =>
    right
    have h0 : 0 < μ.1 0 := by omega
    let i : Fin n := ⟨0, hn⟩
    have hi : i.castSucc = 0 := rfl
    refine ⟨i, hi ▸ h0, blockOf_eq_of_sameBlock ((sameBlock_L_iff_interval μ _ _).2
      ⟨0, h1, h2, ?_, ?_⟩)⟩
    · have : partialSum μ (0 : Fin (n + 1)).castSucc = 0 := partialSumNat_zero μ
      rw [this]; exact Nat.zero_le _
    · have e1 : partialSum μ (0 : Fin (n + 1)).castSucc = 0 := partialSumNat_zero μ
      have e2 : cut μ i = partialSum μ (0 : Fin (n + 1)).succ := rfl
      simp only [xi']
      omega
  | succ j =>
    left
    have hj : 0 < μ.1 j.succ := by omega
    refine ⟨j, hj, blockOf_eq_of_sameBlock ((sameBlock_L_iff_interval μ _ _).2
      ⟨j.succ, h1, h2, ?_, ?_⟩)⟩
    · have e2 : cut μ j = partialSum μ j.succ.castSucc := rfl
      simp only [xi]
      omega
    · have e2 : cut μ j = partialSum μ j.succ.castSucc := rfl
      simp only [xi]
      omega

/-- `G` respects `λ_p` for every `p ∈ R^{L(μ)}`: `R^{L(μ)}` is generated by the elementary
symmetric polynomials of its blocks (`invariants_eq_adjoin_esymm`). -/
theorem respLamp_all (hn : 1 ≤ n) (G : StrEquivEnd (D τ)) (μ : WeakComp n m)
    (p : Rinv k m (L μ)) : RespLamp τ G p := by
  have hle : invariants k m (L μ) ≤ (respSub τ G μ).map (Rinv.val k m (L μ)) := by
    rw [invariants_eq_adjoin_esymm, Algebra.adjoin_le_iff]
    rintro _ ⟨a, r, hr1, hr2, rfl⟩
    refine ⟨Rinv.esymm (L μ) a r, ?_, by simp [Rinv.val_apply]⟩
    rcases blockOf_cases hn μ a with ⟨i, h, hb⟩ | ⟨i, h, hb⟩
    · have he : Rinv.esymm (k := k) (L μ) a r = Rinv.esymm (L μ) (xi μ i h) r :=
        Rinv.ext (by simp only [Rinv.coe_esymm, hb])
      rw [he]
      refine respLamp_E τ G μ i h r hr1 ?_
      rwa [hb, card_right] at hr2
    · have he : Rinv.esymm (k := k) (L μ) a r = Rinv.esymm (L μ) (xi' μ i h) r :=
        Rinv.ext (by simp only [Rinv.coe_esymm, hb])
      rw [he]
      refine respLamp_F τ G μ i h r hr1 ?_
      rwa [hb, card_F_right] at hr2
  obtain ⟨p', hp', e⟩ := hle (Rinv.coe_mem p)
  have : p' = p := Rinv.val_injective (by simpa [Rinv.val_apply] using e)
  exact this ▸ hp'

/-- **Lemma 6.10** (`lem:Rlinear`): every strongly equivariant endofunctor of `𝒱_{m,n}` respects
the central elements (needs `n ≥ 1`). -/
theorem respectsCentral (hn : 1 ≤ n) (G : StrEquivEnd (D τ)) : G.RespectsCentral (Zsys τ) := by
  intro lam z hz M h
  by_cases hl : ∃ μ : WeakComp n m, ofComp μ = lam
  · obtain ⟨μ, rfl⟩ := hl
    obtain ⟨p, hp⟩ := hz μ rfl
    rw [hp M h, hp _ (G.map_wt _ M h)]
    exact respLamp_all τ hn G μ p M h
  · have hM := D_hzero τ lam (fun ⟨μ, hμ⟩ => hl ⟨μ, hμ⟩) _ (G.map_wt _ M h)
    exact hM.eq_of_src _ _

end Vmn

end CatSW
