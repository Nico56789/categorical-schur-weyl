/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.VmnFunctor
public import CategoricalSchurWeyl.DoubleCentralizer.Main

/-!
# Theorem A, first half: `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is fully faithful (Proposition 6.6)

We verify the hypotheses `FFHyp` of the abstract Proposition 6.6
(DoubleCentralizer/Main.lean) for the functor `Φ τ : Bcat k m ⥤ StrEquivEnd (D τ)`
(Soergel/VmnFunctor.lean), the weight `ω = (m, 0, …, 0)` and the object
`R_ω = Rmu k ω` (Notation `not:Rmu` of the paper: the ring `R` viewed as an
`(R^S, R)`-bimodule; here `L ω = S`).

* `h_inj`  (`Φ_hInj`): `F_B(R_ω) = R_ω ⊗_R B ≅ B` via `r ⊗ b ↦ r b`, and `F(f)_{R_ω}` is `f`;
* `h_lift` (`Φ_hLift`): a morphism `R_ω ⊗ B ⟶ R_ω ⊗ B'` commuting with the endomorphisms of
  `R_ω` (in particular with multiplication by every `p ∈ R`) is `R_ω ⊗ g` for a morphism
  `g : B ⟶ B'` of `𝓑`;
* `h_gen`  (`Φ_hGen`): for `M ∈ 𝒱_ω` the maps `h_y : R_ω → M`, `r ↦ y r`, are bimodule maps
  ("the left and right actions of `R^S` on `M` coincide"), and the `y ⊗ b = (h_y ⊗ 1)(1 ⊗ b)`
  span `M ⊗ B`;
* `h_reach` (`Φ_hReach`): every object of `𝒱_{m,n}` is a finite retract-sum of its weight
  components, and from every weight `μ ≠ ω` some `E_i` (faithful on `𝒱_μ`) moves one unit to the
  left, closer to `ω`.

The main results are `Φ_faithful` and `Φ_full`.  They hold for an arbitrary choice of the
crossings `τ`, for all `m` and `n` (the hypothesis `m ≥ 1` of the paper is not needed).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### The weight `ω = (m, 0, …, 0)` and the object `R_ω` -/

variable (n m) in
/-- The weak composition `ω = (m, 0, …, 0)`. -/
def omega : WeakComp n m := ⟨Pi.single 0 m, by simp⟩

/-- `L(ω) = S`: no simple reflection is removed. -/
lemma L_omega : WeakComp.L (omega n m) = Set.univ := by
  ext j
  simp only [Set.mem_univ, iff_true, WeakComp.mem_L]
  intro l hl
  have hj := j.isLt
  rw [WeakComp.partialSum_eq] at hl
  rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | hpos
  · rw [h0, WeakComp.partialSumNat_zero] at hl; omega
  · have h1 : WeakComp.partialSumNat (omega n m) 1 = m := by
      have := WeakComp.partialSumNat_succ_of_lt (omega n m) 0
      simpa [omega] using this
    have hle := WeakComp.partialSumNat_le (omega n m) l
    have hge := WeakComp.partialSumNat_mono (omega n m) (show 1 ≤ (l : ℕ) from hpos)
    omega

/-! ### `R_μ ⊗_R B ≅ B` -/

section RmuTensor

open GrBimod

variable {C : GrAlg k} (μ : WeakComp n m)

/-- The element of `R` underlying an element of `R_μ` (whose carrier is `R^{L(μ) ∩ ∅} = R`). -/
noncomputable def rmuR : (Rmu k μ).carrier →ₗ[k] RR k m :=
  (Rinv.incl (k := k) (m := m) (Set.empty_subset (WeakComp.L μ ∩ ∅))).toAlgHom.toLinearMap

/-- An element of `R`, as an element of `R_μ`. -/
noncomputable def rmuOf : RR k m →ₗ[k] (Rmu k μ).carrier :=
  (Rinv.incl (k := k) (m := m) (Set.inter_subset_right : WeakComp.L μ ∩ ∅ ⊆ ∅)).toAlgHom.toLinearMap

@[simp] lemma rmuR_rmuOf (p : RR k m) : rmuR μ (rmuOf μ p) = p := rfl

@[simp] lemma rmuOf_rmuR (x : (Rmu k μ).carrier) : rmuOf μ (rmuR μ x) = x := rfl

lemma rmuR_ract (c : RR k m) (x : (Rmu k μ).carrier) :
    rmuR μ ((Rmu k μ).ract c x) = rmuR μ x * c :=
  Rinv.ext (by
    let y : Rinv k m (WeakComp.L μ ∩ ∅) := x
    show ((Rinv.incl Set.inter_subset_right c * y : Rinv k m (WeakComp.L μ ∩ ∅)) :
      MvPolynomial (Fin m) k) = (y : MvPolynomial (Fin m) k) * (c : MvPolynomial (Fin m) k)
    rw [Rinv.coe_mul, Rinv.coe_incl, mul_comm])

lemma rmuR_lact (a : AA k n m) (x : (Rmu k μ).carrier) :
    rmuR μ ((Rmu k μ).lact a x) =
      Rinv.incl (Set.empty_subset _) (a μ) * rmuR μ x :=
  Rinv.ext (by
    let y : Rinv k m (WeakComp.L μ ∩ ∅) := x
    show ((Rinv.incl Set.inter_subset_left (a μ) * y : Rinv k m (WeakComp.L μ ∩ ∅)) :
      MvPolynomial (Fin m) k) =
        ((a μ : Rinv k m (WeakComp.L μ)) : MvPolynomial (Fin m) k) * (y : MvPolynomial (Fin m) k)
    rw [Rinv.coe_mul, Rinv.coe_incl])

lemma rmuR_injective : Function.Injective (rmuR (k := k) μ) := fun x y h => by
  rw [← rmuOf_rmuR μ x, h, rmuOf_rmuR]

lemma rmuR_mem_deg {d : ℤ} {x : (Rmu k μ).carrier} (hx : x ∈ (Rmu k μ).deg d) :
    rmuR μ x ∈ (RR k m).deg d :=
  (Rinv.incl (k := k) (m := m) (Set.empty_subset (WeakComp.L μ ∩ ∅))).map_mem hx

lemma rmuOf_mem_deg {d : ℤ} {p : RR k m} (hp : p ∈ (RR k m).deg d) :
    rmuOf μ p ∈ (Rmu k μ).deg d :=
  (Rinv.incl (k := k) (m := m) (Set.inter_subset_right : WeakComp.L μ ∩ ∅ ⊆ ∅)).map_mem hp

/-- Multiplication by `p ∈ R`, an endomorphism of `R_μ` ("multiplication by any `p ∈ R` is an
endomorphism of `R_ω`"). -/
noncomputable def rmuMul (p : RR k m) : Rmu k μ ⟶ Rmu k μ :=
  inflateMap (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (i := μ)
    (GrBimod.mulEnd (Rinv.incl Set.inter_subset_left) (Rinv.incl Set.inter_subset_right)
      (Rinv.incl (Set.inter_subset_right : WeakComp.L μ ∩ ∅ ⊆ ∅) p))

lemma rmuR_rmuMul (p : RR k m) (x : (Rmu k μ).carrier) :
    rmuR μ ((rmuMul μ p).toLin x) = p * rmuR μ x :=
  Rinv.ext (by
    let y : Rinv k m (WeakComp.L μ ∩ ∅) := x
    show ((Rinv.incl Set.inter_subset_right p * y : Rinv k m (WeakComp.L μ ∩ ∅)) :
      MvPolynomial (Fin m) k) = (p : MvPolynomial (Fin m) k) * (y : MvPolynomial (Fin m) k)
    rw [Rinv.coe_mul, Rinv.coe_incl])

lemma rmuMul_isHomogeneous {d : ℤ} {p : RR k m} (hp : p ∈ (RR k m).deg d) :
    (rmuMul μ p).IsHomogeneous d :=
  inflateMap_isHomogeneous (GrBimod.mulEnd_isHomogeneous _ _ (rmuOf_mem_deg μ hp))

lemma rmuMul_add (p q : RR k m) : rmuMul μ (p + q) = rmuMul μ p + rmuMul μ q := by
  refine GrBimod.hom_ext_apply fun x => ?_
  apply rmuR_injective μ
  show _ = rmuR μ ((rmuMul μ p).toLin x + (rmuMul μ q).toLin x)
  rw [map_add, rmuR_rmuMul, rmuR_rmuMul, rmuR_rmuMul, add_mul]

lemma rmuMul_zero : rmuMul μ (0 : RR k m) = 0 := by
  refine GrBimod.hom_ext_apply fun x => ?_
  apply rmuR_injective μ
  simp only [rmuR_rmuMul, zero_mul, GrBimod.Hom.zero_toLin, LinearMap.zero_apply, map_zero]

variable (B : GrBimod (RR k m) C)

/-- `R_μ ⊗_R B → B`, `r ⊗ b ↦ r b`. -/
noncomputable def rmuTensorTo : tensor (Rmu k μ) B →ₗ[k] B :=
  GrBimod.lift (B.lact.toLinearMap ∘ₗ rmuR μ) (fun c x b => by
    show B.lact (rmuR μ ((Rmu k μ).ract c x)) b = B.lact (rmuR μ x) (B.lact c b)
    rw [rmuR_ract, lact_mul_apply])

/-- `B → R_μ ⊗_R B`, `b ↦ 1 ⊗ b`. -/
noncomputable def rmuTensorFrom : B →ₗ[k] tensor (Rmu k μ) B :=
  tmulₗ (Rmu k μ) B (rmuOf μ 1)

lemma rmuTensorTo_tmul (x : (Rmu k μ).carrier) (b : B) :
    rmuTensorTo μ B (tmul x b) = B.lact (rmuR μ x) b := rfl

lemma rmuTensorFrom_apply (b : B) : rmuTensorFrom μ B b = tmul (rmuOf μ 1) b := rfl

@[simp] lemma rmuTensorTo_from (b : B) : rmuTensorTo μ B (rmuTensorFrom μ B b) = b := by
  rw [rmuTensorFrom_apply, rmuTensorTo_tmul, rmuR_rmuOf, map_one]; rfl

@[simp] lemma rmuTensorFrom_to (t : tensor (Rmu k μ) B) :
    rmuTensorFrom μ B (rmuTensorTo μ B t) = t := by
  induction t using tensor_induction with
  | tmul x b =>
    rw [rmuTensorTo_tmul, rmuTensorFrom_apply, ← tmul_ract]
    congr 1
    apply rmuR_injective μ
    rw [rmuR_ract, rmuR_rmuOf, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | zero => rw [map_zero, map_zero]

lemma rmuTensorFrom_injective : Function.Injective (rmuTensorFrom μ B) := fun x y h => by
  rw [← rmuTensorTo_from μ B x, h, rmuTensorTo_from]

lemma rmuTensorFrom_mem_deg {d : ℤ} {b : B} (hb : b ∈ B.deg d) :
    rmuTensorFrom μ B b ∈ (tensor (Rmu k μ) B).deg d := by
  have := tmul_mem_deg (rmuOf_mem_deg μ (SetLike.GradedOne.one_mem : (1 : RR k m) ∈ _)) hb
  rwa [zero_add] at this

lemma rmuTensorTo_mem_deg {d : ℤ} {t : tensor (Rmu k μ) B} (ht : t ∈ (tensor (Rmu k μ) B).deg d) :
    rmuTensorTo μ B t ∈ B.deg d := by
  refine tensor_deg_induction (motive := fun t => rmuTensorTo μ B t ∈ B.deg d) ?_ ?_ ?_ ?_ ht
  · intro i j x b hx hb hd
    subst hd
    exact B.lact_mem (rmuR_mem_deg μ hx) hb
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma rmuTensorTo_ract (c : C) (t : tensor (Rmu k μ) B) :
    rmuTensorTo μ B ((tensor (Rmu k μ) B).ract c t) = B.ract c (rmuTensorTo μ B t) := by
  induction t using tensor_induction with
  | tmul x b => rw [tensor_ract_tmul, rmuTensorTo_tmul, rmuTensorTo_tmul, B.lact_ract]
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => rw [map_zero, map_zero, map_zero]

lemma rmuTensorFrom_ract (c : C) (b : B) :
    rmuTensorFrom μ B (B.ract c b) = (tensor (Rmu k μ) B).ract c (rmuTensorFrom μ B b) := rfl

lemma rmuTensorTo_rmuMul (p : RR k m) (t : tensor (Rmu k μ) B) :
    rmuTensorTo μ B ((rmuMul μ p ▷ B).toLin t) = B.lact p (rmuTensorTo μ B t) := by
  induction t using tensor_induction with
  | tmul x b =>
    rw [GrAlg.whiskerRight_toLin_tmul, rmuTensorTo_tmul, rmuTensorTo_tmul, rmuR_rmuMul,
      lact_mul_apply]
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => rw [map_zero, map_zero, map_zero]

lemma rmuTensorFrom_lact (p : RR k m) (b : B) :
    rmuTensorFrom μ B (B.lact p b) = (rmuMul μ p ▷ B).toLin (rmuTensorFrom μ B b) := by
  rw [rmuTensorFrom_apply, rmuTensorFrom_apply, GrAlg.whiskerRight_toLin_tmul, ← tmul_ract]
  congr 1

lemma rmuTensorFrom_whiskerLeft {B' : GrBimod (RR k m) C} (f : B ⟶ B') (b : B) :
    (Rmu k μ ◁ f).toLin (rmuTensorFrom μ B b) = rmuTensorFrom μ B' (f.toLin b) := rfl

/-- Pure tensors `x ⊗ b` are obtained from `1 ⊗ b` by multiplication by `x`. -/
lemma tmul_eq_rmuMul (x : (Rmu k μ).carrier) (b : B) :
    tmul x b = (rmuMul μ (rmuR μ x) ▷ B).toLin (rmuTensorFrom μ B b) := by
  rw [rmuTensorFrom_apply, GrAlg.whiskerRight_toLin_tmul]
  congr 1
  apply rmuR_injective μ
  rw [rmuR_rmuMul, rmuR_rmuOf, mul_one]

end RmuTensor

/-! ### Homogeneous components of commuting morphisms -/

section Components

open GrBimod

/-- If `a ≫ φ = φ ≫ b` with `a`, `b` homogeneous of the same degree `e`, then every homogeneous
component `φ_d` of `φ = ∑ φ_d` satisfies `a ≫ φ_d = φ_d ≫ b` (uniqueness of homogeneous
components). -/
lemma comm_of_sum_isHomogeneous {A B' : GrAlg k} {X Y : GrBimod A B'} (a : X ⟶ X) (b : Y ⟶ Y)
    {e : ℤ} (ha : a.IsHomogeneous e) (hb : b.IsHomogeneous e) (s : Finset ℤ) (φ : ℤ → (X ⟶ Y))
    (hφ : ∀ d, (φ d).IsHomogeneous d)
    (h : a ≫ ∑ d ∈ s, φ d = (∑ d ∈ s, φ d) ≫ b) : ∀ d ∈ s, a ≫ φ d = φ d ≫ b := by
  let G : ℤ → (X ⟶ Y) := fun d' => a ≫ φ (d' - e) - φ (d' - e) ≫ b
  have hG : ∀ d', (G d').IsHomogeneous d' := fun d' => by
    have h1 := ha.comp (hφ (d' - e))
    have h2 := (hφ (d' - e)).comp hb
    rw [show e + (d' - e) = d' by ring] at h1
    rw [show d' - e + e = d' by ring] at h2
    exact h1.sub h2
  have hsum : ∑ d' ∈ s.map (addRightEmbedding e), G d' = 0 := by
    rw [Finset.sum_map]
    simp only [G, addRightEmbedding_apply, add_sub_cancel_right]
    rw [Finset.sum_sub_distrib, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h, sub_self]
  intro d hd
  have := Hom.eq_zero_of_sum_eq_zero (fun d' _ => hG d') hsum (d + e)
    (Finset.mem_map_of_mem _ hd)
  simp only [G, add_sub_cancel_right] at this
  exact sub_eq_zero.1 this

end Components

/-! ### Objects of weight `ω` -/

section WeightOmega

open GrBimod

lemma eq_zero_of_isZero {A B' : GrAlg k} {N : GrBimod A B'} (h : IsZero N) (x : N) : x = 0 := by
  have := congrArg (fun f : N ⟶ N => f.toLin x) (h.eq_of_src (𝟙 N) 0)
  simpa using this

/-- An element of an object of weight `ω` lies in its `ω`-piece. -/
lemma lact_idem_omega {M : AA k n m ⟶ RR k m} (hM : wtZ k m (ofComp (omega n m)) M) (y : M) :
    M.lact (GrAlg.pi.idem (fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (omega n m)) y =
      y := by
  conv_rhs => rw [← sum_lact_idem (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (M := M) y]
  rw [Finset.sum_eq_single (omega n m)]
  · intro ν _ hν
    have hz := hM ν (fun h => hν (ofComp_injective h))
    have := eq_zero_of_isZero hz (pieceMk _ (lact_idem_mem M ν y))
    exact congrArg pieceVal this
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **"The left and right actions of `R^S` on `M ∈ 𝒱_ω` coincide."** -/
lemma lact_eq_ract_omega {M : AA k n m ⟶ RR k m} (hP : PV k n m M)
    (hM : wtZ k m (ofComp (omega n m)) M) (a : AA k n m) (y : M) :
    M.lact a y = M.ract (Rinv.incl (Set.empty_subset _) (a (omega n m))) y := by
  have hy := lact_idem_omega hM y
  have hp : ((a (omega n m) : Rinv k m (WeakComp.L (omega n m))) : MvPolynomial (Fin m) k) ∈
      invariants k m Set.univ :=
    invariants_antitone (by rw [L_omega]) (Rinv.coe_mem _)
  have key := (hP (omega n m)).lact_eq_ract hp (a (omega n m))
    (Rinv.incl (Set.empty_subset _) (a (omega n m))) rfl rfl (pieceMk y hy)
  have := congrArg pieceVal key
  rw [pieceVal_lact, pieceVal_ract] at this
  change M.lact _ y = M.ract _ y at this
  rw [← this]
  conv_lhs => rw [← hy]
  rw [← lact_mul_apply, GrAlg.pi.mul_idem]

variable {M : AA k n m ⟶ RR k m}

/-- The linear map `h_y : R_ω → M`, `r ↦ y r`. -/
noncomputable def hyLin (y : M) : (Rmu k (omega n m)).carrier →ₗ[k] M :=
  (LinearMap.applyₗ y) ∘ₗ M.ract.toLinearMap ∘ₗ rmuR (omega n m)

lemma hyLin_apply (y : M) (x : (Rmu k (omega n m)).carrier) :
    hyLin y x = M.ract (rmuR (omega n m) x) y := rfl

/-- The bimodule map `h_y : R_ω → M`, `r ↦ y r`, for a homogeneous `y ∈ M_i`. -/
noncomputable def hyHom (hP : PV k n m M) (hM : wtZ k m (ofComp (omega n m)) M) (y : M) {i : ℤ}
    (hy : y ∈ M.deg i) : Rmu k (omega n m) ⟶ M :=
  Hom.ofHomogeneous (hyLin y) i
    ⟨fun a x => by
      rw [hyLin_apply, hyLin_apply, M.lact_ract, lact_eq_ract_omega hP hM a y, rmuR_lact,
        ← ract_mul_apply, mul_comm],
     fun c x => by
      rw [hyLin_apply, hyLin_apply, rmuR_ract, mul_comm, ract_mul_apply]⟩
    (fun j x hx => by
      rw [hyLin_apply, add_comm]
      exact M.ract_mem (rmuR_mem_deg _ hx) hy)

lemma hyHom_one (hP : PV k n m M) (hM : wtZ k m (ofComp (omega n m)) M) (y : M) {i : ℤ}
    (hy : y ∈ M.deg i) : (hyHom hP hM y hy).toLin (rmuOf (omega n m) 1) = y := by
  show M.ract (rmuR (omega n m) (rmuOf (omega n m) 1)) y = y
  rw [rmuR_rmuOf, map_one]; rfl

end WeightOmega

variable (k n m) in
/-- The object `R_ω ∈ 𝒱_ω`: the ring `R` viewed as an `(R^S, R)`-bimodule. -/
noncomputable abbrev Rω : Vcat k n m := ⟨Rmu k (omega n m), PV_Rmu _⟩

variable [IsDomain k]
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- Hypothesis `h_inj` of the abstract Proposition 6.6. -/
theorem Φ_hInj {B B' : Bcat k m} (f g : B ⟶ B')
    (h : ((Φ τ).map f).nat.app (Rω k n m) = ((Φ τ).map g).nat.app (Rω k n m)) : f = g := by
  have h' : Rmu k (omega n m) ◁ f.hom = Rmu k (omega n m) ◁ g.hom := by
    have := congrArg (fun φ => φ.hom) h
    simpa using this
  apply ObjectProperty.hom_ext
  refine GrBimod.hom_ext_apply fun b => ?_
  have := congrArg (fun φ => rmuTensorTo (omega n m) B'.obj
    (φ.toLin (rmuTensorFrom (omega n m) B.obj b))) h'
  simpa only [rmuTensorFrom_whiskerLeft, rmuTensorTo_from] using this

/-- Hypothesis `h_lift` of the abstract Proposition 6.6. -/
theorem Φ_hLift {B B' : Bcat k m}
    (φ : ((Φ τ).obj B).G.obj (Rω k n m) ⟶ ((Φ τ).obj B').G.obj (Rω k n m))
    (hφ : ∀ a : Rω k n m ⟶ Rω k n m,
      ((Φ τ).obj B).G.map a ≫ φ = φ ≫ ((Φ τ).obj B').G.map a) :
    ∃ g : B ⟶ B', ((Φ τ).map g).nat.app (Rω k n m) = φ := by
  let ψ : Rmu k (omega n m) ≫ B.obj ⟶ Rmu k (omega n m) ≫ B'.obj := φ.hom
  -- naturality with respect to multiplication by `p ∈ R`
  have hcomm : ∀ p : RR k m,
      rmuMul (omega n m) p ▷ B.obj ≫ ψ = ψ ≫ rmuMul (omega n m) p ▷ B'.obj := fun p => by
    have := congrArg (fun χ => χ.hom) (hφ (ObjectProperty.homMk (rmuMul (omega n m) p)))
    simpa using this
  obtain ⟨s, φd, hφd, hsum⟩ := GrBimod.Hom.exists_sum_isHomogeneous ψ
  -- each homogeneous component still commutes with multiplication by homogeneous `p`
  have hcommd : ∀ d ∈ s, ∀ (e : ℤ) (p : RR k m), p ∈ (RR k m).deg e →
      rmuMul (omega n m) p ▷ B.obj ≫ φd d = φd d ≫ rmuMul (omega n m) p ▷ B'.obj := by
    intro d hd e p hp
    refine comm_of_sum_isHomogeneous (rmuMul (omega n m) p ▷ B.obj)
      (rmuMul (omega n m) p ▷ B'.obj)
      (GrAlg.whiskerRight_isHomogeneous (rmuMul_isHomogeneous _ hp) _)
      (GrAlg.whiskerRight_isHomogeneous (rmuMul_isHomogeneous _ hp) _) s φd hφd ?_ d hd
    rw [← hsum]
    exact hcomm p
  -- the homogeneous components of `g`
  let G : ℤ → (B.obj →ₗ[k] B'.obj) := fun d =>
    rmuTensorTo (omega n m) B'.obj ∘ₗ (φd d).toLin ∘ₗ rmuTensorFrom (omega n m) B.obj
  have hG : ∀ d ∈ s, G d ∈ GrBimod.homDeg B.obj B'.obj d := by
    intro d hd
    refine ⟨⟨fun p b => ?_, fun c b => ?_⟩, fun i b hb => ?_⟩
    · induction p using DirectSum.Decomposition.inductionOn (RR k m).deg with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | @homogeneous e p =>
        show rmuTensorTo (omega n m) B'.obj ((φd d).toLin
            (rmuTensorFrom (omega n m) B.obj (B.obj.lact p b))) =
          B'.obj.lact p (rmuTensorTo (omega n m) B'.obj ((φd d).toLin
            (rmuTensorFrom (omega n m) B.obj b)))
        rw [rmuTensorFrom_lact, ← GrAlg.comp₂_toLin_apply, hcommd d hd e p p.2,
          GrAlg.comp₂_toLin_apply, rmuTensorTo_rmuMul]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    · show rmuTensorTo (omega n m) B'.obj ((φd d).toLin
          (rmuTensorFrom (omega n m) B.obj (B.obj.ract c b))) =
        B'.obj.ract c (rmuTensorTo (omega n m) B'.obj ((φd d).toLin
          (rmuTensorFrom (omega n m) B.obj b)))
      rw [rmuTensorFrom_ract]
      erw [(φd d).isBimodMap.2 c]
      exact rmuTensorTo_ract (omega n m) B'.obj c _
    · have := hφd d _ _ (rmuTensorFrom_mem_deg (omega n m) B.obj hb)
      exact rmuTensorTo_mem_deg (omega n m) B'.obj this
  have hmem : (∑ d ∈ s, G d) ∈ GrBimod.homAll B.obj B'.obj :=
    Submodule.sum_mem _ fun d hd => GrBimod.homDeg_le_homAll d (hG d hd)
  let g : B.obj ⟶ B'.obj := ⟨∑ d ∈ s, G d, hmem⟩
  have hg : ∀ b, g.toLin b = rmuTensorTo (omega n m) B'.obj
      (ψ.toLin (rmuTensorFrom (omega n m) B.obj b)) := by
    intro b
    show (∑ d ∈ s, G d) b = _
    rw [hsum, GrBimod.sum_toLin', LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    rfl
  refine ⟨ObjectProperty.homMk g, ?_⟩
  apply ObjectProperty.hom_ext
  show Rmu k (omega n m) ◁ g = ψ
  apply GrAlg.hom₂_ext_comp
  intro x b
  rw [GrAlg.whiskerLeft_toLin_tmul, tmul_eq_rmuMul (omega n m) B'.obj x (g.toLin b), hg,
    rmuTensorFrom_to, tmul_eq_rmuMul (omega n m) B.obj x b,
    ← GrAlg.comp₂_toLin_apply (rmuMul (omega n m) (rmuR (omega n m) x) ▷ B.obj) ψ, hcomm]
  rfl

/-- Hypothesis `h_gen` of the abstract Proposition 6.6. -/
theorem Φ_hGen (M : Vcat k n m) (hM : (D τ).wt (ofComp (omega n m)) M) (B : Bcat k m)
    {X : Vcat k n m} (u v : ((Φ τ).obj B).G.obj M ⟶ X)
    (huv : ∀ h : Rω k n m ⟶ M, ((Φ τ).obj B).G.map h ≫ u = ((Φ τ).obj B).G.map h ≫ v) :
    u = v := by
  apply ObjectProperty.hom_ext
  apply GrAlg.hom₂_ext_comp
  intro y b
  refine GrBimod.induction_on
    (motive := fun y => u.hom.toLin (GrBimod.tmul y b) = v.hom.toLin (GrBimod.tmul y b))
    y ?_ ?_ ?_
  · simp only [GrBimod.tmul_zero_left]
    exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
  · intro i y hy
    let h := hyHom M.property hM y hy
    have e : GrBimod.tmul y b = (h ▷ B.obj).toLin (GrBimod.tmul (rmuOf (omega n m) 1) b) := by
      rw [GrAlg.whiskerRight_toLin_tmul]
      congr 1
      exact (hyHom_one M.property hM y hy).symm
    have := congrArg (fun χ => χ.hom.toLin (GrBimod.tmul (rmuOf (omega n m) 1) b))
      (huv (ObjectProperty.homMk h))
    rw [e]
    exact this
  · intro x y hx hy
    simp only [GrBimod.tmul_add_left]
    exact (LinearMap.map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (LinearMap.map_add _ _ _).symm)

/-- `E_i` is faithful on `𝒱_μ` whenever `μ + α_i` is a weak composition ("the bimodule we
tensor with is nonzero and free on the right"). -/
theorem faithfulOn_E {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν) :
    FaithfulOn ((D τ).E i) ((D τ).wt (ofComp μ)) := by
  intro X Y hX _ f g hfg
  have h1 : GrBimod.whiskerLeft (Ebimod k m i) f.hom = GrBimod.whiskerLeft (Ebimod k m i) g.hom :=
    congrArg (fun χ => χ.hom) hfg
  apply ObjectProperty.hom_ext
  apply GrBimod.hom_ext_piece
  intro μ'
  by_cases h : μ' = μ
  · subst h
    have n1 := EpieceIso_naturality hs f.hom
    have n2 := EpieceIso_naturality hs g.hom
    rw [h1] at n1
    have h2 : GrBimod.whiskerLeft (GrBimod.shift (Bim k μ' ν) ((μ'.1 i.succ : ℤ) - 1))
          (GrBimod.pieceMap f.hom μ') =
        GrBimod.whiskerLeft (GrBimod.shift (Bim k μ' ν) ((μ'.1 i.succ : ℤ) - 1))
          (GrBimod.pieceMap g.hom μ') := by
      rw [← cancel_epi (EpieceIso hs X.obj).hom, ← n1, ← n2]
    have h3 : CatSW.Bim k μ' ν ◁ GrBimod.pieceMap f.hom μ' =
        CatSW.Bim k μ' ν ◁ GrBimod.pieceMap g.hom μ' :=
      GrAlg.hom₂_ext_comp fun x y => by
        have := congrArg (fun χ => χ.toLin (GrBimod.tmul
          (M := GrBimod.shift (Bim k μ' ν) ((μ'.1 i.succ : ℤ) - 1)) x y)) h2
        exact this
    exact KLLocal.E_whiskerLeft_injective (stepRel_iff_kl.1 hs) h3
  · exact (hX μ' (fun e => h (ofComp_injective e))).eq_of_src _ _

omit [IsDomain k] in
/-- If `μ ≠ ω`, some part `μ_{i+1}` (`i + 1 > 0`) is nonzero. -/
lemma exists_succ_pos_of_ne_omega {μ : WeakComp n m} (h : μ ≠ omega n m) :
    ∃ i : Fin n, 0 < μ.1 i.succ := by
  by_contra hc
  push Not at hc
  apply h
  apply Subtype.ext
  funext l
  cases l using Fin.cases with
  | zero =>
    have := μ.2
    rw [Fin.sum_univ_succ] at this
    simp only [fun i => Nat.le_zero.1 (hc i), Finset.sum_const_zero, add_zero] at this
    simp [omega, this]
  | succ i => simp [omega, Nat.le_zero.1 (hc i)]

/-- Every object of weight `μ` reaches `𝒱_ω` ("starting from any `μ`, we can reach `ω` by a
sequence of faithful functors `E_i`": each step moves one unit to the left). -/
theorem reach_of_wt (μ : WeakComp n m) (N : Vcat k n m) (hN : (D τ).wt (ofComp μ) N) :
    Reach (D τ) ((D τ).wt (ofComp (omega n m))) N := by
  induction hμ : ((n * m : ℤ) - ht (ofComp μ)).toNat using Nat.strong_induction_on
    generalizing μ N with
  | _ t ih =>
  by_cases h : μ = omega n m
  · subst h; exact Reach.base N hN
  · obtain ⟨i, hi⟩ := exists_succ_pos_of_ne_omega h
    obtain ⟨ν, hs⟩ := exists_stepRel_right_iff.2 hi
    refine Reach.stepE (ofComp μ) i N hN (faithfulOn_E τ hs) ?_
    have hwt : (D τ).wt (ofComp ν) (((D τ).E i).obj N) := by
      rw [stepRel_iff_ofComp.1 hs]; exact D_hE τ i _ N hN
    refine ih _ ?_ ν _ hwt rfl
    have h1 : ht (ofComp ν) = ht (ofComp μ) + 1 := by
      rw [stepRel_iff_ofComp.1 hs, map_add, ht_α]
    have h2 := ht_ofComp_le ν
    omega

/-- Hypothesis `h_reach` of the abstract Proposition 6.6: every object is the finite
retract-sum of its weight components `inflate μ (piece M μ)`, each of which reaches `𝒱_ω`. -/
theorem Φ_hReach (M : Vcat k n m) : Reach (D τ) ((D τ).wt (ofComp (omega n m))) M := by
  let Z : WeakComp n m → GrBimod (AA k n m) (RR k m) := fun μ =>
    GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) μ (GrBimod.piece M.obj μ)
  let Nc : WeakComp n m → Vcat k n m := fun μ => ⟨Z μ, (M.property.inflate_piece μ).1⟩
  refine Reach.sum M Nc
    (fun μ => ObjectProperty.homMk
      (GrBimod.directSumι Z μ ≫ (GrBimod.pieceIso M.obj).inv))
    (fun μ => ObjectProperty.homMk
      ((GrBimod.pieceIso M.obj).hom ≫ GrBimod.directSumπ Z μ)) ?_
    (fun μ => reach_of_wt τ μ _ (M.property.inflate_piece μ).2)
  apply (PV k n m).ι.map_injective
  rw [Functor.map_sum]
  simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.homMk_hom, Category.assoc, ObjectProperty.FullSubcategory.id_hom]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  rw [GrBimod.directSum_total, Category.comp_id, Iso.hom_inv_id]

/-- The hypotheses of the abstract Proposition 6.6 hold for `Φ τ`, `ω` and `R_ω`. -/
theorem Φ_ffHyp : FFHyp (Φ τ) (ofComp (omega n m)) (Rω k n m) where
  h_inj := Φ_hInj τ
  h_lift := Φ_hLift τ
  h_gen := Φ_hGen τ
  h_reach := Φ_hReach τ

/-- **Proposition 6.6** (`f-f`), faithfulness: the functor `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`
is faithful, for all `m, n` and every choice of crossings `τ`. -/
theorem Φ_faithful : (Φ τ).Faithful := (Φ_ffHyp τ).faithful

/-- **Proposition 6.6** (`f-f`): "The functor `F` is fully faithful for all `m ≥ 1` and
`n ≥ 0`."  Fullness; it holds for every `m` (also `m = 0`) and every choice of crossings `τ`. -/
theorem Φ_full : (Φ τ).Full := (Φ_ffHyp τ).full

/-- **Proposition 6.6** (`f-f`), as the data of a fully faithful functor. -/
noncomputable def Φ_fullyFaithful : (Φ τ).FullyFaithful := (Φ_ffHyp τ).fullyFaithful

end Vmn

end CatSW
