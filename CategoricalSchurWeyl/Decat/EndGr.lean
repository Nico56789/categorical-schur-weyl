/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Graded

/-!
# The split Grothendieck ring of `End^gr_𝒜(𝒱)` and its action on `[𝒱]` (paper, Section 7.4)

* `StrEquivEnd D` is preadditive (pointwise sums of strongly equivariant natural
  transformations) and monoidal preadditive; hence so is `EndGr D` (for `IsNegClosed V`), and
  `K0 (EndGr D)` is a ring (`K0Ring.lean`).  These instances live in `TwoRep/Linear.lean`.

  **Convention.**  The monoidal structure of `StrEquivEnd D` is `G ⊗ H = G ⋙ H` ("first `G`"),
  i.e. the paper's `End_𝒜(𝒱)^rev`.  Hence in `K0 (EndGr D)` we have `[G] * [H] = [H ∘ G]`:
  **`K0 (EndGr D)` is the opposite ring of the paper's `[End^gr_𝒜(𝒱)]`** (whose product is
  composition `[G][H] = [G ∘ H]`).

* `EndGr.ev D M : EndGr D ⥤ Deg0 V` (evaluation at `M`), additive.
* `K0.act : K0 (EndGr D) →+ (K0 (Deg0 V) →+ K0 (Deg0 V))`, `[G] ↦ ([M] ↦ [G(M)])`
  (paper, §7.4: "A graded strongly equivariant endofunctor `G` acts on `[𝒱_{m,n}]` by
  `[M] ↦ [G(M)]`").  `K0.act_mul : act (a * b) = act b ∘ act a` (a right action for the product
  of `K0 (EndGr D)`, i.e. a left action of the paper's `[End^gr]`), packaged as the ring
  homomorphism `K0.actRingHom : (K0 (EndGr D))ᵐᵒᵖ →+* Module.End ℤ (K0 (Deg0 V))` and the
  instance `Module (K0 (EndGr D))ᵐᵒᵖ (K0 (Deg0 V))`.
* `K0.act_shiftHom`, `K0.actₗ`: the action is `𝒜`-linear (`G(M{1}) ≅ G(M){1}` in degree `0`).
* `K0.Ecls hD i`, `K0.Fcls hD i`: the `𝒜`-linear endomorphisms `[E_i]`, `[F_i]` of `K0(𝒱^gr)`;
  they commute with every `[G]` (`K0.Ecls_act`, `K0.Fcls_act`, using `ζ_i`, `ζ'_i` of degree `0`).
* For a graded functor `Φ : ℬ ⥤ End_𝒜(𝒱)` (`GradedFunctorHyp`, `GradedMonoidalHyp`), additive:
  `K0.PhiRingHom Φ hΦ hΦm : K0 (Deg0 ℬ) →+* K0 (EndGr D)` (a ring homomorphism for the product
  `[B][B'] = [B ⊗ B']` of `K0(ℬ^gr)`; in the paper's conventions, `H^op → [End^gr]`, because
  `F_{B ⊗ B'} ≅ F_{B'} ∘ F_B`), and the right action
  `K0.rightAct Φ hΦ hΦm : K0(𝒱^gr) → K0(ℬ^gr) → K0(𝒱^gr)` with
  `rightAct [M] [B] = [Φ(B)(M)]` (`= [M ⊗ B]` for `𝒱_{m,n}`); `K0.rightAct_mul`,
  `K0.rightAct_one`; it commutes with `[E_i]`, `[F_i]`; and the compatibility
  `act (PhiRingHom b) x = rightAct x b` holds by definition (paper: `[Φ(B)]·[M] = [M]·[B]`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits MonoidalCategory HomGrading

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

/-! The preadditive, `k`-linear and monoidal preadditive structures on `End_𝒜(𝒱)`
(`StrEquivEnd.instPreadditive`, `StrEquivEnd.instMonoidalPreadditive`) and on `End^gr_𝒜(𝒱)`
(via `MorphismPropertyAdditive (gradedMor D)`) are provided by `TwoRep/Linear.lean`. -/

/-! ## `End^gr_𝒜(𝒱)` is preadditive; evaluation -/

section EndGr

variable [HomGrading V] [IsNegClosed V] (D : KMData k I Λ V)

example : Preadditive (EndGr D) := inferInstance
example : MonoidalPreadditive (EndGr D) := inferInstance
noncomputable example : Ring (K0 (EndGr D)) := inferInstance

/-- The underlying strongly equivariant functor of an object of `End^gr`. -/
abbrev EndGr.toStr (G : EndGr D) : StrEquivEnd D := G.obj.obj

omit [IsNegClosed V] in
variable {D} in
lemma EndGr.isGraded (G : EndGr D) : (EndGr.toStr D G).IsGraded := G.obj.property

variable {D} in
/-- The components of a morphism of `End^gr`. -/
abbrev EndGr.app {G H : EndGr D} (θ : G ⟶ H) (M : V) :
    (EndGr.toStr D G).G.obj M ⟶ (EndGr.toStr D H).G.obj M :=
  θ.hom.hom.nat.app M

omit [IsNegClosed V] in
variable {D} in
lemma EndGr.app_isDeg {G H : EndGr D} (θ : G ⟶ H) (M : V) : IsDeg (EndGr.app θ M) 0 :=
  θ.property M

/-- Evaluation at `M`, `End^gr_𝒜(𝒱) ⥤ 𝒱^gr`. -/
@[simps]
def EndGr.ev (M : V) : EndGr D ⥤ Deg0 V where
  obj G := ⟨(EndGr.toStr D G).G.obj M⟩
  map θ := ⟨EndGr.app θ M, EndGr.app_isDeg θ M⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (M : V) : (EndGr.ev D M).Additive where
  map_add := rfl

end EndGr

/-! ## The action of `K0(End^gr)` on `K0(𝒱^gr)` -/

namespace K0

section Act

variable [HomGrading V] [IsNegClosed V] {D : KMData k I Λ V}

/-- `[M] ↦ [G(M)]` for a graded strongly equivariant `G`. -/
noncomputable def actEnd (G : EndGr D) : K0 (Deg0 V) →+ K0 (Deg0 V) :=
  mapGr (EndGr.toStr D G).G (fun f hf => (EndGr.isGraded G).map_deg f 0 hf)

@[simp] lemma actEnd_mkGr (G : EndGr D) (M : V) :
    actEnd G (mkGr M) = mkGr ((EndGr.toStr D G).G.obj M) :=
  mapGr_mkGr _ (fun f hf => (EndGr.isGraded G).map_deg f 0 hf) M

lemma actEnd_iso {G H : EndGr D} (e : G ≅ H) : actEnd G = actEnd H :=
  hom_ext_gr fun M => by
    rw [actEnd_mkGr, actEnd_mkGr]; exact mk_eq_of_iso ((EndGr.ev D M).mapIso e)

lemma actEnd_bil {G H : EndGr D} (c : BinaryBicone G H) (hc : c.IsBilimit) :
    actEnd c.pt = actEnd G + actEnd H :=
  hom_ext_gr fun M => by
    rw [AddMonoidHom.add_apply, actEnd_mkGr, actEnd_mkGr, actEnd_mkGr]
    exact mk_map_pt_of_isBilimit (EndGr.ev D M) c hc

/-- **The action of `K0(End^gr_𝒜(𝒱))` on `K0(𝒱^gr)`**: `[G]·[M] = [G(M)]` (paper, §7.4). -/
noncomputable def act : K0 (EndGr D) →+ (K0 (Deg0 V) →+ K0 (Deg0 V)) :=
  lift actEnd actEnd_iso actEnd_bil

@[simp] lemma act_mk (G : EndGr D) : act (mk G) = actEnd G := lift_mk _ _ _ _

@[simp] lemma act_mk_mkGr (G : EndGr D) (M : V) :
    act (mk G) (mkGr M) = mkGr ((EndGr.toStr D G).G.obj M) := by simp

/-- The unit acts trivially. -/
lemma act_one : act (1 : K0 (EndGr D)) = AddMonoidHom.id _ := by
  rw [one_def, act_mk]
  exact hom_ext_gr fun M => by simp; rfl

/-- `act (a * b) = act b ∘ act a`: since `[G][H] = [G ⊗ H] = [H ∘ G]` in `K0 (EndGr D)`
(reversed convention), `K0(𝒱^gr)` is a *right* `K0 (EndGr D)`-module, i.e. a left module over
the paper's ring `[End^gr_𝒜(𝒱)]` (composition product). -/
lemma act_mul (a b : K0 (EndGr D)) : act (a * b) = (act b).comp (act a) := by
  induction a using induction_on with
  | zero => ext; simp
  | neg a h => ext x; simp [neg_mul, h]
  | add a a' h h' => ext x; simp [add_mul, h, h']
  | mk G =>
    induction b using induction_on with
    | zero => ext; simp
    | neg b h => ext x; simp only [mul_neg, map_neg, h]; simp
    | add b b' h h' => ext x; simp only [mul_add, map_add, h, h']; simp
    | mk H =>
      rw [mk_mul_mk]
      exact hom_ext_gr fun M => by simp; rfl

/-- The action as a ring homomorphism `(K0 (EndGr D))ᵐᵒᵖ →+* End(K0(𝒱^gr))`. -/
noncomputable def actRingHom : (K0 (EndGr D))ᵐᵒᵖ →+* Module.End ℤ (K0 (Deg0 V)) where
  toFun a := (act a.unop).toIntLinearMap
  map_one' := by ext x; simp [act_one]
  map_mul' a b := by ext x; simp [act_mul]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- `K0(𝒱^gr)` as a module over `(K0 (EndGr D))ᵐᵒᵖ`, i.e. over the paper's `[End^gr]`. -/
noncomputable instance : Module (K0 (EndGr D))ᵐᵒᵖ (K0 (Deg0 V)) :=
  Module.compHom _ (actRingHom (D := D))

lemma op_smul_eq_act (a : K0 (EndGr D)) (x : K0 (Deg0 V)) :
    MulOpposite.op a • x = act a x := rfl

/-! ### `𝒜`-linearity -/

variable [HasShift V]

lemma actEnd_shiftHom (G : EndGr D) (t : ℤ) (x : K0 (Deg0 V)) :
    actEnd G (shiftHom t x) = shiftHom t (actEnd G x) :=
  mapGr_shiftHom (EndGr.toStr D G).G (fun f d hf => (EndGr.isGraded G).map_deg f d hf) t x

/-- Every element of `K0(End^gr)` acts `𝒜`-linearly (paper: "This action is `𝒜`-linear"). -/
lemma act_shiftHom (a : K0 (EndGr D)) (t : ℤ) (x : K0 (Deg0 V)) :
    act a (shiftHom t x) = shiftHom t (act a x) := by
  induction a using induction_on with
  | zero => simp
  | neg a h => simp [h]
  | add a a' h h' => simp [h, h']
  | mk G => simpa using actEnd_shiftHom G t x

/-- The `𝒜`-linear endomorphism of `K0(𝒱^gr)` given by `a ∈ K0(End^gr)`. -/
noncomputable def actₗ (a : K0 (EndGr D)) :
    K0 (Deg0 V) →ₗ[LaurentPolynomial ℤ] K0 (Deg0 V) :=
  laurentLinear (act a) (act_shiftHom a)

@[simp] lemma actₗ_apply (a : K0 (EndGr D)) (x : K0 (Deg0 V)) : actₗ a x = act a x := rfl

end Act

/-! ## The classes `[E_i]`, `[F_i]` -/

section EF

variable [HomGrading V] [IsNegClosed V] [HasShift V] {D : KMData k I Λ V}
  (hD : D.IsGradedDatum)

/-- `[E_i] : K0(𝒱^gr) → K0(𝒱^gr)`, `[M] ↦ [E_i M]` (`𝒜`-linear). -/
noncomputable def Ecls (i : I) : K0 (Deg0 V) →ₗ[LaurentPolynomial ℤ] K0 (Deg0 V) :=
  mapGrₗ (D.E i) (fun f d hf => hD.E_deg i f d hf)

/-- `[F_i] : K0(𝒱^gr) → K0(𝒱^gr)`, `[M] ↦ [F_i M]` (`𝒜`-linear). -/
noncomputable def Fcls (i : I) : K0 (Deg0 V) →ₗ[LaurentPolynomial ℤ] K0 (Deg0 V) :=
  mapGrₗ (D.F i) (fun f d hf => hD.F_deg i f d hf)

@[simp] lemma Ecls_mkGr (i : I) (M : V) : Ecls hD i (mkGr M) = mkGr ((D.E i).obj M) :=
  mapGrₗ_mkGr _ _ _

@[simp] lemma Fcls_mkGr (i : I) (M : V) : Fcls hD i (mkGr M) = mkGr ((D.F i).obj M) :=
  mapGrₗ_mkGr _ _ _

/-- `[E_i]` commutes with the action of every graded strongly equivariant functor
(`ζ_i : E_i G ≅ G E_i` has degree `0`). -/
lemma Ecls_act (i : I) (a : K0 (EndGr D)) (x : K0 (Deg0 V)) :
    Ecls hD i (act a x) = act a (Ecls hD i x) := by
  induction a using induction_on with
  | zero => simp
  | neg a h => simp [h]
  | add a a' h h' => simp [h, h']
  | mk G =>
    induction x using induction_on_gr with
    | zero => simp
    | neg x h => simp only [map_neg, h]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mk M =>
      simp only [act_mk, actEnd_mkGr, Ecls_mkGr]
      exact mkGr_eq_of_iso (((EndGr.toStr D G).ζ i).app M)
        ((EndGr.isGraded G).ζ_deg i M)

/-- `[F_i]` commutes with the action of every graded strongly equivariant functor
(`ζ'_i : F_i G ≅ G F_i` has degree `0`, paper §7.1). -/
lemma Fcls_act (i : I) (a : K0 (EndGr D)) (x : K0 (Deg0 V)) :
    Fcls hD i (act a x) = act a (Fcls hD i x) := by
  induction a using induction_on with
  | zero => simp
  | neg a h => simp [h]
  | add a a' h h' => simp [h, h']
  | mk G =>
    induction x using induction_on_gr with
    | zero => simp
    | neg x h => simp only [map_neg, h]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mk M =>
      simp only [act_mk, actEnd_mkGr, Fcls_mkGr]
      exact mkGr_eq_of_iso (((EndGr.toStr D G).ζ' i).app M)
        ((EndGr.isGraded G).ζ'_hom_deg hD i M)

end EF

/-! ## The functor `Φ^gr` on split Grothendieck groups -/

section Phi

variable [HomGrading V] [IsNegClosed V] {D : KMData k I Λ V}
  {ℬ : Type*} [Category ℬ] [Preadditive ℬ] [HomGrading ℬ] [IsNegClosed ℬ] [MonoidalCategory ℬ]
  [MonoidalCompat ℬ] [MonoidalPreadditive ℬ]
  (Φ : ℬ ⥤ StrEquivEnd D) [Φ.Additive] [Φ.Monoidal] (hΦ : GradedFunctorHyp Φ)
  (hΦm : GradedMonoidalHyp Φ)

/-- **`[Φ] : K0(ℬ^gr) →+* K0(End^gr)`**, `[B] ↦ [Φ(B)]` — a ring homomorphism for the products
`[B][B'] = [B ⊗ B']` and `[G][H] = [G ⊗ H] = [H ∘ G]`; in the paper's conventions this is the
algebra homomorphism `H^op → [End^gr_𝒜(𝒱)]` of Theorem 7.7, since `F_{B ⊗ B'} ≅ F_{B'} ∘ F_B`. -/
noncomputable def PhiRingHom : K0 (Deg0 ℬ) →+* K0 (EndGr D) :=
  letI := Φgr.monoidal Φ hΦ hΦm
  mapRingHom (Φgr Φ hΦ)

@[simp] lemma PhiRingHom_mkGr (B : ℬ) :
    PhiRingHom Φ hΦ hΦm (mkGr B) = mk ((Φgr Φ hΦ).obj ⟨B⟩) := by
  let _ := Φgr.monoidal Φ hΦ hΦm
  exact mapRingHom_mk _ _

/-- The right action of `K0(ℬ^gr)` on `K0(𝒱^gr)`: `[M]·[B] = [Φ(B)(M)]` (for `𝒱_{m,n}`,
`[M]·[B] = [M ⊗_R B]`).  By definition, `[M]·[B] = [Φ(B)]·[M]` (paper, proof of Theorem 7.7). -/
noncomputable def rightAct (x : K0 (Deg0 V)) (b : K0 (Deg0 ℬ)) : K0 (Deg0 V) :=
  act (PhiRingHom Φ hΦ hΦm b) x

lemma rightAct_eq_act (x : K0 (Deg0 V)) (b : K0 (Deg0 ℬ)) :
    rightAct Φ hΦ hΦm x b = act (PhiRingHom Φ hΦ hΦm b) x := rfl

@[simp] lemma rightAct_mkGr_mkGr (M : V) (B : ℬ) :
    rightAct Φ hΦ hΦm (mkGr M) (mkGr B) = mkGr ((Φ.obj B).G.obj M) := by
  rw [rightAct, PhiRingHom_mkGr, act_mk_mkGr]
  rfl

lemma rightAct_mul (x : K0 (Deg0 V)) (b b' : K0 (Deg0 ℬ)) :
    rightAct Φ hΦ hΦm x (b * b') = rightAct Φ hΦ hΦm (rightAct Φ hΦ hΦm x b) b' := by
  simp [rightAct, act_mul]

lemma rightAct_one (x : K0 (Deg0 V)) : rightAct Φ hΦ hΦm x 1 = x := by
  simp [rightAct, act_one]

/-- The right action as a ring homomorphism `K0(ℬ^gr)ᵐᵒᵖ →+* End(K0(𝒱^gr))`. -/
noncomputable def rightActRingHom : (K0 (Deg0 ℬ))ᵐᵒᵖ →+* Module.End ℤ (K0 (Deg0 V)) :=
  (actRingHom (D := D)).comp (RingHom.op (PhiRingHom Φ hΦ hΦm))

lemma rightActRingHom_apply (b : K0 (Deg0 ℬ)) (x : K0 (Deg0 V)) :
    rightActRingHom Φ hΦ hΦm (MulOpposite.op b) x = rightAct Φ hΦ hΦm x b := rfl

variable [HasShift V] (hD : D.IsGradedDatum)

lemma Ecls_rightAct (i : I) (x : K0 (Deg0 V)) (b : K0 (Deg0 ℬ)) :
    Ecls hD i (rightAct Φ hΦ hΦm x b) = rightAct Φ hΦ hΦm (Ecls hD i x) b :=
  Ecls_act hD i _ x

lemma Fcls_rightAct (i : I) (x : K0 (Deg0 V)) (b : K0 (Deg0 ℬ)) :
    Fcls hD i (rightAct Φ hΦ hΦm x b) = rightAct Φ hΦ hΦm (Fcls hD i x) b :=
  Fcls_act hD i _ x

lemma rightAct_shiftHom (t : ℤ) (x : K0 (Deg0 V)) (b : K0 (Deg0 ℬ)) :
    rightAct Φ hΦ hΦm (shiftHom t x) b = shiftHom t (rightAct Φ hΦ hΦm x b) :=
  act_shiftHom _ t x

end Phi

end K0

end CatSW
