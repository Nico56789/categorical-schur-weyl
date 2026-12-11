/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionDiag
public import CategoricalSchurWeyl.Soergel.InversionMixed

/-!
# The inversion relations: from `DKL` to weight pieces

The mixed crossing `σ_ij` of `DKL` on an object `M`, the caps with dots and the cups with dots,
restricted to a weight piece, are the local maps of `InversionLocal.lean` tensored with the
weight piece of `M`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-- A step `Vmn.StepRel`, seen as a `CatSW.StepRel` (the two relations are the same). -/
abbrev StepRel.kl {i : Fin n} {μ ν : WeakComp n m} (s : StepRel i μ ν) : CatSW.StepRel i μ ν := s

/-- The mixed crossing `σ_ij` of `DKL` at the bimodule `Mo` (the composite
`η_{E_j F_i M} ≫ F_i(τ_{F_i M}) ≫ F_i E_j(ε_M)`). -/
noncomputable def sigmaG (i j : Fin n) (Mo : AA k n m ⟶ RR k m) :
    Ebimod k m j ≫ (Fbimod k m i ≫ Mo) ⟶ Fbimod k m i ≫ (Ebimod k m j ≫ Mo) :=
  ((λ_ _).inv ≫ cupGlobal i ▷ _ ≫ (α_ _ _ _).hom) ≫
    Fbimod k m i ◁ ((α_ _ _ _).inv ≫ tauGlobal i j ▷ (Fbimod k m i ≫ Mo) ≫ (α_ _ _ _).hom) ≫
    Fbimod k m i ◁ (Ebimod k m j ◁ ((α_ _ _ _).inv ≫ capGlobal i ▷ Mo ≫ (λ_ Mo).hom))

lemma DKL_σ_app_hom (i j : Fin n) (M : Vcat k n m) :
    (((DKL k n m).σ i j).app M).hom = sigmaG i j M.obj := rfl

section PieceIsos

/-- `pieceMap`, typed in the bicategory `GrAlg k`. -/
noncomputable def pM {X Y : AA k n m ⟶ RR k m} (f : X ⟶ Y) (μ : WeakComp n m) :
    pc X μ ⟶ pc Y μ := pieceMap f μ

lemma pM_comp {X Y Z : AA k n m ⟶ RR k m} (f : X ⟶ Y) (g : Y ⟶ Z) (μ : WeakComp n m) :
    pM (f ≫ g) μ = pM f μ ≫ pM g μ := pieceMap_comp f g

lemma pM_id (X : AA k n m ⟶ RR k m) (μ : WeakComp n m) : pM (𝟙 X) μ = 𝟙 _ := pieceMap_id

lemma pM_sub {X Y : AA k n m ⟶ RR k m} (f g : X ⟶ Y) (μ : WeakComp n m) :
    pM (f - g) μ = pM f μ - pM g μ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine (pieceMap_add f (-g)).trans (congrArg _ ?_)
  have := pieceMap_smul (i := μ) (-1 : k) g
  simp only [neg_smul, one_smul] at this
  exact this

lemma pM_zero (X Y : AA k n m ⟶ RR k m) (μ : WeakComp n m) : pM (0 : X ⟶ Y) μ = 0 :=
  pieceMap_zero

variable {i : Fin n} {μ ν : WeakComp n m}

/-- `EpieceIso`, typed in the bicategory `GrAlg k`: `(E_i ≫ M)_ν ≅ E_p ≫ M_μ`. -/
noncomputable def Eiso (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    pc (Ebimod k m i ≫ M) ν ≅ Ep k i μ ν ≫ pc M μ := EpieceIso hs M

/-- `FpieceIso`, typed in the bicategory `GrAlg k`: `(F_i ≫ M)_μ ≅ F_p ≫ M_ν`. -/
noncomputable def Fiso (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    pc (Fbimod k m i ≫ M) μ ≅ Fp k i μ ν ≫ pc M ν := FpieceIso hs M

omit [IsDomain k] in
lemma Eiso_naturality (hs : StepRel i μ ν) {M M' : AA k n m ⟶ RR k m} (f : M ⟶ M') :
    pM (Ebimod k m i ◁ f) ν ≫ (Eiso hs M').hom =
      (Eiso hs M).hom ≫ Ep k i μ ν ◁ pM f μ := EpieceIso_naturality hs f

omit [IsDomain k] in
lemma Fiso_naturality (hs : StepRel i μ ν) {M M' : AA k n m ⟶ RR k m} (f : M ⟶ M') :
    pM (Fbimod k m i ◁ f) μ ≫ (Fiso hs M').hom =
      (Fiso hs M).hom ≫ Fp k i μ ν ◁ pM f ν := FpieceIso_naturality hs f

omit [IsDomain k] in
lemma Eiso_x (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    pM (xGlobal i ▷ M) ν ≫ (Eiso hs M).hom = (Eiso hs M).hom ≫ dotShift hs ▷ pc M μ :=
  xGlobal_piece hs M

lemma Eiso_cap (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (Eiso hs (Fbimod k m i ≫ M)).inv ≫
      pM ((α_ (Ebimod k m i) (Fbimod k m i) M).inv ≫ capGlobal i ▷ M ≫ (λ_ M).hom) ν =
      Ep k i μ ν ◁ (Fiso hs M).hom ≫ (α_ (Ep k i μ ν) (Fp k i μ ν) (pc M ν)).inv ≫
        capShift hs ▷ pc M ν ≫ (λ_ (pc M ν)).hom := by
  have h6 : Ep k i μ ν ◁ (Fiso hs M).inv ≫ (Eiso hs (Fbimod k m i ≫ M)).inv ≫
      pM ((α_ (Ebimod k m i) (Fbimod k m i) M).inv ≫ capGlobal i ▷ M ≫ (λ_ M).hom) ν =
      (α_ (Ep k i μ ν) (Fp k i μ ν) (pc M ν)).inv ≫ capShift hs ▷ pc M ν ≫
        (λ_ (pc M ν)).hom := capGlobal_piece hs M
  rw [← h6, ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
    Category.id_comp]

lemma cup_Fiso (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    pM ((λ_ M).inv ≫ cupGlobal i ▷ M ≫ (α_ (Fbimod k m i) (Ebimod k m i) M).hom) μ ≫
      (Fiso hs (Ebimod k m i ≫ M)).hom =
      (λ_ (pc M μ)).inv ≫ cupShift hs ▷ pc M μ ≫ (α_ (Fp k i μ ν) (Ep k i μ ν) (pc M μ)).hom ≫
        Fp k i μ ν ◁ (Eiso hs M).inv := by
  have h1 : (λ_ (pc M μ)).inv ≫ cupShift hs ▷ pc M μ ≫
      (α_ (Fp k i μ ν) (Ep k i μ ν) (pc M μ)).hom ≫ Fp k i μ ν ◁ (Eiso hs M).inv ≫
      (Fiso hs (Ebimod k m i ≫ M)).inv =
      pM ((λ_ M).inv ≫ cupGlobal i ▷ M ≫ (α_ (Fbimod k m i) (Ebimod k m i) M).hom) μ :=
    cupGlobal_piece hs M
  rw [← h1]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PieceIsos

section SigmaPiece

variable {i j : Fin n} {ν ρ μ μ' : WeakComp n m}
  (s1 : StepRel j ν ρ) (s2 : StepRel i ρ μ') (s3 : StepRel i ν μ) (s4 : StepRel j μ μ')
  (Mo : AA k n m ⟶ RR k m)

/-- The weight piece `ρ` of `E_j F_i M`: `E_j(ν){…} ⊗ (F_i(μ){…} ⊗ M_μ)`. -/
noncomputable def srcIso : pc (Ebimod k m j ≫ (Fbimod k m i ≫ Mo)) ρ ≅
    Ep k j ν ρ ≫ (Fp k i ν μ ≫ pc Mo μ) :=
  Eiso s1 (Fbimod k m i ≫ Mo) ≪≫ whiskerLeftIso (Ep k j ν ρ) (Fiso s3 Mo)

/-- The weight piece `ρ` of `F_i E_j M`: `F_i(μ'){…} ⊗ (E_j(μ){…} ⊗ M_μ)`. -/
noncomputable def tgtIso : pc (Fbimod k m i ≫ (Ebimod k m j ≫ Mo)) ρ ≅
    Fp k i ρ μ' ≫ (Ep k j μ μ' ≫ pc Mo μ) :=
  Fiso s2 (Ebimod k m j ≫ Mo) ≪≫ whiskerLeftIso (Fp k i ρ μ') (Eiso s4 Mo)

/-- **The mixed crossing on weight pieces**: on the piece of weight `ρ`, `σ_ij` is the local mixed
crossing `sigmaLoc s1 s2 s3 s4 (M_μ)`. -/
theorem sigmaG_piece :
    pM (sigmaG i j Mo) ρ ≫ (tgtIso s2 s4 Mo).hom =
      (srcIso s1 s3 Mo).hom ≫ sigmaLoc s1.kl s2.kl s3.kl s4.kl (pc Mo μ) := by
  have h4 : pM ((α_ (Ebimod k m i) (Ebimod k m j) (Fbimod k m i ≫ Mo)).inv ≫
      tauGlobal i j ▷ (Fbimod k m i ≫ Mo) ≫
      (α_ (Ebimod k m j) (Ebimod k m i) (Fbimod k m i ≫ Mo)).hom) μ' ≫
      (Eiso s4 (Ebimod k m i ≫ Fbimod k m i ≫ Mo)).hom ≫
        Ep k j μ μ' ◁ (Eiso s3 (Fbimod k m i ≫ Mo)).hom =
      ((Eiso s2 (Ebimod k m j ≫ Fbimod k m i ≫ Mo)).hom ≫
        Ep k i ρ μ' ◁ (Eiso s1 (Fbimod k m i ≫ Mo)).hom) ≫
        (α_ (Ep k i ρ μ') (Ep k j ν ρ) (pc (Fbimod k m i ≫ Mo) ν)).inv ≫
        crossShift s1 s2 s3 s4 ▷ pc (Fbimod k m i ≫ Mo) ν ≫
        (α_ (Ep k j μ μ') (Ep k i ν μ) (pc (Fbimod k m i ≫ Mo) ν)).hom :=
    tauGlobal_piece s1 s2 s3 s4 (Fbimod k m i ≫ Mo)
  have h4' : pM ((α_ (Ebimod k m i) (Ebimod k m j) (Fbimod k m i ≫ Mo)).inv ≫
      tauGlobal i j ▷ (Fbimod k m i ≫ Mo) ≫
      (α_ (Ebimod k m j) (Ebimod k m i) (Fbimod k m i ≫ Mo)).hom) μ' ≫
      (Eiso s4 (Ebimod k m i ≫ Fbimod k m i ≫ Mo)).hom =
      ((Eiso s2 (Ebimod k m j ≫ Fbimod k m i ≫ Mo)).hom ≫
        Ep k i ρ μ' ◁ (Eiso s1 (Fbimod k m i ≫ Mo)).hom) ≫
        (α_ (Ep k i ρ μ') (Ep k j ν ρ) (pc (Fbimod k m i ≫ Mo) ν)).inv ≫
        crossShift s1 s2 s3 s4 ▷ pc (Fbimod k m i ≫ Mo) ν ≫
        (α_ (Ep k j μ μ') (Ep k i ν μ) (pc (Fbimod k m i ≫ Mo) ν)).hom ≫
        Ep k j μ μ' ◁ (Eiso s3 (Fbimod k m i ≫ Mo)).inv := by
    have := h4 =≫ (Ep k j μ μ' ◁ (Eiso s3 (Fbimod k m i ≫ Mo)).inv)
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id] at this
    simpa only [Category.assoc] using this
  have hin : (Eiso s2 (Ebimod k m j ≫ Fbimod k m i ≫ Mo)).inv ≫
      pM ((α_ (Ebimod k m i) (Ebimod k m j) (Fbimod k m i ≫ Mo)).inv ≫
        tauGlobal i j ▷ (Fbimod k m i ≫ Mo) ≫
        (α_ (Ebimod k m j) (Ebimod k m i) (Fbimod k m i ≫ Mo)).hom) μ' ≫
      pM (Ebimod k m j ◁ ((α_ (Ebimod k m i) (Fbimod k m i) Mo).inv ≫
        capGlobal i ▷ Mo ≫ (λ_ Mo).hom)) μ' ≫ (Eiso s4 Mo).hom =
      Ep k i ρ μ' ◁ (srcIso s1 s3 Mo).hom ≫
        (α_ (Ep k i ρ μ') (Ep k j ν ρ) (Fp k i ν μ ≫ pc Mo μ)).inv ≫
        crossShift s1 s2 s3 s4 ▷ (Fp k i ν μ ≫ pc Mo μ) ≫
        (α_ (Ep k j μ μ') (Ep k i ν μ) (Fp k i ν μ ≫ pc Mo μ)).hom ≫
        Ep k j μ μ' ◁ ((α_ (Ep k i ν μ) (Fp k i ν μ) (pc Mo μ)).inv ≫ capShift s3 ▷ pc Mo μ ≫
          (λ_ (pc Mo μ)).hom) := by
    rw [Eiso_naturality, reassoc_of% h4']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp, Eiso_cap, Bicategory.whiskerLeft_comp,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc]
    rfl
  have htgt : (tgtIso s2 s4 Mo).hom =
      (Fiso s2 (Ebimod k m j ≫ Mo)).hom ≫ Fp k i ρ μ' ◁ (Eiso s4 Mo).hom := rfl
  rw [htgt, sigmaG, pM_comp, pM_comp (Fbimod k m i ◁ _), Category.assoc, Category.assoc,
    reassoc_of% (Fiso_naturality s2 (Ebimod k m j ◁ _)),
    reassoc_of% (Fiso_naturality s2 _), reassoc_of% (cup_Fiso s2 _)]
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [hin]
  change _ = _ ≫ genSigma (cupShift s2) (crossShift s1 s2 s3 s4) (capShift s3) (pc Mo μ)
  rw [genSigma_eq, Bicategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

end SigmaPiece

/-! ### Morphisms out of objects of a single weight -/

section Lift

omit [IsDomain k] in
lemma pM_sum {X Y : AA k n m ⟶ RR k m} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y))
    (μ : WeakComp n m) : pM (∑ j ∈ s, f j) μ = ∑ j ∈ s, pM (f j) μ :=
  (pieceFunctor (fun μ : WeakComp n m => Rinv k m (L μ)) (RR k m) μ).map_sum f s

omit [IsDomain k] in
lemma Vcat_sum_hom' {X Y : Vcat k n m} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ j ∈ s, f j).hom = ∑ j ∈ s, (f j).hom :=
  (PV k n m).ι.map_sum f s

omit [IsDomain k] in
lemma Vcat_add_hom {X Y : Vcat k n m} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  (PV k n m).ι.map_add

omit [IsDomain k] in
lemma Vcat_zero_hom {X Y : Vcat k n m} : (0 : X ⟶ Y).hom = 0 :=
  (PV k n m).ι.map_zero X Y

variable (μ : WeakComp n m)

/-- The extension `x ↦ g(e_μ x)` of a map between weight pieces. -/
noncomputable def pieceExtₗ (X Y : AA k n m ⟶ RR k m) :
    (pc X μ →ₗ[k] pc Y μ) →ₗ[k] (X →ₗ[k] Y) where
  toFun h := pieceVal ∘ₗ h ∘ₗ pieceProj X μ
  map_add' g h := LinearMap.ext fun x => by simp
  map_smul' c g := LinearMap.ext fun x => by simp

omit [IsDomain k] in
lemma pieceExtₗ_mem_homDeg {X Y : AA k n m ⟶ RR k m} {d : ℤ} {g : pc X μ →ₗ[k] pc Y μ}
    (hg : g ∈ homDeg (pc X μ) (pc Y μ) d) : pieceExtₗ μ X Y g ∈ homDeg X Y d := by
  refine ⟨⟨fun a x => ?_, fun b x => ?_⟩, fun e x hx => ?_⟩
  · show pieceVal (g (pieceProj X μ (X.lact a x))) = Y.lact a (pieceVal (g (pieceProj X μ x)))
    rw [pieceProj_lact, hg.1.1, pieceVal_lact, ← pieceVal_eq_lact_idem (g (pieceProj X μ x)),
      ← lact_mul_apply, ← lact_mul_apply, GrAlg.pi.mul_idem, GrAlg.pi.single_apply_self,
      GrAlg.pi.mul_idem]
  · show pieceVal (g (pieceProj X μ (X.ract b x))) = Y.ract b (pieceVal (g (pieceProj X μ x)))
    rw [pieceProj_ract, hg.1.2, pieceVal_ract]
  · show pieceVal (g (pieceProj X μ x)) ∈ Y.deg (e + d)
    exact mem_piece_deg.1 (hg.2 e _ (pieceProj_mem_deg hx))

/-- The extension of a morphism between weight pieces. -/
noncomputable def pieceExt {X Y : AA k n m ⟶ RR k m} (g : pc X μ ⟶ pc Y μ) : X ⟶ Y :=
  ⟨pieceExtₗ μ X Y g.toLin, mem_homAll_of_homDeg (pieceExtₗ μ X Y) id
    (fun _ _ hg => pieceExtₗ_mem_homDeg μ hg) g.mem⟩

omit [IsDomain k] in
lemma pM_pieceExt {X Y : AA k n m ⟶ RR k m} (g : pc X μ ⟶ pc Y μ) : pM (pieceExt μ g) μ = g := by
  apply GrBimod.hom_ext_apply
  intro y
  apply pieceVal_injective
  show pieceVal ((pieceMap (pieceExt μ g) μ).toLin y) = _
  rw [pieceVal_pieceMap]
  show pieceVal (g.toLin (pieceProj X μ (pieceVal y))) = _
  rw [pieceProj_pieceVal]

/-- The lift of a morphism between weight pieces to `𝒱_{m,n}`. -/
noncomputable def liftV {X Y : Vcat k n m} (g : pc X.obj μ ⟶ pc Y.obj μ) : X ⟶ Y :=
  ObjectProperty.homMk (pieceExt μ g)

omit [IsDomain k] in
lemma pM_liftV {X Y : Vcat k n m} (g : pc X.obj μ ⟶ pc Y.obj μ) : pM (liftV μ g).hom μ = g :=
  pM_pieceExt μ g

omit [IsDomain k] in
/-- Morphisms out of an object of weight `μ` are determined by their `μ`-piece. -/
lemma Vcat_hom_ext {X Y : Vcat k n m} (hX : wtZ k m (ofComp μ) X.obj) {f g : X ⟶ Y}
    (h : pM f.hom μ = pM g.hom μ) : f = g := by
  apply ObjectProperty.hom_ext
  apply hom_ext_piece
  intro κ
  by_cases hκ : κ = μ
  · subst hκ; exact h
  · exact (hX κ (fun e => hκ (ofComp_injective e))).eq_of_src _ _

omit [IsDomain k] in
lemma Vcat_isZero {X : Vcat k n m} (h : IsZero X.obj) : IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (PV k n m).ι X h

omit [IsDomain k] in
lemma Vcat_isZero_of_piece {X : Vcat k n m} (hX : wtZ k m (ofComp μ) X.obj)
    (h : IsZero (piece X.obj μ)) : IsZero X :=
  Vcat_isZero (isZero_iff_piece.2 fun κ => by
    by_cases hκ : κ = μ
    · subst hκ; exact h
    · exact hX κ (fun e => hκ (ofComp_injective e)))

end Lift

/-! ### Caps and cups with dots on weight pieces -/

section RhoPiece

variable {i : Fin n} {ν μ π : WeakComp n m}

/-- The cap with `r` dots of `DKL`, at the bimodule `Mo`. -/
noncomputable def capDotsG (i : Fin n) (Mo : AA k n m ⟶ RR k m) :
    ℕ → (Ebimod k m i ≫ (Fbimod k m i ≫ Mo) ⟶ Mo)
  | 0 => (α_ _ _ _).inv ≫ capGlobal i ▷ Mo ≫ (λ_ Mo).hom
  | r + 1 => xGlobal i ▷ (Fbimod k m i ≫ Mo) ≫ capDotsG i Mo r

/-- The cup with `r` dots of `DKL`, at the bimodule `Mo`. -/
noncomputable def cupDotsG (i : Fin n) (Mo : AA k n m ⟶ RR k m) :
    ℕ → (Mo ⟶ Fbimod k m i ≫ (Ebimod k m i ≫ Mo))
  | 0 => (λ_ Mo).inv ≫ cupGlobal i ▷ Mo ≫ (α_ _ _ _).hom
  | r + 1 => cupDotsG i Mo r ≫ Fbimod k m i ◁ (xGlobal i ▷ Mo)

lemma capDots_app_hom (i : Fin n) (M : Vcat k n m) (r : ℕ) :
    (((DKL k n m).capDots i r).app M).hom = capDotsG i M.obj r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun f => xGlobal i ▷ (Fbimod k m i ≫ M.obj) ≫ f) ih

lemma cupDots_app_hom (i : Fin n) (M : Vcat k n m) (r : ℕ) :
    (((DKL k n m).cupDots i r).app M).hom = cupDotsG i M.obj r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun f => f ≫ Fbimod k m i ◁ (xGlobal i ▷ M.obj)) ih

theorem capDotsG_piece (t1 : StepRel i ν μ) (Mo : AA k n m ⟶ RR k m) (r : ℕ) :
    pM (capDotsG i Mo r) μ = (srcIso t1 t1 Mo).hom ≫ capLoc t1.kl (pc Mo μ) r := by
  have e : (srcIso t1 t1 Mo).hom = (Eiso t1 (Fbimod k m i ≫ Mo)).hom ≫
      Ep k i ν μ ◁ (Fiso t1 Mo).hom := rfl
  induction r with
  | zero =>
    have h := Eiso_cap t1 Mo
    change _ = _ ≫ ((α_ _ _ _).inv ≫ capShift t1 ▷ pc Mo μ ≫ (λ_ (pc Mo μ)).hom)
    rw [e, Category.assoc, ← h, Iso.hom_inv_id_assoc]
    rfl
  | succ r ih =>
    change pM (xGlobal i ▷ (Fbimod k m i ≫ Mo) ≫ capDotsG i Mo r) μ =
      _ ≫ (dotShift t1 ▷ (Fp k i ν μ ≫ pc Mo μ) ≫ capLoc t1.kl (pc Mo μ) r)
    rw [pM_comp, ih, e, Category.assoc, reassoc_of% (Eiso_x t1 (Fbimod k m i ≫ Mo)),
      ← whisker_exchange_assoc]
    simp only [Category.assoc]

theorem cupDotsG_piece (t2 : StepRel i μ π) (Mo : AA k n m ⟶ RR k m) (r : ℕ) :
    pM (cupDotsG i Mo r) μ ≫ (tgtIso t2 t2 Mo).hom = cupLoc t2.kl (pc Mo μ) r := by
  have e : (tgtIso t2 t2 Mo).hom = (Fiso t2 (Ebimod k m i ≫ Mo)).hom ≫
      Fp k i μ π ◁ (Eiso t2 Mo).hom := rfl
  induction r with
  | zero =>
    change pM ((λ_ Mo).inv ≫ cupGlobal i ▷ Mo ≫ (α_ (Fbimod k m i) (Ebimod k m i) Mo).hom) μ ≫
      _ = (λ_ (pc Mo μ)).inv ≫ cupShift t2 ▷ pc Mo μ ≫ (α_ _ _ _).hom
    rw [e, reassoc_of% (cup_Fiso t2 Mo)]
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  | succ r ih =>
    change pM (cupDotsG i Mo r ≫ Fbimod k m i ◁ (xGlobal i ▷ Mo)) μ ≫ _ =
      cupLoc t2.kl (pc Mo μ) r ≫ Fp k i μ π ◁ (dotShift t2 ▷ pc Mo μ)
    rw [pM_comp, e, Category.assoc, reassoc_of% (Fiso_naturality t2 (xGlobal i ▷ Mo)),
      ← Bicategory.whiskerLeft_comp, Eiso_x, Bicategory.whiskerLeft_comp, ← Category.assoc,
      ← Category.assoc, Category.assoc _ (Fiso t2 (Ebimod k m i ≫ Mo)).hom, ← e, ih]

theorem sigmaD_piece (t1 : StepRel i ν μ) (t2 : StepRel i μ π) (Mo : AA k n m ⟶ RR k m) :
    pM (sigmaG i i Mo) μ ≫ (tgtIso t2 t2 Mo).hom =
      (srcIso t1 t1 Mo).hom ≫ sigmaD t1.kl t2.kl (pc Mo μ) :=
  sigmaG_piece t1 t2 t1 t2 Mo

end RhoPiece

end Vmn

end CatSW

