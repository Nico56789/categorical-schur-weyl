/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremA
public import CategoricalSchurWeyl.DoubleCentralizer.Graded

/-!
# Theorem 7.2 (graded Theorem A) for `𝒱_{m,n}`: the gradings

We equip the categories `𝒱_{m,n}` (`Vcat`) and `𝓑` (`Bcat`) with their gradings on morphisms
(`IsDeg f d` iff the underlying bimodule map is homogeneous of degree `d`), and check the
hypotheses of the abstract graded theory (DoubleCentralizer/Graded.lean) which only involve
the functor `Φ τ` itself:

* `HomGrading (Vcat k n m)`, `HomGrading (Bcat k m)`, `HomGrading.MonoidalCompat (Bcat k m)`;
* `Φ_gradedFunctorHyp τ`: every `- ⊗_R B` is a graded strongly equivariant functor (its `ζ_i`
  are associators, of degree `0`), and `M ⊗ f` has degree `0` if `f` has;
* `Φ_gradedMonoidalHyp τ`: the structure isomorphisms of the monoidal functor `Φ τ`
  (associators and unitors) have degree `0`;
* `Φ_hDeg τ`: if all components `M ⊗ g` of `Φ(g)` have degree `0`, then so has `g` (it is enough
  to look at `R_ω ⊗ g`, and `R_ω ⊗ B ≅ B` in degree `0`).

Nothing here depends on the crossings `τ`.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### The gradings -/

/-- The grading on morphisms of `𝒱_{m,n}`: `f` has degree `d` iff the underlying bimodule map is
homogeneous of degree `d`. -/
noncomputable instance instHomGradingVcat : HomGrading (Vcat k n m) where
  IsDeg f d := f.hom.IsHomogeneous d
  isDeg_id M := Hom.isHomogeneous_id M.obj
  isDeg_comp hf hg := Hom.IsHomogeneous.comp hf hg
  isDeg_zero d := Hom.isHomogeneous_zero d
  isDeg_add {M N f g d} hf hg := by
    change ((PV k n m).ι.map (f + g)).IsHomogeneous d
    rw [Functor.map_add]
    exact hf.add hg
  isDeg_inv e d h := GrBimod.Iso.inv_isHomogeneous ((PV k n m).ι.mapIso e) h

omit [IsDomain k] in
lemma isDeg_Vcat_iff {M N : Vcat k n m} (f : M ⟶ N) (d : ℤ) :
    IsDeg f d ↔ f.hom.IsHomogeneous d := Iff.rfl

/-- The grading on morphisms of `𝓑`. -/
noncomputable instance instHomGradingBcat : HomGrading (Bcat k m) where
  IsDeg f d := f.hom.IsHomogeneous d
  isDeg_id M := Hom.isHomogeneous_id M.obj
  isDeg_comp hf hg := Hom.IsHomogeneous.comp hf hg
  isDeg_zero d := Hom.isHomogeneous_zero d
  isDeg_add {M N f g d} hf hg := by
    change ((Pℬ k m).ι.map (f + g)).IsHomogeneous d
    rw [Functor.map_add]
    exact hf.add hg
  isDeg_inv e d h := GrBimod.Iso.inv_isHomogeneous ((Pℬ k m).ι.mapIso e) h

omit [IsDomain k] in
lemma isDeg_Bcat_iff {B B' : Bcat k m} (f : B ⟶ B') (d : ℤ) :
    IsDeg f d ↔ f.hom.IsHomogeneous d := Iff.rfl

omit [IsDomain k] in
/-- The grading of `𝓑` is compatible with its monoidal structure. -/
instance : HomGrading.MonoidalCompat (Bcat k m) where
  whiskerLeft X _ _ _ _ hf := GrAlg.whiskerLeft_isHomogeneous X.obj hf
  whiskerRight _ Z _ hf := GrAlg.whiskerRight_isHomogeneous hf Z.obj
  associator X Y Z := GrAlg.associator_hom_isHomogeneous X.obj Y.obj Z.obj
  leftUnitor X := GrAlg.leftUnitor_hom_isHomogeneous X.obj
  rightUnitor X := GrAlg.rightUnitor_hom_isHomogeneous X.obj

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-! ### The functor `F = Φ τ` and the gradings -/

/-- For `B ∈ 𝓑`, the strongly equivariant functor `- ⊗_R B` is graded: `f ⊗ B` has the degree of
`f`, and `ζ^B_i` is an associator, of degree `0`. -/
theorem Φ_obj_isGraded (B : Bcat k m) : ((Φ τ).obj B).IsGraded where
  map_deg f _ hf := GrAlg.whiskerRight_isHomogeneous (f := f.hom) hf B.obj
  ζ_deg i M := GrAlg.associator_inv_isHomogeneous (Ebimod k m i) M.obj B.obj

/-- `Φ τ` induces a functor `𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})`: `M ⊗ f` has the degree of `f`. -/
theorem Φ_gradedFunctorHyp : GradedFunctorHyp (Φ τ) where
  obj_graded := Φ_obj_isGraded τ
  map_deg f hf M := GrAlg.whiskerLeft_isHomogeneous M.obj (g := f.hom) hf

open Functor.LaxMonoidal in
/-- The associativity and unit isomorphisms of `Φ τ` have degree `0` (paper, proof of
Theorem 7.2). -/
theorem Φ_gradedMonoidalHyp : GradedMonoidalHyp (Φ τ) where
  μ_deg B B' M := GrAlg.associator_hom_isHomogeneous M.obj B.obj B'.obj
  ε_deg M := GrAlg.rightUnitor_inv_isHomogeneous M.obj

/-- If the component `R_ω ⊗ g` of `Φ(g)` has degree `0`, then `g` has degree `0` (paper, proof of
Theorem 7.2: "since `η_M = 1_M ⊗ g`, we see that `η` has degree zero if and only if `g` does").
We use `R_ω ⊗ B ≅ B`, `r ⊗ b ↦ r b`, which preserves degrees. -/
theorem Φ_hDeg {B B' : Bcat k m} (f : B ⟶ B')
    (hf : ∀ M : Vcat k n m, IsDeg (((Φ τ).map f).nat.app M) 0) : IsDeg f 0 := by
  have h : (Rmu k (omega n m) ◁ f.hom).IsHomogeneous 0 := hf (Rω k n m)
  intro i b hb
  have h1 := h.map_mem (rmuTensorFrom_mem_deg (omega n m) B.obj hb)
  rw [rmuTensorFrom_whiskerLeft] at h1
  have h2 := rmuTensorTo_mem_deg (omega n m) B'.obj h1
  rwa [rmuTensorTo_from] at h2

/-! ### The datum `D τ` is graded -/

/-- The weight decomposition of an object of `𝒱_{m,n}`, with degree-`0` structure maps. -/
theorem D_wt_decomp (M : Vcat k n m) : ∃ (ι : Type) (_ : Fintype ι) (N : ι → Vcat k n m)
    (lam : ι → Wt n) (p : ∀ j, M ⟶ N j) (q : ∀ j, N j ⟶ M), (∀ j, (D τ).wt (lam j) (N j)) ∧
      (∀ j, IsDeg (p j) 0) ∧ (∀ j, IsDeg (q j) 0) ∧ ∑ j, p j ≫ q j = 𝟙 M := by
  let Z : WeakComp n m → GrBimod (AA k n m) (RR k m) := fun μ =>
    GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) μ (GrBimod.piece M.obj μ)
  let Nc : WeakComp n m → Vcat k n m := fun μ => ⟨Z μ, (M.property.inflate_piece μ).1⟩
  refine ⟨WeakComp n m, inferInstance, Nc, fun μ => ofComp μ,
    fun μ => ObjectProperty.homMk ((GrBimod.pieceIso M.obj).hom ≫ GrBimod.directSumπ Z μ),
    fun μ => ObjectProperty.homMk (GrBimod.directSumι Z μ ≫ (GrBimod.pieceIso M.obj).inv),
    fun μ => (M.property.inflate_piece μ).2, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact (GrBimod.pieceIso_hom_isHomogeneous M.obj).comp₀ (GrBimod.directSumπ_isHomogeneous Z μ)
  · exact (GrBimod.directSumι_isHomogeneous Z μ).comp₀ (GrBimod.pieceIso_inv_isHomogeneous M.obj)
  apply (PV k n m).ι.map_injective
  rw [Functor.map_sum]
  simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.homMk_hom, Category.assoc, ObjectProperty.FullSubcategory.id_hom]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  rw [GrBimod.directSum_total, Category.comp_id, Iso.hom_inv_id]

/-! ### Degrees of the cup and the cap on weight spaces -/

section CupCap

open GrBimod

omit [IsDomain k] in
/-- A morphism of `(AA, R)`-bimodules is homogeneous of degree `d` as soon as all its weight
pieces are. -/
lemma isHomogeneous_of_pieceMap {M M' : AA k n m ⟶ RR k m} (f : M ⟶ M') (d : ℤ)
    (h : ∀ ρ : WeakComp n m, (pieceMap f ρ).IsHomogeneous d) : f.IsHomogeneous d := by
  intro j x hx
  rw [← sum_pieceVal_pieceProj (M := M) x, map_sum]
  refine Submodule.sum_mem _ fun ρ _ => ?_
  rw [← pieceVal_pieceMap]
  exact (h ρ).map_mem (pieceProj_mem_deg hx)

omit [IsDomain k] in
lemma isHomogeneous_of_isZero_src' {A B : GrAlg k} {X Y : GrBimod A B} (hX : Limits.IsZero X)
    (f : X ⟶ Y) (d : ℤ) : f.IsHomogeneous d := by
  rw [hX.eq_of_src f 0]; exact Hom.isHomogeneous_zero d

omit [IsDomain k] in
lemma isHomogeneous_of_isZero_tgt' {A B : GrAlg k} {X Y : GrBimod A B} (hY : Limits.IsZero Y)
    (f : X ⟶ Y) (d : ℤ) : f.IsHomogeneous d := by
  rw [hY.eq_of_tgt f 0]; exact Hom.isHomogeneous_zero d

omit [IsDomain k] in
lemma isHomogeneous_of_eq {A B : GrAlg k} {X Y : GrBimod A B} {f : X ⟶ Y} {d e : ℤ}
    (h : f.IsHomogeneous d) (hde : d = e) : f.IsHomogeneous e := hde ▸ h

omit [IsDomain k] in
/-- `pairing (ofComp ρ) i = ρ_i - ρ_{i+1}`. -/
lemma pairing_ofComp' (ρ : WeakComp n m) (i : Fin n) :
    pairing (ofComp ρ) i = (ρ.1 i.castSucc : ℤ) - ρ.1 i.succ := rfl

omit [IsDomain k] in
/-- `⟨λ - α_i, α_i^∨⟩ = ⟨λ, α_i^∨⟩ - 2`. -/
lemma pairing_sub_α (lam : Wt n) (i : Fin n) : pairing (lam - α i) i = pairing lam i - 2 := by
  have h := pairing_α_self i
  simp only [pairing, Pi.sub_apply] at h ⊢
  omega

/-- The cap on a weight piece: for a step `(μ, ν)`, the piece of weight `ν` of
`ε_i : E_i F_i M ⟶ M` is homogeneous of degree `1 - ⟨ν, α_i^∨⟩`. -/
lemma pieceMap_cap_isHomogeneous {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν)
    (M : AA k n m ⟶ RR k m) :
    (pieceMap ((α_ (Ebimod k m i) (Fbimod k m i) M).inv ≫ capGlobal i ▷ M ≫ (λ_ M).hom) ν
      ).IsHomogeneous (1 - ((ν.1 i.castSucc : ℤ) - ν.1 i.succ)) := by
  have h := capGlobal_piece hs M
  have key : pieceMap ((α_ (Ebimod k m i) (Fbimod k m i) M).inv ≫ capGlobal i ▷ M ≫
      (λ_ M).hom) ν = (EpieceIso hs (Fbimod k m i ≫ M)).hom ≫
        GrBimod.whiskerLeft (Ep k i μ ν) (FpieceIso hs M).hom ≫
        ((α_ (Ep k i μ ν) (Fp k i μ ν) (pc M ν)).inv ≫ capShift hs ▷ pc M ν ≫
          (λ_ (pc M ν)).hom) := by
    rw [← h, ← Category.assoc (GrBimod.whiskerLeft _ _), ← GrBimod.whiskerLeft_comp,
      Iso.hom_inv_id, GrBimod.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [key]
  have h1 := (EpieceIso_hom_isHomogeneous hs (Fbimod k m i ≫ M)).comp
    ((GrBimod.whiskerLeft_isHomogeneous (Ep k i μ ν) (FpieceIso_hom_isHomogeneous hs M)).comp
      ((GrAlg.associator_inv_isHomogeneous _ _ _).comp
        ((GrAlg.whiskerRight_isHomogeneous (capShift_isHomogeneous hs) _).comp
          (GrAlg.leftUnitor_hom_isHomogeneous _))))
  simpa using h1

/-- The cup on a weight piece: for a step `(μ, ν)`, the piece of weight `μ` of
`η_i : M ⟶ F_i E_i M` is homogeneous of degree `1 + ⟨μ, α_i^∨⟩`. -/
lemma pieceMap_cup_isHomogeneous {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν)
    (M : AA k n m ⟶ RR k m) :
    (pieceMap ((λ_ M).inv ≫ cupGlobal i ▷ M ≫ (α_ (Fbimod k m i) (Ebimod k m i) M).hom) μ
      ).IsHomogeneous (1 + ((μ.1 i.castSucc : ℤ) - μ.1 i.succ)) := by
  rw [← cupGlobal_piece hs M]
  have h1 := (GrAlg.leftUnitor_inv_isHomogeneous _).comp
    ((GrAlg.whiskerRight_isHomogeneous (cupShift_isHomogeneous hs) _).comp
      ((GrAlg.associator_hom_isHomogeneous _ _ _).comp
        ((GrBimod.whiskerLeft_isHomogeneous (Fp k i μ ν) (EpieceIso_inv_isHomogeneous hs M)).comp
          (FpieceIso_inv_isHomogeneous hs (Ebimod k m i ≫ M)))))
  simpa using h1

end CupCap

/-- **Degrees of the cup and the cap** (paper, §7.1): on an object `M` of weight `λ`, the cap
`ε_i` at `M` has degree `1 - ⟨λ, α_i^∨⟩` and the cup `η_i` at objects of weight `λ - α_i` (the
weight of `F_i M`) has degree `1 + ⟨λ - α_i, α_i^∨⟩`; these add up to zero. -/
theorem D_cup_cap (i : Fin n) (lam : Wt n) (M : Vcat k n m) (hM : (D τ).wt lam M) :
    ∃ (mu : Wt n) (a : ℤ), (D τ).wt mu (((D τ).F i).obj M) ∧
      IsDeg (((D τ).ε i).app M) (-a) ∧
      ∀ N : Vcat k n m, (D τ).wt mu N → IsDeg (((D τ).η i).app N) a := by
  refine ⟨lam - α i, pairing lam i - 1, D_hF τ i lam M hM, ?_, fun N hN => ?_⟩
  · rw [isDeg_Vcat_iff, D_ε_app_hom]
    refine isHomogeneous_of_pieceMap _ _ fun ρ => ?_
    by_cases hρ : ofComp ρ = lam
    · by_cases hρi : ρ.1 i.castSucc = 0
      · exact isHomogeneous_of_isZero_src' (isZero_piece_E _ hρi) _ _
      · obtain ⟨μ, hs⟩ := exists_stepRel_left_iff.2 (Nat.pos_of_ne_zero hρi)
        have h := pieceMap_cap_isHomogeneous hs M.obj
        rw [← hρ, pairing_ofComp']
        exact isHomogeneous_of_eq h (by omega)
    · exact isHomogeneous_of_isZero_tgt' (hM ρ hρ) _ _
  · rw [isDeg_Vcat_iff, D_η_app_hom]
    refine isHomogeneous_of_pieceMap _ _ fun ρ => ?_
    by_cases hρ : ofComp ρ = lam - α i
    · by_cases hρi : ρ.1 i.succ = 0
      · exact isHomogeneous_of_isZero_tgt' (isZero_piece_F _ hρi) _ _
      · obtain ⟨ν, hs⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hρi)
        have h := pieceMap_cup_isHomogeneous hs N.obj
        have hp := pairing_sub_α lam i
        rw [← hρ, pairing_ofComp'] at hp
        exact isHomogeneous_of_eq h (by omega)
    · exact isHomogeneous_of_isZero_src' (hN ρ hρ) _ _

/-- The 2-representation datum `D τ` on `𝒱_{m,n}` is graded (for an arbitrary family of
crossings `τ`: only `E_i`, `F_i`, the cups and the caps enter). -/
theorem D_isGradedDatum : (D τ).IsGradedDatum where
  E_deg i _ _ f _ hf := GrAlg.whiskerLeft_isHomogeneous (Ebimod k m i) (g := f.hom) hf
  F_deg i _ _ f _ hf := GrAlg.whiskerLeft_isHomogeneous (Fbimod k m i) (g := f.hom) hf
  wt_decomp := D_wt_decomp τ
  cup_cap := D_cup_cap τ

end Vmn

end CatSW
