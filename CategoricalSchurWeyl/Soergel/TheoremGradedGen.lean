/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremGraded

/-!
# Theorem 7.2 for `𝒱_{m,n}`: graded Lemma 6.8 and graded `𝒱_{μ₀} = 𝓑`

For the essential surjectivity part of the graded Theorem A we need graded versions of the two
inputs `h_gen` (Lemma 6.8) and `h_img` (`𝒱_{μ₀} = 𝓑`) of Proposition 6.11:

* `PV_sum_retract_word_graded`: every object `M` of `𝒱_{m,n}` is a finite sum of retracts of
  objects `W_j(R_{μ₀})` **with homogeneous structure maps of opposite degrees**
  (`inc_j` of degree `t_j`, `pr_j` of degree `-t_j`).  The proof of Lemma 6.8 only uses degree-`0`
  maps and the shift isomorphisms `M{t} ≅ M` (of degree `t`), so it gives this graded form;
  `h_gen_graded` is the form used by the abstract theory (words of `TwoRep/Words.lean`).
* `h_img_graded`: every object of weight `μ₀` is isomorphic to `R_{μ₀} ⊗_R B` by an isomorphism
  of degree `0`.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Graded finite sums of retracts of words -/

section SumRetractGr

variable (k) in
/-- `M` is a finite sum of retracts of objects `W_j(R₀)`, with structure maps homogeneous of
opposite degrees. -/
def SumRetractGr (hm : m ≤ n + 1) (M : AA k n m ⟶ RR k m) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : ι → List (Bool × Fin n))
    (inc : ∀ j, M ⟶ wordObj k m (W j) (R0 k hm)) (pr : ∀ j, wordObj k m (W j) (R0 k hm) ⟶ M)
    (t : ι → ℤ), (∀ j, (inc j).IsHomogeneous (t j)) ∧ (∀ j, (pr j).IsHomogeneous (-t j)) ∧
      ∑ j, inc j ≫ pr j = 𝟙 M

lemma SumRetractGr.of_retract_word {hm : m ≤ n + 1} {M : AA k n m ⟶ RR k m}
    {W : List (Bool × Fin n)} (inc : M ⟶ wordObj k m W (R0 k hm))
    (pr : wordObj k m W (R0 k hm) ⟶ M) (t : ℤ) (hinc : inc.IsHomogeneous t)
    (hpr : pr.IsHomogeneous (-t)) (h : inc ≫ pr = 𝟙 M) : SumRetractGr k hm M :=
  ⟨Unit, inferInstance, fun _ => W, fun _ => inc, fun _ => pr, fun _ => t, fun _ => hinc,
    fun _ => hpr, by simpa using h⟩

lemma SumRetractGr.of_retract {hm : m ≤ n + 1} {M N : AA k n m ⟶ RR k m}
    (h : SumRetractGr k hm M) (i : N ⟶ M) (p : M ⟶ N) (a : ℤ) (hi : i.IsHomogeneous a)
    (hp : p.IsHomogeneous (-a)) (hip : i ≫ p = 𝟙 N) : SumRetractGr k hm N := by
  obtain ⟨ι, _, W, inc, pr, t, hinc, hpr, hs⟩ := h
  refine ⟨ι, inferInstance, W, fun j => i ≫ inc j, fun j => pr j ≫ p, fun j => a + t j,
    fun j => hi.comp (hinc j), fun j => ?_, ?_⟩
  · have := (hpr j).comp hp
    rwa [show -t j + -a = -(a + t j) by omega] at this
  have : ∑ j, (i ≫ inc j) ≫ pr j ≫ p = i ≫ (∑ j, inc j ≫ pr j) ≫ p := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp [Category.assoc]
  rw [this, hs, Category.id_comp, hip]

lemma SumRetractGr.of_iso {hm : m ≤ n + 1} {M N : AA k n m ⟶ RR k m} (h : SumRetractGr k hm M)
    (e : N ≅ M) (a : ℤ) (he : e.hom.IsHomogeneous a) : SumRetractGr k hm N :=
  h.of_retract e.hom e.inv a he (GrBimod.Iso.inv_isHomogeneous e he) e.hom_inv_id

lemma SumRetractGr.directSum {hm : m ≤ n + 1} {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → (AA k n m ⟶ RR k m)) (h : ∀ s, SumRetractGr k hm (Z s)) :
    SumRetractGr k hm (GrBimod.directSum Z) := by
  choose ι hι W inc pr t hinc hpr hs using h
  let _ : ∀ s, Fintype (ι s) := hι
  refine ⟨Σ s, ι s, inferInstance, fun q => W q.1 q.2,
    fun q => GrBimod.directSumπ Z q.1 ≫ inc q.1 q.2,
    fun q => pr q.1 q.2 ≫ GrBimod.directSumι Z q.1, fun q => t q.1 q.2,
    fun q => ?_, fun q => ?_, ?_⟩
  · simpa using (GrBimod.directSumπ_isHomogeneous Z q.1).comp (hinc q.1 q.2)
  · simpa using (hpr q.1 q.2).comp (GrBimod.directSumι_isHomogeneous Z q.1)
  rw [Fintype.sum_sigma, ← GrBimod.directSum_total Z]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∑ j : ι s, (GrBimod.directSumπ Z s ≫ inc s j) ≫ pr s j ≫ GrBimod.directSumι Z s =
      GrBimod.directSumπ Z s ≫ (∑ j, inc s j ≫ pr s j) ≫ GrBimod.directSumι Z s := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp [Category.assoc]
  rw [this, hs s, Category.id_comp]

end SumRetractGr

/-! ### Lemma 6.8, graded form -/

section Lemma68

variable [IsDomain k]

/-- **Lemma 6.8**, graded retract form: `inflate μ (BS e)` is a retract of `W(R_{μ₀})` with
homogeneous inclusion and projection of opposite degrees. -/
theorem BS_retract_word_graded (hm : m ≤ n + 1) (μ : WeakComp n m) (e : SingExpr m (L μ) ∅) :
    ∃ (W : List (Bool × Fin n))
      (inc : GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (BS k e) ⟶
        wordObj k m W (R0 k hm))
      (pr : wordObj k m W (R0 k hm) ⟶
        GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (BS k e)) (t : ℤ),
      inc.IsHomogeneous t ∧ pr.IsHomogeneous (-t) ∧ inc ≫ pr = 𝟙 _ := by
  obtain ⟨W, t, i, p, hi, hp, hip⟩ := BS_isGradedSummand_word (k := k) hm μ e
  refine ⟨W, (GrBimod.shiftIso _ t).inv ≫ i, p ≫ (GrBimod.shiftIso _ t).hom, -t, ?_, ?_, ?_⟩
  · simpa using (GrBimod.shiftIso_inv_isHomogeneous _ t).comp hi
  · simpa using hp.comp (GrBimod.shiftIso_hom_isHomogeneous _ t)
  · simp [reassoc_of% hip]

/-- **Lemma 6.8** (`gen_lem`), graded form.  Let `m ≤ n + 1`.  Every object `M` of `𝒱_{m,n}` is
a finite sum of retracts of objects `W_j(R_{μ₀})`, by homogeneous maps
`inc j : M ⟶ W_j(R_{μ₀})` of degree `t j` and `pr j : W_j(R_{μ₀}) ⟶ M` of degree `-t j`. -/
theorem PV_sum_retract_word_graded (hm : m ≤ n + 1) {M : AA k n m ⟶ RR k m}
    (hM : PV k n m M) : SumRetractGr k hm M := by
  refine SumRetractGr.of_iso (SumRetractGr.directSum
    (fun μ => GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (GrBimod.piece M μ))
    fun μ => ?_) (GrBimod.pieceIso M) 0 (GrBimod.pieceIso_hom_isHomogeneous M)
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := hM μ
  refine SumRetractGr.of_iso ?_ (inflateMapIso (A := fun ρ : WeakComp n m => Rinv k m (L ρ))
    (i := μ) e) 0 (inflateMap_isHomogeneous he)
  refine SumRetractGr.directSum
    (fun j => GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ ((N j).shift (t j)))
    fun j => ?_
  refine SumRetractGr.of_iso ?_ (inflateMapIso (A := fun ρ : WeakComp n m => Rinv k m (L ρ))
    (i := μ) (GrBimod.shiftIso (N j) (t j))) (t j)
    (inflateMap_isHomogeneous (GrBimod.shiftIso_hom_isHomogeneous _ _))
  obtain ⟨i, p, hi, hp, hip⟩ := (hN j).restrict
    (GrAlg.pi.proj (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ) (GrAlg.Hom.id (RR k m))
  refine SumRetractGr.of_retract ?_ i p 0 hi (by simpa using hp) hip
  obtain ⟨e', he'⟩ := hX j
  rw [← he']
  obtain ⟨W, inc, pr, s, hinc, hpr, h⟩ := BS_retract_word_graded (k := k) hm μ e'
  exact SumRetractGr.of_retract_word inc pr s hinc hpr h

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- The comparison isomorphism `(ofList W)(M) ≅ wordObj W M` has degree `0`. -/
lemma ofListObjIso_hom_isHomogeneous :
    ∀ (W : List (Bool × Fin n)) (M : Vcat k n m), (ofListObjIso τ W M).hom.IsHomogeneous 0
  | [], M => GrAlg.leftUnitor_inv_isHomogeneous M.obj
  | (true, i) :: W, M => by
      simp only [ofListObjIso]
      exact (GrAlg.whiskerLeft_isHomogeneous _ (ofListObjIso_hom_isHomogeneous W M)).comp₀
        (GrAlg.associator_inv_isHomogeneous _ _ _)
  | (false, i) :: W, M => by
      simp only [ofListObjIso]
      exact (GrAlg.whiskerLeft_isHomogeneous _ (ofListObjIso_hom_isHomogeneous W M)).comp₀
        (GrAlg.associator_inv_isHomogeneous _ _ _)

/-- **Lemma 6.8, graded form, for the words of `TwoRep/Words.lean`** (hypothesis `h_gen_gr` of
`Φgr_essSurj`). -/
theorem h_gen_graded (hm : m ≤ n + 1) (M : Vcat k n m) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word (Fin n))
      (inc : ∀ j, M ⟶ ((W j).functor (D τ)).obj (R₀ k hm))
      (pr : ∀ j, ((W j).functor (D τ)).obj (R₀ k hm) ⟶ M) (t : ι → ℤ),
      (∀ j, IsDeg (inc j) (t j)) ∧ (∀ j, IsDeg (pr j) (-t j)) ∧ ∑ j, inc j ≫ pr j = 𝟙 M := by
  obtain ⟨ι, _, W, inc, pr, t, hinc, hpr, hs⟩ := PV_sum_retract_word_graded (k := k) hm M.property
  refine ⟨ι, inferInstance, fun j => ofList (W j),
    fun j => ObjectProperty.homMk (inc j ≫ (ofListObjIso τ (W j) (R₀ k hm)).inv),
    fun j => ObjectProperty.homMk ((ofListObjIso τ (W j) (R₀ k hm)).hom ≫ pr j), t,
    fun j => ?_, fun j => ?_, ?_⟩
  · rw [isDeg_Vcat_iff, ObjectProperty.homMk_hom]
    simpa using (hinc j).comp (GrBimod.Iso.inv_isHomogeneous₀ _
      (ofListObjIso_hom_isHomogeneous τ (W j) (R₀ k hm)))
  · rw [isDeg_Vcat_iff, ObjectProperty.homMk_hom]
    simpa using (ofListObjIso_hom_isHomogeneous τ (W j) (R₀ k hm)).comp (hpr j)
  apply ObjectProperty.hom_ext
  have := Functor.map_sum (PV k n m).ι (fun j =>
    ObjectProperty.homMk (inc j ≫ (ofListObjIso τ (W j) (R₀ k hm)).inv) ≫
      ObjectProperty.homMk ((ofListObjIso τ (W j) (R₀ k hm)).hom ≫ pr j)) Finset.univ
  refine this.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs)
  change (inc j ≫ (ofListObjIso τ (W j) (R₀ k hm)).inv) ≫
    ((ofListObjIso τ (W j) (R₀ k hm)).hom ≫ pr j) = _
  exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))

end Lemma68

/-! ### `𝒱_{μ₀} = 𝓑`, graded -/

/-- If `J = ∅`, `R ⊗ (R ⊗ P) ≅ P` in degree `0`. -/
theorem exists_stepBimod_comp_iso_deg0 {J : Set (Fin (m - 1))} (hJ : J = ∅) {C : GrAlg k}
    (P : Rinv k m J ⟶ C) :
    ∃ e : stepBimod k m J ∅ ≫ (stepBimod k m ∅ J ≫ P) ≅ P, e.hom.IsHomogeneous 0 := by
  subst hJ
  refine ⟨whiskerLeftIso _ (whiskerRightIso (stepBimodSelfIso ∅) P ≪≫ λ_ P) ≪≫
    whiskerRightIso (stepBimodSelfIso ∅) P ≪≫ λ_ P, ?_⟩
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (GrAlg.whiskerLeft_isHomogeneous _
    ((GrAlg.whiskerRight_isHomogeneous (stepBimodSelfIso_hom_isHomogeneous _) P).comp₀
      (GrAlg.leftUnitor_hom_isHomogeneous P))).comp₀
    ((GrAlg.whiskerRight_isHomogeneous (stepBimodSelfIso_hom_isHomogeneous _) P).comp₀
      (GrAlg.leftUnitor_hom_isHomogeneous P))

variable [IsDomain k]
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **`𝒱_{μ₀} = 𝓑`, graded** (hypothesis `h_img_gr` of `Φgr_essSurj`): every object of weight
`μ₀` is isomorphic to `R_{μ₀} ⊗_R B`, `B ∈ 𝓑`, by an isomorphism of degree `0`. -/
theorem h_img_graded (hm : m ≤ n + 1) (M : Vcat k n m) (hM : (D τ).wt (wt₀ hm) M) :
    ∃ (B : Bcat k m) (β : ((Φ τ).obj B).G.obj (R₀ k hm) ≅ M), IsDeg β.hom 0 := by
  let P := piece M.obj (mu0 hm)
  let B : Bcat k m := ⟨stepBimod k m ∅ (L (mu0 hm)) ≫ P, pB_stepBimod_comp (M.property _)⟩
  obtain ⟨e, he⟩ := exists_stepBimod_comp_iso_deg0 (k := k) (L_mu0 hm) P
  refine ⟨B, ObjectProperty.isoMk _
    ((inflateMapIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := mu0 hm) e : _) ≪≫
      (wtZ.isoInflate (μ := mu0 hm) hM).symm), ?_⟩
  change ((inflateMapIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := mu0 hm) e : _) ≪≫
      (wtZ.isoInflate (μ := mu0 hm) hM).symm).hom.IsHomogeneous 0
  have h2 := GrBimod.Iso.inv_isHomogeneous₀ (wtZ.isoInflate (μ := mu0 hm) hM)
    (wtZ.isoInflate_hom_isHomogeneous hM)
  have h1 := inflateMap_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := mu0 hm) he
  intro i x hx
  have h3 := h2 (i + 0) _ (h1 i x hx)
  rw [add_zero] at h3
  exact h3

end Vmn

end CatSW
