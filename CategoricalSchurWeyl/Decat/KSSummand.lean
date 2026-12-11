/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.KSRings
public import CategoricalSchurWeyl.Decat.KSImage
public import CategoricalSchurWeyl.KrullSchmidt.Existence

/-!
# Singular Soergel bimodules are closed under graded direct summands (`k` a field)

The class `IsSingSoergel` (finite direct sums of shifts of graded summands of Bott–Samelson
bimodules, `GrBimod.AddShiftSummandClosure`) is, by definition, only closed under summands of
*single* Bott–Samelson bimodules.  The paper's categories `^J𝓑^K` are "closed under direct
summands"; we prove that the definition of the project has this property when `k` is a field,
by a Krull–Schmidt argument:

* the category `Kar k m J K` of graded summands of singular Soergel bimodules (with degree-`0`
  morphisms) is `k`-linear, Hom-finite (`Kar.finiteDimensional_hom`) and idempotent complete
  (`Kar.isIdempotentComplete`), hence Krull–Schmidt;
* an indecomposable summand `L` of `M ≅ ⨁_j N_j{t_j}` (`N_j` a summand of a Bott–Samelson
  bimodule) is a retract of some `N_j{t_j}` (`nonempty_retract_of_bicone`), hence singular
  Soergel;
* **`IsSingSoergel.of_isGradedSummand'`**: graded summands of singular Soergel bimodules are
  singular Soergel.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits GrBimod KrullSchmidt

universe u

variable (k : Type u) [Field k] (m : ℕ) (J K : Set (Fin (m - 1)))

/-- Graded summands of singular Soergel bimodules, as a property of objects of the degree-zero
category of graded bimodules. -/
def KarP : ObjectProperty (GrBimod₀ (Rinv k m J) (Rinv k m K)) :=
  fun N => ∃ M : Rinv k m J ⟶ Rinv k m K, IsSingSoergel k m J K M ∧ IsGradedSummand N.obj M

/-- The category of graded summands of singular Soergel bimodules, with degree-`0` maps. -/
abbrev Kar := (KarP k m J K).FullSubcategory

namespace Kar

variable {k m J K}

/-- A morphism of `Kar` from a degree-`0` morphism of graded bimodules. -/
noncomputable def homMk {X Y : Kar k m J K} (f : X.obj.obj ⟶ Y.obj.obj) (hf : f.IsHomogeneous 0) : X ⟶ Y :=
  ObjectProperty.homMk (GrBimod₀.homMk (M := X.obj.obj) (N := Y.obj.obj) f hf)

@[simp] lemma homMk_hom_hom {X Y : Kar k m J K} (f : X.obj.obj ⟶ Y.obj.obj)
    (hf : f.IsHomogeneous 0) : (homMk f hf).hom.hom = f := rfl

lemma hom_ext {X Y : Kar k m J K} {f g : X ⟶ Y} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (GrBimod₀.hom_ext h)

@[simp] lemma comp_hom_hom {X Y Z : Kar k m J K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

@[simp] lemma id_hom_hom (X : Kar k m J K) : (𝟙 X : X ⟶ X).hom.hom = 𝟙 X.obj.obj := rfl

@[simp] lemma zero_hom_hom {X Y : Kar k m J K} : (0 : X ⟶ Y).hom.hom = 0 := rfl

@[simp] lemma sum_hom_hom {X Y : Kar k m J K} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom.hom = ∑ i ∈ s, (f i).hom.hom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

lemma rightFG (X : Kar k m J K) : RightFG X.obj.obj := by
  obtain ⟨M, hM, h⟩ := X.property
  exact hM.rightFG.of_isGradedSummand h

instance finiteDimensional_hom (X Y : Kar k m J K) : FiniteDimensional k (X ⟶ Y) :=
  RightFG.finiteDimensional_of_injective (Rinv.finiteDimensional_deg k m K) X.rightFG Y.rightFG
    { toFun := fun f => f.hom.hom.toLin
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ _ h => hom_ext (GrBimod.hom_ext h))
    (fun f => f.hom.hom.isBimodMap) (fun f => f.hom.isHomogeneous)

instance isIdempotentComplete : IsIdempotentComplete (Kar k m J K) := by
  refine ⟨fun X p hp => ?_⟩
  have hp' : p.hom.hom ≫ p.hom.hom = p.hom.hom := congrArg (fun f => f.hom.hom) hp
  obtain ⟨I, i, q, hi, hq, hiq, hqi⟩ :=
    exists_split_idempotent p.hom.hom p.hom.isHomogeneous hp'
  obtain ⟨M, hM, hX⟩ := X.property
  let Y : Kar k m J K := ⟨GrBimod₀.of I, M, hM, IsGradedSummand.trans ⟨i, q, hi, hq, hiq⟩ hX⟩
  exact ⟨Y, homMk (X := Y) (Y := X) i hi, homMk (X := X) (Y := Y) q hq,
    hom_ext hiq, hom_ext hqi⟩

instance isKrullSchmidt : IsKrullSchmidt (Kar k m J K) := KrullSchmidt.isKrullSchmidt k

/-- An object of `Kar` given by a singular Soergel bimodule. -/
noncomputable def ofSing (M : Rinv k m J ⟶ Rinv k m K) (hM : IsSingSoergel k m J K M) : Kar k m J K :=
  ⟨GrBimod₀.of M, M, hM, IsGradedSummand.refl M⟩

/-- A retract in `Kar` is a graded summand. -/
lemma isGradedSummand_of_retract {X Y : Kar k m J K} (r : Retract X Y) :
    IsGradedSummand X.obj.obj Y.obj.obj :=
  ⟨r.i.hom.hom, r.r.hom.hom, r.i.hom.isHomogeneous, r.r.hom.isHomogeneous,
    congrArg (fun f => f.hom.hom) r.retract⟩

end Kar

variable {k m J K}

/-- The bicone in `Kar` given by a degree-`0` isomorphism `M ≅ ⨁_j F_j`. -/
noncomputable def karBicone {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → Kar k m J K)
    (P : Kar k m J K) (e : P.obj.obj ≅ GrBimod.directSum (fun j => (F j).obj.obj))
    (he : e.hom.IsHomogeneous 0) : Bicone F where
  pt := P
  π j := Kar.homMk (X := P) (Y := F j) (e.hom ≫ directSumπ (fun j => (F j).obj.obj) j)
    (he.comp₀ (directSumπ_isHomogeneous _ j))
  ι j := Kar.homMk (X := F j) (Y := P) (directSumι (fun j => (F j).obj.obj) j ≫ e.inv)
    ((directSumι_isHomogeneous _ j).comp₀ (Iso.inv_isHomogeneous₀ e he))
  ι_π j j' := by
    by_cases h : j = j'
    · subst h
      simp only [↓reduceDIte]
      apply Kar.hom_ext
      change (directSumι (fun j => (F j).obj.obj) j ≫ e.inv) ≫
        (e.hom ≫ directSumπ (fun j => (F j).obj.obj) j) = 𝟙 _
      simp
    · simp only [h, ↓reduceDIte]
      apply Kar.hom_ext
      change (directSumι (fun j => (F j).obj.obj) j ≫ e.inv) ≫
        (e.hom ≫ directSumπ (fun j => (F j).obj.obj) j') = 0
      simp [directSum_ι_π_ne _ h]

lemma karBicone_total {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → Kar k m J K)
    (P : Kar k m J K) (e : P.obj.obj ≅ GrBimod.directSum (fun j => (F j).obj.obj))
    (he : e.hom.IsHomogeneous 0) :
    ∑ j, (karBicone F P e he).π j ≫ (karBicone F P e he).ι j = 𝟙 _ := by
  apply Kar.hom_ext
  rw [Kar.sum_hom_hom]
  change ∑ j, (e.hom ≫ directSumπ (fun j => (F j).obj.obj) j) ≫
    (directSumι (fun j => (F j).obj.obj) j ≫ e.inv) = 𝟙 P.obj.obj
  have : ∑ j, (e.hom ≫ directSumπ (fun j => (F j).obj.obj) j) ≫
      (directSumι (fun j => (F j).obj.obj) j ≫ e.inv) =
      e.hom ≫ (∑ j, directSumπ (fun j => (F j).obj.obj) j ≫
        directSumι (fun j => (F j).obj.obj) j) ≫ e.inv := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [this, directSum_total]
  simp

variable (k m J K) in
/-- An object of `Kar` with local endomorphism ring is a singular Soergel bimodule. -/
lemma isSingSoergel_of_isLocalRing (L : Kar k m J K) [IsLocalRing (End L)] :
    IsSingSoergel k m J K L.obj.obj := by
  classical
  obtain ⟨M, hM, hLM⟩ := L.property
  obtain ⟨κ, _, _, Xs, Ns, t, eM, hX, hN, heM⟩ := hM
  have hNs : ∀ j, IsSingSoergel k m J K ((Ns j).shift (t j)) := fun j => by
    obtain ⟨ej, hej⟩ := hX j
    exact (IsSingSoergel.of_isGradedSummand ej (hej ▸ hN j)).shift _
  let F : κ → Kar k m J K := fun j => Kar.ofSing _ (hNs j)
  let P : Kar k m J K := Kar.ofSing M ⟨κ, inferInstance, inferInstance, Xs, Ns, t, eM, hX, hN, heM⟩
  let c := karBicone F P eM heM
  -- `L` is a retract of `P`
  obtain ⟨i, p, hi, hp, hip⟩ := hLM
  let r : Retract L c.pt := ⟨Kar.homMk (Y := P) i hi, Kar.homMk (X := P) p hp,
    Kar.hom_ext hip⟩
  obtain ⟨j, ⟨r'⟩⟩ := nonempty_retract_of_bicone c (karBicone_total F P eM heM) r
  have hsum : IsGradedSummand L.obj.obj ((Ns j).shift (t j)) := Kar.isGradedSummand_of_retract r'
  -- unshift
  have hsum' := hsum.shift (-t j)
  let e₁ : ((Ns j).shift (t j)).shift (-t j) ≅ Ns j :=
    ((Ns j).shift (t j)).shiftIso (-t j) ≪≫ (Ns j).shiftIso (t j)
  have he₁ : e₁.hom.IsHomogeneous 0 := by
    have := (((Ns j).shift (t j)).shiftIso_hom_isHomogeneous (-t j)).comp
      ((Ns j).shiftIso_hom_isHomogeneous (t j))
    rwa [neg_add_cancel] at this
  obtain ⟨ej, hej⟩ := hX j
  have hL' : IsSingSoergel k m J K (L.obj.obj.shift (-t j)) :=
    IsSingSoergel.of_isGradedSummand ej (((hsum'.iso_right e₁ he₁).trans (hN j)).trans
      (by rw [hej]; exact IsGradedSummand.refl _))
  let e₂ : L.obj.obj ≅ (L.obj.obj.shift (-t j)).shift (t j) :=
    (((L.obj.obj.shift (-t j)).shiftIso (t j)) ≪≫ L.obj.obj.shiftIso (-t j)).symm
  have he₂ : e₂.hom.IsHomogeneous 0 := by
    have := ((L.obj.obj.shift (-t j)).shiftIso_hom_isHomogeneous (t j)).comp
      (L.obj.obj.shiftIso_hom_isHomogeneous (-t j))
    rw [add_neg_cancel] at this
    exact Iso.inv_isHomogeneous₀ _ this
  exact (hL'.shift (t j)).of_iso e₂ he₂

/-- **Graded summands of singular Soergel bimodules are singular Soergel bimodules** (`k` a
field). -/
theorem IsSingSoergel.of_isGradedSummand' {N M : Rinv k m J ⟶ Rinv k m K}
    (hM : IsSingSoergel k m J K M) (h : IsGradedSummand N M) : IsSingSoergel k m J K N := by
  classical
  let X : Kar k m J K := ⟨GrBimod₀.of N, M, hM, h⟩
  obtain ⟨ι, _, L, c, hL, ⟨hc⟩, ⟨e⟩⟩ := IsKrullSchmidt.hasLocalDecomposition X
  have hLs : ∀ a, IsSingSoergel k m J K (L a).obj.obj := fun a => by
    have := hL a
    exact isSingSoergel_of_isLocalRing k m J K (L a)
  have htot := IsBilimit.total hc
  -- `N ≅ ⨁_a L_a`
  let φ : X.obj.obj ⟶ GrBimod.directSum (fun a => (L a).obj.obj) :=
    e.inv.hom.hom ≫ ∑ a, (c.π a).hom.hom ≫ directSumι (fun a => (L a).obj.obj) a
  let ψ : GrBimod.directSum (fun a => (L a).obj.obj) ⟶ X.obj.obj :=
    (∑ a, directSumπ (fun a => (L a).obj.obj) a ≫ (c.ι a).hom.hom) ≫ e.hom.hom.hom
  have hcπι : ∀ a, (c.ι a).hom.hom ≫ (c.π a).hom.hom = 𝟙 _ := fun a =>
    congrArg (fun f => f.hom.hom) (bicone_ι_π_self c a)
  have hcπι' : ∀ a b, a ≠ b → (c.ι a).hom.hom ≫ (c.π b).hom.hom = 0 := fun a b hab =>
    congrArg (fun f => f.hom.hom) (bicone_ι_π_ne c hab)
  have htot' : ∑ a, (c.π a).hom.hom ≫ (c.ι a).hom.hom = 𝟙 _ := by
    have := congrArg (fun f => f.hom.hom) htot
    simpa using this
  let F' : ι → GrBimod (Rinv k m J) (Rinv k m K) := fun a => (L a).obj.obj
  have hmid : (∑ a, (c.π a).hom.hom ≫ directSumι F' a) ≫
      (∑ b, directSumπ F' b ≫ (c.ι b).hom.hom) = ∑ a, (c.π a).hom.hom ≫ (c.ι a).hom.hom := by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · simp only [Category.assoc, reassoc_of% (directSum_ι_π_self F' a)]
    · intro b _ hb
      simp only [Category.assoc, reassoc_of% (directSum_ι_π_ne F' (Ne.symm hb)), zero_comp,
        comp_zero]
    · simp
  have hmid2 : (∑ b, directSumπ F' b ≫ (c.ι b).hom.hom) ≫
      (∑ a, (c.π a).hom.hom ≫ directSumι F' a) = ∑ a, directSumπ F' a ≫ directSumι F' a := by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · simp only [Category.assoc, reassoc_of% (hcπι a)]
    · intro b _ hb
      simp only [Category.assoc, reassoc_of% (hcπι' a b (Ne.symm hb)), zero_comp, comp_zero]
    · simp
  have hφψ : φ ≫ ψ = 𝟙 X.obj.obj := by
    change (e.inv.hom.hom ≫ (∑ a, (c.π a).hom.hom ≫ directSumι F' a)) ≫
      ((∑ b, directSumπ F' b ≫ (c.ι b).hom.hom) ≫ e.hom.hom.hom) = _
    rw [Category.assoc, ← Category.assoc (∑ a, (c.π a).hom.hom ≫ directSumι F' a), hmid, htot',
      Category.id_comp]
    exact congrArg (fun f => f.hom.hom) e.inv_hom_id
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    change ((∑ b, directSumπ F' b ≫ (c.ι b).hom.hom) ≫ e.hom.hom.hom) ≫
      (e.inv.hom.hom ≫ (∑ a, (c.π a).hom.hom ≫ directSumι F' a)) = _
    have h1 : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congrArg (fun f => f.hom.hom) e.hom_inv_id
    rw [Category.assoc, reassoc_of% h1, hmid2]
    exact directSum_total _
  let eN : X.obj.obj ≅ GrBimod.directSum (fun a => (L a).obj.obj) := ⟨φ, ψ, hφψ, hψφ⟩
  have heN : eN.hom.IsHomogeneous 0 := by
    refine e.inv.hom.isHomogeneous.comp₀ ?_
    refine Hom.isHomogeneous_sum _ fun a _ => ?_
    exact (c.π a).hom.isHomogeneous.comp₀ (directSumι_isHomogeneous _ a)
  exact (IsSingSoergel.directSum hLs).of_iso eN heN

end CatSW
