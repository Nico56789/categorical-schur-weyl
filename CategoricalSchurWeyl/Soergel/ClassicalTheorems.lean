/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.ClassicalIdent
public import CategoricalSchurWeyl.Soergel.MainTheorems2

/-!
# Theorem A and Theorem 7.2 with the ordinary category of Soergel bimodules as source

Let `k` be a field.  `SoergelCat k m` is the ordinary category of Soergel bimodules
(`Soergel/ClassicalSoergel.lean`, defined without singular expressions); `Bcat k m = ^∅𝓑^∅` is the
category used in the rest of the project.  Both are full subcategories of graded
`(R, R)`-bimodules and `IsSoergel ≤ Pℬ` (`isSoergel_le_Pℬ`), so the inclusion
`soergelToBcat : SoergelCat k m ⥤ Bcat k m` (identity on bimodules and on morphisms) is a fully
faithful monoidal functor.  The functor of Theorem A on the ordinary category is

  `ΦOrd k n m := soergelToBcat ⋙ ΦKL k n m : SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`,

i.e. again `B ↦ (- ⊗_R B, ζ^B)` (`ΦOrd_obj_G_obj`, `ΦOrd_map_nat_app`).

* unconditional: `theoremA_ordinary_fullyFaithful` (all `m`, `n`), `ΦOrd` monoidal;
  same for the graded `ΦgrOrd` (`theorem_7_2_ordinary_fullyFaithful`);
* given `ClassicalRJR k m` (proved in `Soergel/ClassicalRJR.lean`, instantiated in
  `Soergel/ClassicalMain.lean`): `IsSoergel = Pℬ`, the inclusion is an isomorphism of
  categories (`soergelEquivBcatOf`, monoidal, also on degree-`0` parts), and `ΦOrd`, `ΦgrOrd` are
  (monoidal) equivalences for `n ≥ 1`, `1 ≤ m ≤ n + 1` (`theoremA_ordinary_of`, …).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory MonoidalCategory GrBimod HomGrading

universe u

variable {k : Type u} [Field k] {n m : ℕ}

/-! ### The inclusion `SoergelCat ⥤ Bcat` -/

variable (k m) in
/-- The inclusion of the ordinary Soergel category into `𝓑 = ^∅𝓑^∅` (identity on underlying
bimodules and on morphisms). -/
noncomputable abbrev soergelToBcat : SoergelCat k m ⥤ Vmn.Bcat k m :=
  ObjectProperty.ιOfLE isSoergel_le_Pℬ

/-! ### Gradings on `SoergelCat` -/

/-- The grading on morphisms of `SoergelCat`: `IsDeg f d` iff `f` is homogeneous of degree `d`. -/
noncomputable instance instHomGradingSoergelCat {k : Type u} [CommRing k] :
    HomGrading (SoergelCat k m) where
  IsDeg f d := f.hom.IsHomogeneous d
  isDeg_id M := Hom.isHomogeneous_id M.obj
  isDeg_comp hf hg := Hom.IsHomogeneous.comp hf hg
  isDeg_zero d := Hom.isHomogeneous_zero d
  isDeg_add {M N f g d} hf hg := by
    change ((IsSoergel k m).ι.map (f + g)).IsHomogeneous d
    rw [Functor.map_add]
    exact hf.add hg
  isDeg_inv e d h := GrBimod.Iso.inv_isHomogeneous ((IsSoergel k m).ι.mapIso e) h

/-- The grading of `SoergelCat` is compatible with its monoidal structure. -/
instance {k : Type u} [CommRing k] : HomGrading.MonoidalCompat (SoergelCat k m) where
  whiskerLeft X _ _ _ _ hf := GrAlg.whiskerLeft_isHomogeneous X.obj hf
  whiskerRight _ Z _ hf := GrAlg.whiskerRight_isHomogeneous hf Z.obj
  associator X Y Z := GrAlg.associator_hom_isHomogeneous X.obj Y.obj Z.obj
  leftUnitor X := GrAlg.leftUnitor_hom_isHomogeneous X.obj
  rightUnitor X := GrAlg.rightUnitor_hom_isHomogeneous X.obj

/-- The inclusion `SoergelCat^gr ⥤ 𝓑^gr` on degree-`0` parts (identity on bimodules and
morphisms). -/
noncomputable def deg0SoergelToBcat : Deg0 (SoergelCat k m) ⥤ Deg0 (Vmn.Bcat k m) where
  obj B := ⟨(soergelToBcat k m).obj B.obj⟩
  map f := ⟨(soergelToBcat k m).map f.hom, f.property⟩

instance : (deg0SoergelToBcat (k := k) (m := m)).Faithful where
  map_injective {_ _} f g h := by
    ext1
    exact (soergelToBcat k m).map_injective (congrArg (fun x => x.hom) h)

instance : (deg0SoergelToBcat (k := k) (m := m)).Full where
  map_surjective {_ _} g := ⟨⟨ObjectProperty.homMk g.hom.hom, g.property⟩, rfl⟩

/-- `Deg0 SoergelCat ⥤ Deg0 Bcat` is monoidal (all structure maps are identities). -/
noncomputable instance : (deg0SoergelToBcat (k := k) (m := m)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by simp; rfl
      μIso_hom_natural_right := fun _ _ => by simp; rfl
      associativity := fun _ _ _ => by
        erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]; rfl
      left_unitality := fun _ => by erw [MonoidalCategory.id_whiskerRight]; rfl
      right_unitality := fun _ => by erw [MonoidalCategory.whiskerLeft_id]; rfl }

namespace Vmn

/-! ### Theorem A with the ordinary Soergel category as source -/

variable (k n m) in
/-- **The functor of Theorem A on ordinary Soergel bimodules**:
`SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ (- ⊗_R B, ζ^B)`. It is `ΦKL` precomposed with the
inclusion `SoergelCat ⊆ 𝓑` (identity on bimodules and morphisms). -/
noncomputable abbrev ΦOrd : SoergelCat k m ⥤ StrEquivEnd (DKL k n m) :=
  soergelToBcat k m ⋙ ΦKL k n m

/-- `ΦOrd` is literally `ΦKL` on the same bimodule. -/
lemma ΦOrd_obj (B : SoergelCat k m) :
    (ΦOrd k n m).obj B = (ΦKL k n m).obj ⟨B.obj, isSoergel_le_Pℬ _ B.property⟩ := rfl

/-- The underlying endofunctor of `𝒱_{m,n}` of `ΦOrd B` is `M ↦ M ⊗_R B`. -/
lemma ΦOrd_obj_G_obj (B : SoergelCat k m) (M : Vcat k n m) :
    (((ΦOrd k n m).obj B).G.obj M).obj = M.obj ≫ B.obj := rfl

/-- On morphisms, `ΦOrd f` has components `M ⊗_R f`. -/
lemma ΦOrd_map_nat_app {B B' : SoergelCat k m} (f : B ⟶ B') (M : Vcat k n m) :
    (((ΦOrd k n m).map f).nat.app M).hom = M.obj ◁ f.hom := rfl

/-- `ΦOrd` is monoidal (composite of the monoidal inclusion and Proposition 6.4). -/
noncomputable instance ΦOrd_monoidal : (ΦOrd k n m).Monoidal := inferInstance

/-- **Theorem A (Theorem 6.12, `mainThm`), first part, ordinary Soergel bimodules**: for all
`m`, `n`, the functor `SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ - ⊗_R B`, is fully faithful
(and monoidal: `ΦOrd_monoidal`). -/
theorem theoremA_ordinary_fullyFaithful : (ΦOrd k n m).Faithful ∧ (ΦOrd k n m).Full := by
  obtain ⟨h1, h2⟩ := theoremA_fullyFaithful' k n m
  exact ⟨Functor.Faithful.comp _ _, Functor.Full.comp _ _⟩

/-! ### Theorem 7.2 with the ordinary Soergel category as source -/

variable (k n m) in
/-- **The functor of Theorem 7.2 on ordinary Soergel bimodules**:
`SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev`, `B ↦ - ⊗_R B`. -/
noncomputable abbrev ΦgrOrd : Deg0 (SoergelCat k m) ⥤ EndGr (DKL k n m) :=
  deg0SoergelToBcat ⋙ Φgr (τKL k n m)

/-- `ΦgrOrd B` has underlying functor `M ↦ M ⊗_R B`. -/
lemma ΦgrOrd_obj_G_obj (B : Deg0 (SoergelCat k m)) (M : Vcat k n m) :
    ((((ΦgrOrd k n m).obj B).obj.obj).G.obj M).obj = M.obj ≫ B.obj.obj := rfl

/-- `ΦgrOrd` is monoidal. -/
noncomputable instance ΦgrOrd_monoidal : (ΦgrOrd k n m).Monoidal := inferInstance

/-- **Theorem 7.2 (`thm:graded`), first part, ordinary Soergel bimodules**: the graded functor
`SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is fully faithful for all `m`, `n`. -/
theorem theorem_7_2_ordinary_fullyFaithful :
    (ΦgrOrd k n m).Faithful ∧ (ΦgrOrd k n m).Full := by
  obtain ⟨h1, h2⟩ := theorem_7_2_fullyFaithful k n m
  exact ⟨Functor.Faithful.comp _ _, Functor.Full.comp _ _⟩

end Vmn

/-! ### Given `ClassicalRJR`: the two categories coincide -/

section OfRJR

variable (hRJR : ClassicalRJR k m)
include hRJR

/-- The two object properties coincide: `IsSoergel = Pℬ` (`^∅𝓑^∅`). -/
theorem isSoergel_eq_Pℬ_of : IsSoergel k m = Pℬ k m := by
  funext M
  exact propext (isSoergel_iff_isSingSoergel_of hRJR M)

/-- The inverse inclusion `Bcat ⥤ SoergelCat`. -/
noncomputable abbrev bcatToSoergelOf : Vmn.Bcat k m ⥤ SoergelCat k m :=
  ObjectProperty.ιOfLE fun _ h => IsSingSoergel.isSoergel hRJR h

/-- **`SoergelCat k m ≌ Bcat k m`**: an isomorphism of categories (both composites are the
identity), the identity on underlying bimodules and morphisms. -/
noncomputable def soergelEquivBcatOf : SoergelCat k m ≌ Vmn.Bcat k m where
  functor := soergelToBcat k m
  inverse := bcatToSoergelOf hRJR
  unitIso := Iso.refl _
  counitIso := Iso.refl _

lemma soergelEquivBcatOf_functor : (soergelEquivBcatOf hRJR).functor = soergelToBcat k m := rfl

/-- The composites are *equal* to the identity functors (isomorphism of categories). -/
lemma soergelToBcat_comp_bcatToSoergelOf :
    soergelToBcat k m ⋙ bcatToSoergelOf hRJR = 𝟭 _ := rfl

lemma bcatToSoergelOf_comp_soergelToBcat :
    bcatToSoergelOf hRJR ⋙ soergelToBcat k m = 𝟭 _ := rfl

noncomputable instance : (soergelEquivBcatOf hRJR).functor.Monoidal :=
  inferInstanceAs (soergelToBcat k m).Monoidal

noncomputable instance : (soergelEquivBcatOf hRJR).inverse.Monoidal :=
  inferInstanceAs (bcatToSoergelOf hRJR).Monoidal

/-- The equivalence `SoergelCat ≌ Bcat` is monoidal. -/
instance soergelEquivBcatOf_isMonoidal : (soergelEquivBcatOf hRJR).IsMonoidal where
  leftAdjoint_ε := by ext; rfl
  leftAdjoint_μ X Y := by
    ext1
    simp [Equivalence.toAdjunction, soergelEquivBcatOf]
    rfl

/-- The inverse on degree-`0` parts. -/
noncomputable def deg0BcatToSoergelOf : Deg0 (Vmn.Bcat k m) ⥤ Deg0 (SoergelCat k m) where
  obj B := ⟨(bcatToSoergelOf hRJR).obj B.obj⟩
  map f := ⟨(bcatToSoergelOf hRJR).map f.hom, f.property⟩

/-- **`SoergelCat^gr ≌ 𝓑^gr`** (degree-`0` morphisms): an isomorphism of categories. -/
noncomputable def deg0SoergelEquivBcatOf : Deg0 (SoergelCat k m) ≌ Deg0 (Vmn.Bcat k m) where
  functor := deg0SoergelToBcat
  inverse := deg0BcatToSoergelOf hRJR
  unitIso := Iso.refl _
  counitIso := Iso.refl _

noncomputable instance : (deg0BcatToSoergelOf hRJR).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by simp; rfl
      μIso_hom_natural_right := fun _ _ => by simp; rfl
      associativity := fun _ _ _ => by
        erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]; rfl
      left_unitality := fun _ => by erw [MonoidalCategory.id_whiskerRight]; rfl
      right_unitality := fun _ => by erw [MonoidalCategory.whiskerLeft_id]; rfl }

noncomputable instance : (deg0SoergelEquivBcatOf hRJR).functor.Monoidal :=
  inferInstanceAs (deg0SoergelToBcat (k := k) (m := m)).Monoidal

noncomputable instance : (deg0SoergelEquivBcatOf hRJR).inverse.Monoidal :=
  inferInstanceAs (deg0BcatToSoergelOf hRJR).Monoidal

/-- The equivalence `SoergelCat^gr ≌ 𝓑^gr` is monoidal. -/
instance deg0SoergelEquivBcatOf_isMonoidal : (deg0SoergelEquivBcatOf hRJR).IsMonoidal where
  leftAdjoint_ε := by ext1; ext1; rfl
  leftAdjoint_μ X Y := by
    ext1; ext1
    simp [Equivalence.toAdjunction, deg0SoergelEquivBcatOf]
    erw [MonoidalCategory.id_tensorHom_id]
    rfl

namespace Vmn

variable {hRJR}

/-- **Theorem A (Theorem 6.12, `mainThm`), ordinary Soergel bimodules** (given `ClassicalRJR`):
if `n ≥ 1` and `1 ≤ m ≤ n + 1`, the functor `SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`,
`B ↦ - ⊗_R B`, is an equivalence of categories. -/
theorem theoremA_ordinary_of (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦOrd k n m).IsEquivalence := by
  have := theoremA (k := k) hm hmn hn
  have : (soergelToBcat k m).IsEquivalence := (soergelEquivBcatOf hRJR).isEquivalence_functor
  exact Functor.isEquivalence_trans _ _

/-- **Theorem 7.2 (`thm:graded`), ordinary Soergel bimodules** (given `ClassicalRJR`): if
`n ≥ 1` and `1 ≤ m ≤ n + 1`, the graded functor `SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is an
equivalence of categories. -/
theorem theorem_7_2_ordinary_of (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦgrOrd k n m).IsEquivalence := by
  have := theorem_7_2 (k := k) hm hmn hn
  have : (deg0SoergelToBcat (k := k) (m := m)).IsEquivalence :=
    (deg0SoergelEquivBcatOf hRJR).isEquivalence_functor
  exact Functor.isEquivalence_trans _ _

variable (hRJR) in
/-- **Theorem A, ordinary Soergel bimodules, as a monoidal equivalence** (given `ClassicalRJR`):
`SoergelCat k m ≌ End_𝒜(𝒱_{m,n})^rev` for `n ≥ 1`, `1 ≤ m ≤ n + 1`; its functor is `ΦOrd`. -/
noncomputable abbrev theoremAOrdinaryEquivalenceOf (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    SoergelCat k m ≌ StrEquivEnd (DKL k n m) :=
  (soergelEquivBcatOf hRJR).trans (theoremAEquivalence hm hmn hn)

lemma theoremAOrdinaryEquivalenceOf_functor (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAOrdinaryEquivalenceOf hRJR hm hmn hn).functor = ΦOrd k n m := rfl

/-- The equivalence `theoremAOrdinaryEquivalenceOf` is monoidal. -/
theorem theoremA_ordinary_monoidal_of (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAOrdinaryEquivalenceOf hRJR hm hmn hn).IsMonoidal := by
  have := theoremA_monoidal (k := k) hm hmn hn
  infer_instance

variable (hRJR) in
/-- **Theorem 7.2, ordinary Soergel bimodules, as a monoidal equivalence** (given
`ClassicalRJR`): `SoergelCat^gr ≌ End^gr_𝒜(𝒱_{m,n})^rev`; its functor is `ΦgrOrd`. -/
noncomputable abbrev theorem_7_2_ordinaryEquivalenceOf (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) : Deg0 (SoergelCat k m) ≌ EndGr (DKL k n m) :=
  (deg0SoergelEquivBcatOf hRJR).trans (theorem_7_2_equivalence hm hmn hn)

lemma theorem_7_2_ordinaryEquivalenceOf_functor (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_ordinaryEquivalenceOf hRJR hm hmn hn).functor = ΦgrOrd k n m := rfl

/-- The equivalence `theorem_7_2_ordinaryEquivalenceOf` is monoidal. -/
theorem theorem_7_2_ordinary_monoidal_of (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_ordinaryEquivalenceOf hRJR hm hmn hn).IsMonoidal := by
  have := theorem_7_2_monoidal (k := k) hm hmn hn
  infer_instance

end Vmn

end OfRJR

end CatSW
