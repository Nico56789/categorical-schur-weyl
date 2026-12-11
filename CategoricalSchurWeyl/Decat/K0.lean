/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option

/-!
# The split Grothendieck group of a preadditive category (paper, Section 7)

For a preadditive category `C`, the *split Grothendieck group* `K0 C` is the free abelian group
on the objects of `C` modulo the relations

* `[X] = [Y]` whenever `X ≅ Y`;
* `[P] = [X] + [Y]` whenever `P` is a biproduct of `X` and `Y`, i.e. for every bilimit binary
  bicone `X → P → Y` (equivalently, when `C` has binary biproducts, `[X ⊞ Y] = [X] + [Y]`).

This is the standard definition (`K_0^{split}`); no existence of biproducts is assumed in the
definition itself.  In the paper (Section 7.1) brackets denote `K_0^{split}` of the category with
only the degree-zero morphisms; that specialization is in `Decat/Graded.lean`.

## Main declarations

* `K0 C`, `K0.mk X` (written `[X]` in the paper), `K0.mk_eq_of_iso`, `K0.mk_pt_of_isBilimit`,
  `K0.mk_biprod`, `K0.mk_of_isZero`, `K0.mk_biproduct` (finite direct sums);
* `K0.induction_on`, `K0.exists_eq_mk_sub_mk` (every class is `[X] - [Y]` when `C` is additive);
* `K0.lift` (universal property: additive invariants), `K0.lift_mk`, `K0.lift_unique`,
  `K0.hom_ext`; `K0.lift'` (additivity checked on bicones with `fst ≫ inl + snd ≫ inr = 𝟙`);
* `K0.map F` for an additive functor `F`, `K0.map_mk`, `K0.map_id`, `K0.map_comp`,
  `K0.map_congr` (naturally isomorphic functors induce the same map), `K0.map_eq_of_iso_obj`,
  `K0.map_bijective_of_isEquivalence`;
* `K0.mk_biproduct`, `K0.mk_pt_of_bicone_isBilimit` (finite direct sums).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits ZeroObject

universe w v u v' u' v'' u''

section Defs

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The defining relations of the split Grothendieck group, as elements of the free abelian group
on the objects: `[X] - [Y]` for `X ≅ Y`, and `[P] - [X] - [Y]` for every bilimit binary bicone
`X → P → Y`. -/
def K0Rel : Set (FreeAbelianGroup C) :=
  {r | (∃ (X Y : C) (_ : X ≅ Y), r = FreeAbelianGroup.of X - FreeAbelianGroup.of Y) ∨
    (∃ (X Y : C) (c : BinaryBicone X Y), Nonempty c.IsBilimit ∧
      r = FreeAbelianGroup.of c.pt - FreeAbelianGroup.of X - FreeAbelianGroup.of Y)}

/-- The **split Grothendieck group** `K_0^{split}(C)` of a preadditive category: the free abelian
group on the objects of `C` modulo `[X] = [Y]` for `X ≅ Y` and `[P] = [X] + [Y]` for every
biproduct diagram `X → P → Y`. -/
def K0 : Type u := FreeAbelianGroup C ⧸ AddSubgroup.closure (K0Rel C)

instance : AddCommGroup (K0 C) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup C ⧸ AddSubgroup.closure (K0Rel C)))

/-- The quotient map from the free abelian group on the objects. -/
def K0.π : FreeAbelianGroup C →+ K0 C := QuotientAddGroup.mk' _

lemma K0.π_surjective : Function.Surjective (K0.π C) := QuotientAddGroup.mk'_surjective _

end Defs

namespace K0

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The class `[X] ∈ K0 C` of an object. -/
def mk (X : C) : K0 C := K0.π C (FreeAbelianGroup.of X)

lemma π_of (X : C) : K0.π C (FreeAbelianGroup.of X) = mk X := rfl

lemma π_eq_zero_of_mem {r : FreeAbelianGroup C} (hr : r ∈ K0Rel C) : K0.π C r = 0 :=
  (QuotientAddGroup.eq_zero_iff r).2 (AddSubgroup.subset_closure hr)

/-- Isomorphic objects have the same class. -/
lemma mk_eq_of_iso {X Y : C} (e : X ≅ Y) : mk X = mk Y := by
  have h := π_eq_zero_of_mem (C := C) (Or.inl ⟨X, Y, e, rfl⟩)
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- The class of a biproduct: for every bilimit binary bicone `X → P → Y`, `[P] = [X] + [Y]`. -/
lemma mk_pt_of_isBilimit {X Y : C} (c : BinaryBicone X Y) (hc : c.IsBilimit) :
    mk c.pt = mk X + mk Y := by
  have h := π_eq_zero_of_mem (C := C) (Or.inr ⟨X, Y, c, ⟨hc⟩, rfl⟩)
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- A binary bicone whose "total" identity `fst ≫ inl + snd ≫ inr = 𝟙` holds is a biproduct
diagram, hence `[P] = [X] + [Y]`. -/
lemma mk_pt_of_total {X Y : C} (c : BinaryBicone X Y)
    (total : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) : mk c.pt = mk X + mk Y :=
  mk_pt_of_isBilimit c (isBinaryBilimitOfTotal c total)

/-- `[X ⊞ Y] = [X] + [Y]`. -/
lemma mk_biprod (X Y : C) [HasBinaryBiproduct X Y] : mk (X ⊞ Y) = mk X + mk Y :=
  mk_pt_of_isBilimit _ (BinaryBiproduct.isBilimit X Y)

/-- The bicone `Z → Z → Z` with all maps zero, for a zero object `Z`. -/
def zeroBicone {Z : C} (hZ : IsZero Z) : BinaryBicone Z Z where
  pt := Z
  fst := 0
  snd := 0
  inl := 0
  inr := 0
  inl_fst := hZ.eq_of_src _ _
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := hZ.eq_of_src _ _

/-- Zero objects have class `0`. -/
lemma mk_of_isZero {Z : C} (hZ : IsZero Z) : mk Z = 0 := by
  have h := mk_pt_of_total (zeroBicone hZ) (hZ.eq_of_src (X := Z) _ _)
  change mk Z = mk Z + mk Z at h
  simpa using h

@[simp] lemma mk_zero [HasZeroObject C] : mk (0 : C) = 0 := mk_of_isZero (isZero_zero C)

/-- Induction principle: a property of classes holding for `0`, for all `[X]`, and stable under
negation and addition holds everywhere. -/
@[elab_as_elim]
lemma induction_on {p : K0 C → Prop} (x : K0 C) (zero : p 0) (mk : ∀ X, p (mk X))
    (neg : ∀ x, p x → p (-x)) (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨r, rfl⟩ := π_surjective C x
  induction r using FreeAbelianGroup.induction_on with
  | zero => simpa using zero
  | of X => exact mk X
  | neg X h => simpa using neg _ h
  | add r s hr hs => simpa using add _ _ hr hs

/-- In an additive category every class is a difference `[X] - [Y]`. -/
lemma exists_eq_mk_sub_mk [HasZeroObject C] [HasBinaryBiproducts C] (x : K0 C) :
    ∃ X Y : C, x = mk X - mk Y := by
  induction x using induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | mk X => exact ⟨X, 0, by simp⟩
  | neg x h =>
    obtain ⟨X, Y, rfl⟩ := h
    exact ⟨Y, X, by abel⟩
  | add x y hx hy =>
    obtain ⟨X, Y, rfl⟩ := hx
    obtain ⟨X', Y', rfl⟩ := hy
    exact ⟨X ⊞ X', Y ⊞ Y', by rw [mk_biprod, mk_biprod]; abel⟩

/-- Two additive maps out of `K0 C` agreeing on all classes `[X]` are equal. -/
@[ext]
lemma hom_ext {A : Type*} [AddCommGroup A] {f g : K0 C →+ A} (h : ∀ X : C, f (mk X) = g (mk X)) :
    f = g := by
  ext x
  induction x using induction_on with
  | zero => simp
  | mk X => exact h X
  | neg x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]

/-! ### Universal property -/

section Lift

variable {A : Type w} [AddCommGroup A]

/-- **Universal property** of the split Grothendieck group: an *additive invariant* `f` (a function
on objects constant on isomorphism classes and additive on biproduct diagrams) factors uniquely
through `K0 C`. -/
def lift (f : C → A) (hiso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (hbil : ∀ {X Y : C} (c : BinaryBicone X Y), c.IsBilimit → f c.pt = f X + f Y) :
    K0 C →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [AddSubgroup.closure_le]
    rintro r (⟨X, Y, e, rfl⟩ | ⟨X, Y, c, ⟨hc⟩, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hiso e]
    · simp [AddMonoidHom.mem_ker, hbil c hc])

@[simp] lemma lift_mk (f : C → A) (hiso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (hbil : ∀ {X Y : C} (c : BinaryBicone X Y), c.IsBilimit → f c.pt = f X + f Y) (X : C) :
    lift f hiso hbil (mk X) = f X := by
  change QuotientAddGroup.lift _ _ _ (QuotientAddGroup.mk (FreeAbelianGroup.of X)) = _
  rw [QuotientAddGroup.lift_mk]
  exact FreeAbelianGroup.lift_apply_of f X

/-- Uniqueness in the universal property. -/
lemma lift_unique (f : C → A) (hiso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (hbil : ∀ {X Y : C} (c : BinaryBicone X Y), c.IsBilimit → f c.pt = f X + f Y)
    (g : K0 C →+ A) (hg : ∀ X, g (mk X) = f X) : g = lift f hiso hbil :=
  hom_ext fun X => by rw [hg, lift_mk]

/-- A variant of `lift` for preadditive categories: additivity needs only to be checked on
bicones satisfying the "total" identity (which characterizes bilimit bicones). -/
def lift' (f : C → A) (hiso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (htot : ∀ {X Y : C} (c : BinaryBicone X Y), c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt →
      f c.pt = f X + f Y) : K0 C →+ A :=
  lift f hiso fun c hc => htot c (IsBilimit.binary_total hc)

@[simp] lemma lift'_mk (f : C → A) (hiso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (htot : ∀ {X Y : C} (c : BinaryBicone X Y), c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt →
      f c.pt = f X + f Y) (X : C) : lift' f hiso htot (mk X) = f X :=
  lift_mk f hiso (fun c hc => htot c (IsBilimit.binary_total hc)) X

end Lift

/-! ### Functoriality -/

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D]
  {E : Type u''} [Category.{v''} E] [Preadditive E]

/-- An additive functor maps bilimit binary bicones to bilimit binary bicones. -/
lemma mk_map_pt_of_isBilimit (F : C ⥤ D) [F.Additive] {X Y : C} (c : BinaryBicone X Y)
    (hc : c.IsBilimit) : mk (F.obj c.pt) = mk (F.obj X) + mk (F.obj Y) :=
  mk_pt_of_total (F.mapBinaryBicone c) (by
    simp only [Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_inl,
      Functor.mapBinaryBicone_snd, Functor.mapBinaryBicone_inr]
    have h := congrArg (fun f => F.map f) (IsBilimit.binary_total hc)
    simp only [F.map_add, F.map_comp, F.map_id] at h
    exact h)

/-- The map `K0 C → K0 D` induced by an additive functor: `[X] ↦ [F X]`. -/
def map (F : C ⥤ D) [F.Additive] : K0 C →+ K0 D :=
  lift (fun X => mk (F.obj X)) (fun e => mk_eq_of_iso (F.mapIso e))
    (fun c hc => mk_map_pt_of_isBilimit F c hc)

@[simp] lemma map_mk (F : C ⥤ D) [F.Additive] (X : C) : map F (mk X) = mk (F.obj X) :=
  lift_mk (fun X => mk (F.obj X)) (fun e => mk_eq_of_iso (F.mapIso e))
    (fun c hc => mk_map_pt_of_isBilimit F c hc) X

@[simp] lemma map_id : map (𝟭 C) = AddMonoidHom.id (K0 C) :=
  hom_ext fun X => by simp

lemma map_comp (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    map (F ⋙ G) = (map G).comp (map F) :=
  hom_ext fun X => by simp

/-- Naturally isomorphic additive functors induce the same map on split Grothendieck groups. -/
lemma map_congr {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) : map F = map G :=
  hom_ext fun X => by simp [mk_eq_of_iso (e.app X)]

/-- Objectwise version of `map_congr`: it suffices that `F X ≅ G X` for all `X`. -/
lemma map_eq_of_iso_obj {F G : C ⥤ D} [F.Additive] [G.Additive] (e : ∀ X, F.obj X ≅ G.obj X) :
    map F = map G :=
  hom_ext fun X => by simp [mk_eq_of_iso (e X)]

/-- An additive equivalence induces an isomorphism of split Grothendieck groups. -/
lemma map_bijective_of_isEquivalence (F : C ⥤ D) [F.Additive] [F.IsEquivalence] :
    Function.Bijective (map F) := by
  let e := F.asEquivalence
  have : e.functor.Additive := inferInstanceAs F.Additive
  have : e.inverse.Additive := Equivalence.inverse_additive e
  refine Function.bijective_iff_has_inverse.2 ⟨map e.inverse, fun x => ?_, fun y => ?_⟩
  · have h : (map e.inverse).comp (map F) = AddMonoidHom.id _ := by
      rw [← map_comp]
      exact (map_congr (C := C) (F := F ⋙ e.inverse) e.unitIso.symm).trans map_id
    exact congrArg (fun f => f x) h
  · have h : (map F).comp (map e.inverse) = AddMonoidHom.id _ := by
      rw [← map_comp]
      exact (map_congr (C := D) (F := e.inverse ⋙ F) e.counitIso).trans map_id
    exact congrArg (fun f => f y) h

end Map

/-! ### Finite direct sums -/

section Finite

/-- The binary bicone `F none → ⨁ F → ⨁ (F ∘ some)` (splitting off one summand). -/
noncomputable def optionBicone [HasFiniteBiproducts C] {J : Type} [Fintype J] (F : Option J → C) :
    BinaryBicone (F none) (⨁ fun j => F (some j)) where
  pt := ⨁ F
  fst := biproduct.π F none
  snd := biproduct.lift fun j => biproduct.π F (some j)
  inl := biproduct.ι F none
  inr := biproduct.desc fun j => biproduct.ι F (some j)
  inl_fst := by simp
  inl_snd := by
    apply biproduct.hom_ext; intro j
    simp [biproduct.ι_π_ne F (by simp : (none : Option J) ≠ some j)]
  inr_fst := by
    apply biproduct.hom_ext'; intro j
    simp [biproduct.ι_π_ne F (by simp : some j ≠ (none : Option J))]
  inr_snd := by
    classical
    apply biproduct.hom_ext; intro j
    apply biproduct.hom_ext'; intro j'
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp]
    by_cases h : j' = j
    · subst h; simp
    · rw [biproduct.ι_π_ne F (fun h' => h (Option.some_injective _ h')),
        biproduct.ι_π_ne _ h]

lemma optionBicone_total [HasFiniteBiproducts C] {J : Type} [Fintype J] (F : Option J → C) :
    (optionBicone F).fst ≫ (optionBicone F).inl + (optionBicone F).snd ≫ (optionBicone F).inr =
      𝟙 (optionBicone F).pt := by
  change biproduct.π F none ≫ biproduct.ι F none +
    biproduct.lift (fun j => biproduct.π F (some j)) ≫
      biproduct.desc (fun j => biproduct.ι F (some j)) = 𝟙 (⨁ F)
  rw [biproduct.lift_desc, ← biproduct.total, Fintype.sum_option]

/-- `[⨁_j F_j] = ∑_j [F_j]` (finite direct sums). -/
lemma mk_biproduct [HasFiniteBiproducts C] {J : Type} [Fintype J] (F : J → C) :
    mk (⨁ F) = ∑ j, mk (F j) := by
  revert F
  refine Fintype.induction_empty_option (P := fun J _ => ∀ F : J → C, mk (⨁ F) = ∑ j, mk (F j))
    ?_ ?_ ?_ J
  · intro α β _ e h F
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := h (F ∘ e)
    rw [mk_eq_of_iso (biproduct.whiskerEquiv (f := F ∘ e) (g := F) e (fun _ => Iso.refl _))]
      at h1
    rw [h1]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro F
    have hZ : IsZero (⨁ F) := (IsZero.iff_id_eq_zero _).2 (by rw [← biproduct.total]; simp)
    simp [mk_of_isZero hZ]
  · intro α _ h F
    have h1 := mk_pt_of_total (optionBicone F) (optionBicone_total F)
    change mk (⨁ F) = _ at h1
    rw [h1, h (fun j => F (some j)), Fintype.sum_option]

/-- For every bilimit bicone `c` over a finite family, `[c.pt] = ∑_j [F_j]`. -/
lemma mk_pt_of_bicone_isBilimit [HasFiniteBiproducts C] {J : Type} [Fintype J] {F : J → C}
    (c : Bicone F) (hc : c.IsBilimit) : mk c.pt = ∑ j, mk (F j) := by
  rw [mk_eq_of_iso (biproduct.uniqueUpToIso F hc), mk_biproduct]

end Finite

end K0

end CatSW
