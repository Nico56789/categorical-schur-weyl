/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.KrullSchmidt.Basic

/-!
# Krull–Schmidt categories

A preadditive category `C` is **Krull–Schmidt** if every object is a finite direct sum of objects
with local endomorphism rings.  (By `krull_remak_schmidt` such a decomposition is then unique up
to permutation and isomorphism of the summands.)

## Main declarations

* `HasLocalDecomposition X`: `X` is (isomorphic to the point of) a finite biproduct diagram of
  objects with local endomorphism rings;
* closure properties: `HasLocalDecomposition.of_isZero`, `.of_isLocalRing`, `.of_iso`,
  `.of_binaryBicone` (a biproduct of two decomposable objects is decomposable), using the
  bicone `sumBicone` (concatenating two biproduct decompositions);
* `class IsKrullSchmidt C`.
-/

@[expose] public section

namespace CatSW.KrullSchmidt

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `X` is a finite direct sum of objects with local endomorphism rings: there is a biproduct
diagram `c` on a finite family `L` of objects with local endomorphism rings, with `c.pt ≅ X`. -/
def HasLocalDecomposition (X : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (L : ι → C) (c : Bicone L),
    (∀ i, IsLocalRing (End (L i))) ∧ Nonempty c.IsBilimit ∧ Nonempty (c.pt ≅ X)

variable (C) in
/-- A preadditive category is **Krull–Schmidt** if every object is a finite direct sum of objects
with local endomorphism rings. -/
class IsKrullSchmidt : Prop where
  hasLocalDecomposition : ∀ X : C, HasLocalDecomposition X

namespace HasLocalDecomposition

lemma of_iso {X Y : C} (h : HasLocalDecomposition X) (e : X ≅ Y) : HasLocalDecomposition Y := by
  obtain ⟨ι, _, L, c, hL, hc, ⟨e'⟩⟩ := h
  exact ⟨ι, inferInstance, L, c, hL, hc, ⟨e' ≪≫ e⟩⟩

/-- A zero object is the empty direct sum. -/
lemma of_isZero {X : C} (hX : IsZero X) : HasLocalDecomposition X := by
  let c : Bicone (Empty.elim : Empty → C) :=
    { pt := X
      π := fun j => j.elim
      ι := fun j => j.elim
      ι_π := fun j => j.elim }
  exact ⟨Empty, inferInstance, Empty.elim, c, fun j => j.elim,
    ⟨isBilimitOfTotal c (hX.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- An object with local endomorphism ring is a direct sum with one summand. -/
lemma of_isLocalRing (X : C) [IsLocalRing (End X)] : HasLocalDecomposition X := by
  let c : Bicone (fun _ : Unit => X) :=
    { pt := X
      π := fun _ => 𝟙 X
      ι := fun _ => 𝟙 X
      ι_π := fun j j' => by cases j; cases j'; simp }
  exact ⟨Unit, inferInstance, fun _ => X, c, fun _ => inferInstance,
    ⟨isBilimitOfTotal c (by simp [c])⟩, ⟨Iso.refl _⟩⟩

end HasLocalDecomposition

/-- Concatenation of biproduct decompositions: if `b` exhibits `P` as `Y ⊞ Z`, and `cY`, `cZ`
are bicones for families `FY`, `FZ` with points isomorphic to `Y` and `Z`, then `P` is the point
of a bicone for `Sum.elim FY FZ`. -/
@[simps]
def sumBicone {ι κ : Type*} {FY : ι → C} {FZ : κ → C} {Y Z : C} (b : BinaryBicone Y Z)
    (cY : Bicone FY) (eY : cY.pt ≅ Y) (cZ : Bicone FZ) (eZ : cZ.pt ≅ Z) :
    Bicone (Sum.elim FY FZ) where
  pt := b.pt
  π
    | .inl i => b.fst ≫ eY.inv ≫ cY.π i
    | .inr i => b.snd ≫ eZ.inv ≫ cZ.π i
  ι
    | .inl i => cY.ι i ≫ eY.hom ≫ b.inl
    | .inr i => cZ.ι i ≫ eZ.hom ≫ b.inr
  ι_π j j' := by
    classical
    rcases j with i | i <;> rcases j' with i' | i'
    · change (cY.ι i ≫ eY.hom ≫ b.inl) ≫ (b.fst ≫ eY.inv ≫ cY.π i') = _
      simp only [Category.assoc, BinaryBicone.inl_fst_assoc, Iso.hom_inv_id_assoc]
      by_cases h : i = i'
      · subst h; simp only [bicone_ι_π_self]; simp ; rfl
      · rw [bicone_ι_π_ne cY h]; simp [h] ; rfl
    · change (cY.ι i ≫ eY.hom ≫ b.inl) ≫ (b.snd ≫ eZ.inv ≫ cZ.π i') = _
      simp ; rfl
    · change (cZ.ι i ≫ eZ.hom ≫ b.inr) ≫ (b.fst ≫ eY.inv ≫ cY.π i') = _
      simp ; rfl
    · change (cZ.ι i ≫ eZ.hom ≫ b.inr) ≫ (b.snd ≫ eZ.inv ≫ cZ.π i') = _
      simp only [Category.assoc, BinaryBicone.inr_snd_assoc, Iso.hom_inv_id_assoc]
      by_cases h : i = i'
      · subst h; simp only [bicone_ι_π_self]; simp ; rfl
      · rw [bicone_ι_π_ne cZ h]; simp [h] ; rfl

lemma sumBicone_total {ι κ : Type*} [Fintype ι] [Fintype κ] {FY : ι → C} {FZ : κ → C} {Y Z : C}
    (b : BinaryBicone Y Z) (hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt)
    (cY : Bicone FY) (hY : ∑ i, cY.π i ≫ cY.ι i = 𝟙 cY.pt) (eY : cY.pt ≅ Y)
    (cZ : Bicone FZ) (hZ : ∑ i, cZ.π i ≫ cZ.ι i = 𝟙 cZ.pt) (eZ : cZ.pt ≅ Z) :
    ∑ j, (sumBicone b cY eY cZ eZ).π j ≫ (sumBicone b cY eY cZ eZ).ι j = 𝟙 b.pt := by
  rw [Fintype.sum_sum_type]
  change (∑ i, (b.fst ≫ eY.inv ≫ cY.π i) ≫ (cY.ι i ≫ eY.hom ≫ b.inl)) +
    (∑ i, (b.snd ≫ eZ.inv ≫ cZ.π i) ≫ (cZ.ι i ≫ eZ.hom ≫ b.inr)) = 𝟙 b.pt
  simp only [Category.assoc]
  have h1 : ∑ i, b.fst ≫ eY.inv ≫ cY.π i ≫ cY.ι i ≫ eY.hom ≫ b.inl =
      b.fst ≫ eY.inv ≫ (∑ i, cY.π i ≫ cY.ι i) ≫ eY.hom ≫ b.inl := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp]
  have h2 : ∑ i, b.snd ≫ eZ.inv ≫ cZ.π i ≫ cZ.ι i ≫ eZ.hom ≫ b.inr =
      b.snd ≫ eZ.inv ≫ (∑ i, cZ.π i ≫ cZ.ι i) ≫ eZ.hom ≫ b.inr := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [h1, h2, hY, hZ]
  simpa using hb

namespace HasLocalDecomposition

/-- A biproduct of two objects which are finite direct sums of objects with local endomorphism
rings is again such a direct sum. -/
lemma of_binaryBicone {Y Z : C} (b : BinaryBicone Y Z)
    (hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) (hY : HasLocalDecomposition Y)
    (hZ : HasLocalDecomposition Z) : HasLocalDecomposition b.pt := by
  obtain ⟨ι, _, LY, cY, hLY, ⟨hcY⟩, ⟨eY⟩⟩ := hY
  obtain ⟨κ, _, LZ, cZ, hLZ, ⟨hcZ⟩, ⟨eZ⟩⟩ := hZ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim LY LZ, sumBicone b cY eY cZ eZ, ?_, ?_, ⟨Iso.refl _⟩⟩
  · rintro (i | i)
    · exact hLY i
    · exact hLZ i
  · exact ⟨isBilimitOfTotal _ (sumBicone_total b hb cY (IsBilimit.total hcY) eY cZ
      (IsBilimit.total hcZ) eZ)⟩

end HasLocalDecomposition

end CatSW.KrullSchmidt
