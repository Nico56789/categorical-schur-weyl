/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionElem

/-!
# Inverting a morphism from a bijectivity statement

Generic tools for the inversion relations: from the bijectivity of an explicit map built from
homogeneous morphisms, produce the inverse matrix of morphisms; and unitriangular systems.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

universe u

namespace Vmn

section Wrap

variable {k : Type u} [CommRing k]

/-- Abstract form: a bijective degree-`0` map into a finite direct sum splits. -/
theorem exists_inv_family {A B : GrAlg k} {S : GrBimod A B} {ι : Type} [Fintype ι]
    [DecidableEq ι] (Z : ι → GrBimod A B) (g : ∀ o, S ⟶ Z o)
    (hg : (GrBimod.directSumLift g).IsHomogeneous 0)
    (hbij : Function.Bijective (GrBimod.directSumLift g).toLin) :
    ∃ ψ : ∀ o, Z o ⟶ S, ∑ o, g o ≫ ψ o = 𝟙 S ∧ (∀ o, ψ o ≫ g o = 𝟙 (Z o)) ∧
      (∀ o o', o ≠ o' → ψ o ≫ g o' = 0) := by
  let Φ := GrBimod.directSumLift g
  let Le := LinearEquiv.ofBijective Φ.toLin hbij
  let E := GrBimod.isoOfLinearEquiv Le Φ.isBimodMap 0 hg
  have hE : E.hom = Φ := GrBimod.hom_ext rfl
  have hgΦ : ∀ o, g o = Φ ≫ GrBimod.directSumπ Z o := fun o =>
    (GrBimod.directSumLift_π g o).symm
  refine ⟨fun o => GrBimod.directSumι Z o ≫ E.inv, ?_, ?_, ?_⟩
  · have : ∑ o, g o ≫ GrBimod.directSumι Z o ≫ E.inv =
        Φ ≫ (∑ o, GrBimod.directSumπ Z o ≫ GrBimod.directSumι Z o) ≫ E.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hgΦ o]; simp only [Category.assoc]
    rw [this, GrBimod.directSum_total, Category.id_comp, ← hE]; exact E.hom_inv_id
  · intro o
    rw [hgΦ o, Category.assoc, ← Category.assoc E.inv, ← hE, E.inv_hom_id, Category.id_comp,
      GrBimod.directSum_ι_π_self]
  · intro o o' h
    rw [hgΦ o', Category.assoc, ← Category.assoc E.inv, ← hE, E.inv_hom_id, Category.id_comp,
      GrBimod.directSum_ι_π_ne Z h]

/-- **From bijectivity to an inverse matrix** (column form): if `s ↦ (σ s, (cap_m s)_m)` is
bijective (all components homogeneous), there are `σ'`, `γ_m` forming a two-sided inverse. -/
theorem exists_inv_column {A B : GrAlg k} {S T P : GrBimod A B} {c : ℕ} (σ : S ⟶ T)
    (cap : Fin c → (S ⟶ P)) {dσ : ℤ} (e : Fin c → ℤ) (hσ : σ.IsHomogeneous dσ)
    (hcap : ∀ m, (cap m).IsHomogeneous (e m))
    (hinj : ∀ s, σ.toLin s = 0 → (∀ m, (cap m).toLin s = 0) → s = 0)
    (hsurj : ∀ (t : T) (y : Fin c → P), ∃ s, σ.toLin s = t ∧ ∀ m, (cap m).toLin s = y m) :
    ∃ (σ' : T ⟶ S) (γ : Fin c → (P ⟶ S)),
      σ ≫ σ' + ∑ m, cap m ≫ γ m = 𝟙 S ∧ σ' ≫ σ = 𝟙 T ∧ (∀ m, σ' ≫ cap m = 0) ∧
      (∀ m, γ m ≫ σ = 0) ∧ (∀ m m', γ m ≫ cap m' = if m = m' then 𝟙 P else 0) := by
  classical
  let Z : Option (Fin c) → GrBimod A B := fun o => Option.elim o (T.shift dσ) (fun m => P.shift (e m))
  let g : ∀ o, S ⟶ Z o := fun o => match o with
    | none => σ ≫ (T.shiftIso dσ).inv
    | some m => cap m ≫ (P.shiftIso (e m)).inv
  have hΦ : (GrBimod.directSumLift g).IsHomogeneous 0 := GrBimod.directSumLift_isHomogeneous fun o => by
    cases o with
    | none => exact (hσ.comp (GrBimod.shiftIso_inv_isHomogeneous T dσ)).of_deg_eq (by ring)
    | some m => exact ((hcap m).comp (GrBimod.shiftIso_inv_isHomogeneous P (e m))).of_deg_eq (by ring)
  have hΦapp : ∀ s o, (GrBimod.directSumLift g).toLin s o = (g o).toLin s := fun s o => by
    have := congrArg (fun φ => φ.toLin s) (GrBimod.directSumLift_π g o)
    exact this
  have hbij : Function.Bijective (GrBimod.directSumLift g).toLin := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro s hs
      apply hinj s
      · have := hΦapp s none; rw [hs] at this; exact this.symm
      · intro m; have := hΦapp s (some m); rw [hs] at this; exact this.symm
    · intro z
      obtain ⟨s, h1, h2⟩ := hsurj (z none) (fun m => z (some m))
      refine ⟨s, funext fun o => ?_⟩
      rw [hΦapp]
      cases o with
      | none => exact h1
      | some m => exact h2 m
  obtain ⟨ψ, h1, h2, h3⟩ := exists_inv_family Z g hΦ hbij
  have hgn : ∀ x, (g none).toLin x = σ.toLin x := fun _ => rfl
  have hgs : ∀ m x, (g (some m)).toLin x = (cap m).toLin x := fun _ _ => rfl
  have e2 : ∀ o x, (g o).toLin ((ψ o).toLin x) = x := fun o x =>
    congrArg (fun φ => φ.toLin x) (h2 o)
  have e3 : ∀ o o' x, o ≠ o' → (g o').toLin ((ψ o).toLin x) = 0 := fun o o' x h =>
    congrArg (fun φ => φ.toLin x) (h3 o o' h)
  refine ⟨(T.shiftIso dσ).inv ≫ ψ none, fun m => (P.shiftIso (e m)).inv ≫ ψ (some m),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1, Fintype.sum_option]
    rfl
  · apply GrBimod.hom_ext_apply; intro t
    exact e2 none t
  · intro m; apply GrBimod.hom_ext_apply; intro t
    exact e3 none (some m) t (Option.some_ne_none m).symm
  · intro m; apply GrBimod.hom_ext_apply; intro t
    exact e3 (some m) none t (Option.some_ne_none m)
  · intro m m'; apply GrBimod.hom_ext_apply; intro t
    split_ifs with h
    · subst h; exact e2 (some m) t
    · exact e3 (some m) (some m') t (fun h' => h (Option.some.inj h'))


/-- Dual form: a bijective degree-`0` map out of a finite direct sum splits. -/
theorem exists_inv_family' {A B : GrAlg k} {T : GrBimod A B} {ι : Type} [Fintype ι]
    [DecidableEq ι] (Z : ι → GrBimod A B) (h : ∀ o, Z o ⟶ T)
    (hg : (GrBimod.directSumDesc h).IsHomogeneous 0)
    (hbij : Function.Bijective (GrBimod.directSumDesc h).toLin) :
    ∃ φ : ∀ o, T ⟶ Z o, ∑ o, φ o ≫ h o = 𝟙 T ∧ (∀ o, h o ≫ φ o = 𝟙 (Z o)) ∧
      (∀ o o', o ≠ o' → h o ≫ φ o' = 0) := by
  let Ψ := GrBimod.directSumDesc h
  let Le := LinearEquiv.ofBijective Ψ.toLin hbij
  let E := GrBimod.isoOfLinearEquiv Le Ψ.isBimodMap 0 hg
  have hE : E.hom = Ψ := GrBimod.hom_ext rfl
  have hhΨ : ∀ o, h o = GrBimod.directSumι Z o ≫ Ψ := fun o =>
    (GrBimod.directSumι_desc h o).symm
  refine ⟨fun o => E.inv ≫ GrBimod.directSumπ Z o, ?_, ?_, ?_⟩
  · have : ∑ o, (E.inv ≫ GrBimod.directSumπ Z o) ≫ h o =
        E.inv ≫ (∑ o, GrBimod.directSumπ Z o ≫ GrBimod.directSumι Z o) ≫ Ψ := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hhΨ o]; simp only [Category.assoc]
    rw [this, GrBimod.directSum_total, Category.id_comp, ← hE]; exact E.inv_hom_id
  · intro o
    rw [hhΨ o, Category.assoc, ← Category.assoc Ψ, ← hE, E.hom_inv_id, Category.id_comp,
      GrBimod.directSum_ι_π_self]
  · intro o o' hne
    rw [hhΨ o, Category.assoc, ← Category.assoc Ψ, ← hE, E.hom_inv_id, Category.id_comp,
      GrBimod.directSum_ι_π_ne Z hne]

lemma directSumDesc_toLin_apply {A B : GrAlg k} {T : GrBimod A B} {ι : Type} [Fintype ι]
    [DecidableEq ι] {Z : ι → GrBimod A B} (h : ∀ o, Z o ⟶ T) (z : ∀ o, Z o) :
    (GrBimod.directSumDesc h).toLin z = ∑ o, (h o).toLin (z o) := by
  change (∑ o, GrBimod.directSumπ Z o ≫ h o).toLin z = _
  rw [GrBimod.sum_toLin']
  exact (LinearMap.sum_apply _ _ _).trans rfl

/-- **Row form**: if `(s, y) ↦ σ s + ∑_m cup_m (y_m)` is bijective, there are `σ'`, `δ_m`
forming a two-sided inverse. -/
theorem exists_inv_row {A B : GrAlg k} {S T P : GrBimod A B} {c : ℕ} (σ : S ⟶ T)
    (cup : Fin c → (P ⟶ T)) {dσ : ℤ} (e : Fin c → ℤ) (hσ : σ.IsHomogeneous dσ)
    (hcup : ∀ m, (cup m).IsHomogeneous (e m))
    (hinj : ∀ (s : S) (y : Fin c → P), σ.toLin s + ∑ m, (cup m).toLin (y m) = 0 →
      s = 0 ∧ ∀ m, y m = 0)
    (hsurj : ∀ t : T, ∃ (s : S) (y : Fin c → P), σ.toLin s + ∑ m, (cup m).toLin (y m) = t) :
    ∃ (σ' : T ⟶ S) (δ : Fin c → (T ⟶ P)),
      σ' ≫ σ + ∑ m, δ m ≫ cup m = 𝟙 T ∧ σ ≫ σ' = 𝟙 S ∧ (∀ m, σ ≫ δ m = 0) ∧
      (∀ m, cup m ≫ σ' = 0) ∧ (∀ m m', cup m ≫ δ m' = if m = m' then 𝟙 P else 0) := by
  classical
  let Z : Option (Fin c) → GrBimod A B := fun o =>
    Option.elim o (S.shift (-dσ)) (fun m => P.shift (-e m))
  let h : ∀ o, Z o ⟶ T := fun o => match o with
    | none => (S.shiftIso (-dσ)).hom ≫ σ
    | some m => (P.shiftIso (-e m)).hom ≫ cup m
  have hΨ : (GrBimod.directSumDesc h).IsHomogeneous 0 := GrBimod.directSumDesc_isHomogeneous fun o => by
    cases o with
    | none => exact ((GrBimod.shiftIso_hom_isHomogeneous S (-dσ)).comp hσ).of_deg_eq (by ring)
    | some m => exact ((GrBimod.shiftIso_hom_isHomogeneous P (-e m)).comp (hcup m)).of_deg_eq (by ring)
  have hΨapp : ∀ z : (∀ o, Z o), (GrBimod.directSumDesc h).toLin z =
      σ.toLin (z none) + ∑ m, (cup m).toLin (z (some m)) := fun z => by
    refine (directSumDesc_toLin_apply h z).trans ?_
    rw [Fintype.sum_option]; rfl
  have hbij : Function.Bijective (GrBimod.directSumDesc h).toLin := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      obtain ⟨h1, h2⟩ := hinj (z none) (fun m => z (some m)) ((hΨapp z).symm.trans hz)
      funext o
      cases o with
      | none => exact h1
      | some m => exact h2 m
    · intro t
      obtain ⟨s, y, hsy⟩ := hsurj t
      let z : ∀ o, Z o := fun o => match o with
        | none => s
        | some m => y m
      exact ⟨z, (hΨapp z).trans hsy⟩
  obtain ⟨φ, h1, h2, h3⟩ := exists_inv_family' Z h hΨ hbij
  have e2 : ∀ o x, (φ o).toLin ((h o).toLin x) = x := fun o x =>
    congrArg (fun φ => φ.toLin x) (h2 o)
  have e3 : ∀ o o' x, o ≠ o' → (φ o').toLin ((h o).toLin x) = 0 := fun o o' x hne =>
    congrArg (fun φ => φ.toLin x) (h3 o o' hne)
  refine ⟨φ none ≫ (S.shiftIso (-dσ)).hom, fun m => φ (some m) ≫ (P.shiftIso (-e m)).hom,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1, Fintype.sum_option]
    rfl
  · apply GrBimod.hom_ext_apply; intro t
    exact e2 none t
  · intro m; apply GrBimod.hom_ext_apply; intro t
    exact e3 none (some m) t (Option.some_ne_none m).symm
  · intro m; apply GrBimod.hom_ext_apply; intro t
    exact e3 (some m) none t (Option.some_ne_none m)
  · intro m m'; apply GrBimod.hom_ext_apply; intro t
    split_ifs with hmm
    · subst hmm; exact e2 (some m) t
    · exact e3 (some m) (some m') t (fun h' => hmm (Option.some.inj h'))

/-- Caps only (`F_i E_i 1_μ = 0`). -/
theorem exists_inv_capOnly {A B : GrAlg k} {S P : GrBimod A B} {c : ℕ}
    (cap : Fin c → (S ⟶ P)) (e : Fin c → ℤ) (hcap : ∀ m, (cap m).IsHomogeneous (e m))
    (hinj : ∀ s, (∀ m, (cap m).toLin s = 0) → s = 0)
    (hsurj : ∀ y : Fin c → P, ∃ s, ∀ m, (cap m).toLin s = y m) :
    ∃ γ : Fin c → (P ⟶ S), ∑ m, cap m ≫ γ m = 𝟙 S ∧
      (∀ m m', γ m ≫ cap m' = if m = m' then 𝟙 P else 0) := by
  classical
  let Z : Fin c → GrBimod A B := fun m => P.shift (e m)
  let g : ∀ m, S ⟶ Z m := fun m => cap m ≫ (P.shiftIso (e m)).inv
  have hΦ : (GrBimod.directSumLift g).IsHomogeneous 0 := GrBimod.directSumLift_isHomogeneous fun m =>
    ((hcap m).comp (GrBimod.shiftIso_inv_isHomogeneous P (e m))).of_deg_eq (by ring)
  have hΦapp : ∀ s m, (GrBimod.directSumLift g).toLin s m = (cap m).toLin s := fun s m => by
    have := congrArg (fun φ => φ.toLin s) (GrBimod.directSumLift_π g m)
    exact this
  have hbij : Function.Bijective (GrBimod.directSumLift g).toLin := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro s hs
      apply hinj s
      intro m; have := hΦapp s m; rw [hs] at this; exact this.symm
    · intro z
      obtain ⟨s, h2⟩ := hsurj z
      exact ⟨s, funext fun m => (hΦapp s m).trans (h2 m)⟩
  obtain ⟨ψ, h1, h2, h3⟩ := exists_inv_family Z g hΦ hbij
  have e2 : ∀ o x, (g o).toLin ((ψ o).toLin x) = x := fun o x =>
    congrArg (fun φ => φ.toLin x) (h2 o)
  have e3 : ∀ o o' x, o ≠ o' → (g o').toLin ((ψ o).toLin x) = 0 := fun o o' x h =>
    congrArg (fun φ => φ.toLin x) (h3 o o' h)
  refine ⟨fun m => (P.shiftIso (e m)).inv ≫ ψ m, ?_, ?_⟩
  · rw [← h1]; rfl
  · intro m m'; apply GrBimod.hom_ext_apply; intro t
    split_ifs with h
    · subst h; exact e2 m t
    · exact e3 m m' t h

/-- Cups only (`E_i F_i 1_μ = 0`). -/
theorem exists_inv_cupOnly {A B : GrAlg k} {T P : GrBimod A B} {c : ℕ}
    (cup : Fin c → (P ⟶ T)) (e : Fin c → ℤ) (hcup : ∀ m, (cup m).IsHomogeneous (e m))
    (hinj : ∀ y : Fin c → P, ∑ m, (cup m).toLin (y m) = 0 → ∀ m, y m = 0)
    (hsurj : ∀ t : T, ∃ y : Fin c → P, ∑ m, (cup m).toLin (y m) = t) :
    ∃ δ : Fin c → (T ⟶ P), ∑ m, δ m ≫ cup m = 𝟙 T ∧
      (∀ m m', cup m ≫ δ m' = if m = m' then 𝟙 P else 0) := by
  classical
  let Z : Fin c → GrBimod A B := fun m => P.shift (-e m)
  let h : ∀ m, Z m ⟶ T := fun m => (P.shiftIso (-e m)).hom ≫ cup m
  have hΨ : (GrBimod.directSumDesc h).IsHomogeneous 0 := GrBimod.directSumDesc_isHomogeneous fun m =>
    ((GrBimod.shiftIso_hom_isHomogeneous P (-e m)).comp (hcup m)).of_deg_eq (by ring)
  have hΨapp : ∀ z : (∀ o, Z o), (GrBimod.directSumDesc h).toLin z = ∑ m, (cup m).toLin (z m) :=
    fun z => (directSumDesc_toLin_apply h z).trans rfl
  have hbij : Function.Bijective (GrBimod.directSumDesc h).toLin := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      exact funext (hinj z ((hΨapp z).symm.trans hz))
    · intro t
      obtain ⟨y, hy⟩ := hsurj t
      exact ⟨y, (hΨapp y).trans hy⟩
  obtain ⟨φ, h1, h2, h3⟩ := exists_inv_family' Z h hΨ hbij
  have e2 : ∀ o x, (φ o).toLin ((h o).toLin x) = x := fun o x =>
    congrArg (fun φ => φ.toLin x) (h2 o)
  have e3 : ∀ o o' x, o ≠ o' → (φ o').toLin ((h o).toLin x) = 0 := fun o o' x hne =>
    congrArg (fun φ => φ.toLin x) (h3 o o' hne)
  refine ⟨fun m => φ m ≫ (P.shiftIso (-e m)).hom, ?_, ?_⟩
  · rw [← h1]; rfl
  · intro m m'; apply GrBimod.hom_ext_apply; intro t
    split_ifs with hmm
    · subst hmm; exact e2 m t
    · exact e3 m m' t hmm

/-- **Unitriangular systems** over an additive group: if the unknown `q` enters equation `j` only
when `j ≤ q`, through a bijection when `j = q`, the system is uniquely solvable. -/
theorem tri_solve {V : Type*} [AddCommGroup V] (κ : ℕ → ℕ → V → V) (N : ℕ)
    (hz : ∀ q j, κ q j 0 = 0) (hlow : ∀ q j y, q < j → κ q j y = 0)
    (hdiag : ∀ j < N, Function.Bijective (κ j j)) :
    (∀ Z : ℕ → V, (∀ j < N, ∑ q ∈ Finset.range N, κ q j (Z q) = 0) → ∀ q < N, Z q = 0) ∧
    (∀ W : ℕ → V, ∃ Z : ℕ → V, ∀ j < N, ∑ q ∈ Finset.range N, κ q j (Z q) = W j) := by
  induction N with
  | zero => exact ⟨fun _ _ q hq => absurd hq (Nat.not_lt_zero q), fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
  | succ N ih =>
    obtain ⟨ihi, ihs⟩ := ih (fun j hj => hdiag j (Nat.lt_succ_of_lt hj))
    have hlast : ∀ Z : ℕ → V, ∑ q ∈ Finset.range (N + 1), κ q N (Z q) = κ N N (Z N) := by
      intro Z
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun q hq => hlow q N _ (Finset.mem_range.1 hq)),
        zero_add]
    refine ⟨fun Z hZ => ?_, fun W => ?_⟩
    · have hN : Z N = 0 := by
        have := hZ N (Nat.lt_succ_self N)
        rw [hlast] at this
        exact (hdiag N (Nat.lt_succ_self N)).1 (this.trans (hz N N).symm)
      have hrest := ihi Z (fun j hj => by
        have := hZ j (Nat.lt_succ_of_lt hj)
        rwa [Finset.sum_range_succ, hN, hz, add_zero] at this)
      intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
      · exact hrest q hq
      · rw [hq]; exact hN
    · obtain ⟨zN, hzN⟩ := (hdiag N (Nat.lt_succ_self N)).2 (W N)
      obtain ⟨Z, hZ⟩ := ihs (fun j => W j - κ N j zN)
      refine ⟨Function.update Z N zN, fun j hj => ?_⟩
      rw [Finset.sum_range_succ, Function.update_self]
      have hs : ∑ q ∈ Finset.range N, κ q j (Function.update Z N zN q) =
          ∑ q ∈ Finset.range N, κ q j (Z q) :=
        Finset.sum_congr rfl fun q hq => by
          rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 hq))]
      rw [hs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [hZ j hj]; abel
      · subst hj
        rw [Finset.sum_eq_zero (fun q hq => hlow q j _ (Finset.mem_range.1 hq)), zero_add, hzN]

end Wrap

end Vmn

end CatSW
