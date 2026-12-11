/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Pi
public import CategoricalSchurWeyl.Graded.TensorSums

/-!
# Bimodules over a finite product of graded algebras: pinched bimodules

Let `P = ∏_i A_i` be a finite product of graded algebras (`GrAlg.pi A`).  This file develops the
calculus of `(P, P)`-bimodules used to realize the paper's 2-representation `𝒱_{m,n} = ⨁_μ 𝒱_μ`
as a single category (see `GrBimod.piece` and `GrBimod.pieceIso` in `Graded/Pi.lean`).

* `GrBimod.pinch A i j X` : an `(A_i, A_j)`-bimodule `X`, seen as a `(P, P)`-bimodule
  ("the matrix-unit bimodule `e_i X e_j`"), with the fully faithful functor `pinchFunctor`;
  morphisms between pinched bimodules with different indices vanish (`pinch_hom_eq_zero`).
* `GrBimod.pinchTensorIso : tensor (pinch i j X) (pinch j l Y) ≅ pinch i l (tensor X Y)`, and
  `isZero_tensor_pinch_pinch` for mismatched middle indices.
* `GrBimod.pinchTensorIso' : tensor (pinch i j X) M ≅ inflate A i (tensor X (piece M j))`
  for a `(P, B)`-bimodule `M`, and its consequences for inflations.
* `GrBimod.pieceMap`, `GrBimod.pieceFunctor` : the weight piece as a functor, with the criteria
  `eq_zero_iff_pieceMap`, `isIso_iff_pieceMap`, `isZero_iff_piece`, and compatibilities with
  tensor products, shifts and direct sums.
* `GrBimod.regularPiIso : regular' P ≅ ⨁_i pinch i i (regular' (A i))`.
* Matrix calculus for morphisms between finite direct sums: `directSumDesc`, `directSumLift`,
  `directSum_hom_ext`, `directSum_hom_ext'`, `directSumEntry`, `directSumOfMatrix`,
  `directSumHomEquiv`, `directSumEntry_comp`, and the vanishing of entries between pinched
  bimodules with different indices (`directSumEntry_pinch_eq_zero`).

All isomorphisms are isomorphisms in `GrBimod _ _` which are homogeneous of degree `0`
(lemmas `…_hom_isHomogeneous`, `…_inv_isHomogeneous`).
-/

@[expose] public section

open CategoryTheory Limits

namespace CatSW

universe u

variable {k : Type u} [CommRing k]

namespace GrBimod

open GrAlg

/-! ### Matrix calculus for direct sums (general `GrBimod A B`) -/

section Matrix

variable {A B : GrAlg k} {S T U : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype U] [DecidableEq U]

/-- The morphism `⨁_s X_s ⟶ Z` with components `f s`. -/
noncomputable def directSumDesc {X : S → GrBimod A B} {Z : GrBimod A B} (f : ∀ s, X s ⟶ Z) :
    directSum X ⟶ Z :=
  ∑ s, directSumπ X s ≫ f s

/-- The morphism `Z ⟶ ⨁_t Y_t` with components `g t`. -/
noncomputable def directSumLift {Y : T → GrBimod A B} {Z : GrBimod A B} (g : ∀ t, Z ⟶ Y t) :
    Z ⟶ directSum Y :=
  ∑ t, g t ≫ directSumι Y t

@[reassoc (attr := simp)]
lemma directSumι_desc {X : S → GrBimod A B} {Z : GrBimod A B} (f : ∀ s, X s ⟶ Z) (s : S) :
    directSumι X s ≫ directSumDesc f = f s := by
  rw [directSumDesc, Preadditive.comp_sum, Finset.sum_eq_single s]
  · rw [← Category.assoc, directSum_ι_π_self, Category.id_comp]
  · intro t _ hts
    rw [← Category.assoc, directSum_ι_π_ne _ (Ne.symm hts), zero_comp]
  · intro h; exact absurd (Finset.mem_univ s) h

@[reassoc (attr := simp)]
lemma directSumLift_π {Y : T → GrBimod A B} {Z : GrBimod A B} (g : ∀ t, Z ⟶ Y t) (t : T) :
    directSumLift g ≫ directSumπ Y t = g t := by
  rw [directSumLift, Preadditive.sum_comp, Finset.sum_eq_single t]
  · rw [Category.assoc, directSum_ι_π_self, Category.comp_id]
  · intro s _ hst
    rw [Category.assoc, directSum_ι_π_ne _ hst, comp_zero]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- Morphisms out of a direct sum are determined by their restrictions to the summands. -/
lemma directSum_hom_ext {X : S → GrBimod A B} {Z : GrBimod A B} {f g : directSum X ⟶ Z}
    (h : ∀ s, directSumι X s ≫ f = directSumι X s ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← directSum_total, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun s _ => by rw [Category.assoc, Category.assoc, h s]

/-- Morphisms into a direct sum are determined by their projections to the summands. -/
lemma directSum_hom_ext' {Y : T → GrBimod A B} {Z : GrBimod A B} {f g : Z ⟶ directSum Y}
    (h : ∀ t, f ≫ directSumπ Y t = g ≫ directSumπ Y t) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← directSum_total, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [← Category.assoc, ← Category.assoc, h t]

lemma directSumDesc_isHomogeneous {X : S → GrBimod A B} {Z : GrBimod A B} {f : ∀ s, X s ⟶ Z}
    {d : ℤ} (hf : ∀ s, (f s).IsHomogeneous d) : (directSumDesc f).IsHomogeneous d := by
  have := Hom.isHomogeneous_sum (Finset.univ : Finset S)
    (f := fun s => directSumπ X s ≫ f s) (d := 0 + d)
    (fun s _ => (directSumπ_isHomogeneous X s).comp (hf s))
  rwa [zero_add] at this

lemma directSumLift_isHomogeneous {Y : T → GrBimod A B} {Z : GrBimod A B} {g : ∀ t, Z ⟶ Y t}
    {d : ℤ} (hg : ∀ t, (g t).IsHomogeneous d) : (directSumLift g).IsHomogeneous d := by
  have := Hom.isHomogeneous_sum (Finset.univ : Finset T)
    (f := fun t => g t ≫ directSumι Y t) (d := d + 0)
    (fun t _ => (hg t).comp (directSumι_isHomogeneous Y t))
  rwa [add_zero] at this

variable {X : S → GrBimod A B} {Y : T → GrBimod A B} {W : U → GrBimod A B}

/-- The `(s, t)` entry `X_s ⟶ ⨁ X ⟶ ⨁ Y ⟶ Y_t` of a morphism between direct sums. -/
noncomputable def directSumEntry (f : directSum X ⟶ directSum Y) (s : S) (t : T) : X s ⟶ Y t :=
  directSumι X s ≫ f ≫ directSumπ Y t

/-- The morphism between direct sums with the given matrix `m`:
`∑_{s,t} π_s ≫ m s t ≫ ι_t`. -/
noncomputable def directSumOfMatrix (m : ∀ s t, X s ⟶ Y t) : directSum X ⟶ directSum Y :=
  ∑ s, ∑ t, directSumπ X s ≫ m s t ≫ directSumι Y t

@[simp] lemma directSumEntry_ofMatrix (m : ∀ s t, X s ⟶ Y t) (s : S) (t : T) :
    directSumEntry (directSumOfMatrix m) s t = m s t := by
  have : directSumOfMatrix m = directSumDesc fun s => directSumLift fun t => m s t := by
    simp only [directSumOfMatrix, directSumDesc, directSumLift, Preadditive.comp_sum]
  rw [directSumEntry, this, directSumι_desc_assoc, directSumLift_π]

@[simp] lemma directSumOfMatrix_entry (f : directSum X ⟶ directSum Y) :
    directSumOfMatrix (directSumEntry f) = f := by
  refine directSum_hom_ext fun s => directSum_hom_ext' fun t => ?_
  have := directSumEntry_ofMatrix (directSumEntry f) s t
  simpa only [directSumEntry, Category.assoc] using this

lemma directSumEntry_ext {f g : directSum X ⟶ directSum Y}
    (h : ∀ s t, directSumEntry f s t = directSumEntry g s t) : f = g := by
  rw [← directSumOfMatrix_entry f, ← directSumOfMatrix_entry g]
  congr 1; funext s t; exact h s t

lemma eq_directSumOfMatrix (f : directSum X ⟶ directSum Y) :
    f = ∑ s, ∑ t, directSumπ X s ≫ directSumEntry f s t ≫ directSumι Y t :=
  (directSumOfMatrix_entry f).symm

@[simp] lemma directSumEntry_add (f g : directSum X ⟶ directSum Y) (s : S) (t : T) :
    directSumEntry (f + g) s t = directSumEntry f s t + directSumEntry g s t := by
  simp [directSumEntry]

@[simp] lemma directSumEntry_smul (c : k) (f : directSum X ⟶ directSum Y) (s : S) (t : T) :
    directSumEntry (c • f) s t = c • directSumEntry f s t := by
  simp [directSumEntry]

@[simp] lemma directSumEntry_zero (s : S) (t : T) :
    directSumEntry (0 : directSum X ⟶ directSum Y) s t = 0 := by
  simp [directSumEntry]

/-- Composition of morphisms between direct sums is matrix multiplication. -/
lemma directSumEntry_comp (f : directSum X ⟶ directSum Y) (g : directSum Y ⟶ directSum W)
    (s : S) (u : U) :
    directSumEntry (f ≫ g) s u = ∑ t, directSumEntry f s t ≫ directSumEntry g t u := by
  simp only [directSumEntry, Category.assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum]
  congr 2
  conv_lhs => rw [← Category.id_comp (g ≫ directSumπ W u), ← directSum_total Y]
  rw [Preadditive.sum_comp]
  simp only [Category.assoc]

lemma directSumOfMatrix_comp (m : ∀ s t, X s ⟶ Y t) (n : ∀ t u, Y t ⟶ W u) :
    directSumOfMatrix m ≫ directSumOfMatrix n =
      directSumOfMatrix fun s u => ∑ t, m s t ≫ n t u :=
  directSumEntry_ext fun s u => by simp [directSumEntry_comp]

@[simp] lemma directSumEntry_id (s s' : S) :
    directSumEntry (𝟙 (directSum X)) s s' =
      if h : s = s' then eqToHom (congrArg X h) else 0 := by
  rw [directSumEntry, Category.id_comp]
  split_ifs with h
  · subst h; simp
  · exact directSum_ι_π_ne X h

lemma directSumEntry_isHomogeneous {f : directSum X ⟶ directSum Y} {d : ℤ}
    (hf : f.IsHomogeneous d) (s : S) (t : T) : (directSumEntry f s t).IsHomogeneous d := by
  have := ((directSumι_isHomogeneous X s).comp hf).comp (directSumπ_isHomogeneous Y t)
  rwa [zero_add, add_zero] at this

lemma directSumOfMatrix_isHomogeneous {m : ∀ s t, X s ⟶ Y t} {d : ℤ}
    (hm : ∀ s t, (m s t).IsHomogeneous d) : (directSumOfMatrix m).IsHomogeneous d :=
  Hom.isHomogeneous_sum _ fun s _ => Hom.isHomogeneous_sum _ fun t _ => by
    have := ((directSumπ_isHomogeneous X s).comp (hm s t)).comp (directSumι_isHomogeneous Y t)
    rwa [zero_add, add_zero] at this

lemma isHomogeneous_iff_directSumEntry {f : directSum X ⟶ directSum Y} {d : ℤ} :
    f.IsHomogeneous d ↔ ∀ s t, (directSumEntry f s t).IsHomogeneous d :=
  ⟨fun hf => directSumEntry_isHomogeneous hf, fun h => by
    rw [← directSumOfMatrix_entry f]; exact directSumOfMatrix_isHomogeneous h⟩

variable (X Y) in
/-- Morphisms between finite direct sums are matrices of morphisms between the summands. -/
noncomputable def directSumHomEquiv : (directSum X ⟶ directSum Y) ≃ₗ[k] (∀ s t, X s ⟶ Y t) where
  toFun f := directSumEntry f
  map_add' f g := by funext s t; simp
  map_smul' c f := by funext s t; simp
  invFun m := directSumOfMatrix m
  left_inv f := directSumOfMatrix_entry f
  right_inv m := by funext s t; simp

@[simp] lemma directSumHomEquiv_apply (f : directSum X ⟶ directSum Y) (s : S) (t : T) :
    directSumHomEquiv X Y f s t = directSumEntry f s t := rfl

@[simp] lemma directSumHomEquiv_symm_apply (m : ∀ s t, X s ⟶ Y t) :
    (directSumHomEquiv X Y).symm m = directSumOfMatrix m := rfl

end Matrix

/-! ### Weight pieces as a functor -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → GrAlg k} {B C : GrAlg k}

section PieceFunctor

variable (M : GrBimod (GrAlg.pi A) B) (i : ι)

/-- The projection `x ↦ e_i x` of `M` onto its weight piece `e_i M`. -/
noncomputable def pieceProj : M →ₗ[k] piece M i :=
  LinearMap.codRestrict (pieceSub M i) (M.lact (GrAlg.pi.idem A i)) (lact_idem_mem M i)

variable {M i}

@[simp] lemma pieceVal_pieceProj (x : M) :
    pieceVal (pieceProj M i x) = M.lact (GrAlg.pi.idem A i) x := rfl

@[simp] lemma pieceProj_pieceVal (x : piece M i) : pieceProj M i (pieceVal x) = x :=
  piece_ext (pieceVal_mem x)

lemma pieceVal_eq_lact_idem (x : piece M i) :
    M.lact (GrAlg.pi.idem A i) (pieceVal x) = pieceVal x := pieceVal_mem x

lemma pieceProj_lact (a : GrAlg.pi A) (x : M) :
    pieceProj M i (M.lact a x) = (piece M i).lact (a i) (pieceProj M i x) := piece_ext (by
  simp only [pieceVal_pieceProj, pieceVal_lact]
  rw [← lact_mul_apply, ← lact_mul_apply, GrAlg.pi.idem_mul, GrAlg.pi.mul_idem,
    GrAlg.pi.single_apply_self])

lemma pieceProj_ract (b : B) (x : M) :
    pieceProj M i (M.ract b x) = (piece M i).ract b (pieceProj M i x) := piece_ext (by
  simp only [pieceVal_pieceProj, pieceVal_ract]
  exact M.lact_ract _ _ _)

lemma pieceProj_mem_deg {d : ℤ} {x : M} (hx : x ∈ M.deg d) : pieceProj M i x ∈ (piece M i).deg d := by
  have := lact_idem_isHomogeneousOfDegree M i d x hx
  rwa [add_zero] at this

lemma sum_lact_idem (x : M) : ∑ i, M.lact (GrAlg.pi.idem A i) x = x := by
  rw [← LinearMap.sum_apply, ← map_sum, GrAlg.pi.sum_idem, map_one]; rfl

lemma sum_pieceVal_pieceProj (x : M) : ∑ i, pieceVal (pieceProj M i x) = x := sum_lact_idem x

variable {M' M'' : GrBimod (GrAlg.pi A) B}

variable (M i M') in
/-- Restriction of linear maps to the `i`-th pieces, `g ↦ e_i ∘ g ∘ incl`. -/
noncomputable def pieceRestrictₗ : (M →ₗ[k] M') →ₗ[k] (piece M i →ₗ[k] piece M' i) where
  toFun g := pieceProj M' i ∘ₗ g ∘ₗ pieceVal
  map_add' g h := LinearMap.ext fun x => piece_ext (by simp)
  map_smul' c g := LinearMap.ext fun x => piece_ext (by simp)

lemma pieceRestrictₗ_mem_homDeg {d : ℤ} {g : M →ₗ[k] M'} (hg : g ∈ homDeg M M' d) :
    pieceRestrictₗ M i M' g ∈ homDeg (piece M i) (piece M' i) d := by
  refine ⟨⟨fun b x => ?_, fun b x => ?_⟩, fun e x hx => ?_⟩
  · show pieceProj M' i (g (pieceVal ((piece M i).lact b x))) =
      (piece M' i).lact b (pieceProj M' i (g (pieceVal x)))
    rw [pieceVal_lact, hg.1.1, pieceProj_lact, GrAlg.pi.single_apply_self]
  · show pieceProj M' i (g (pieceVal ((piece M i).ract b x))) =
      (piece M' i).ract b (pieceProj M' i (g (pieceVal x)))
    rw [pieceVal_ract, hg.1.2, pieceProj_ract]
  · exact pieceProj_mem_deg (hg.2 e _ hx)

/-- The morphism `e_i M ⟶ e_i M'` induced by `f : M ⟶ M'` (the restriction of `f`). -/
noncomputable def pieceMap (f : M ⟶ M') (i : ι) : piece M i ⟶ piece M' i :=
  ⟨pieceRestrictₗ M i M' f.toLin,
    mem_homAll_of_homDeg (pieceRestrictₗ M i M') id (fun _ _ hg => pieceRestrictₗ_mem_homDeg hg)
      f.mem⟩

lemma pieceMap_toLin (f : M ⟶ M') : (pieceMap f i).toLin = pieceProj M' i ∘ₗ f.toLin ∘ₗ pieceVal :=
  rfl

@[simp] lemma pieceVal_pieceMap (f : M ⟶ M') (x : piece M i) :
    pieceVal ((pieceMap f i).toLin x) = f.toLin (pieceVal x) := by
  show M'.lact _ (f.toLin (pieceVal x)) = _
  rw [← Hom.map_lact, pieceVal_eq_lact_idem]

lemma pieceMap_toLin_pieceProj (f : M ⟶ M') (x : M) :
    (pieceMap f i).toLin (pieceProj M i x) = pieceProj M' i (f.toLin x) :=
  piece_ext (by simp only [pieceVal_pieceMap, pieceVal_pieceProj]; exact Hom.map_lact f _ x)

lemma pieceMap_isHomogeneous {f : M ⟶ M'} {d : ℤ} (hf : f.IsHomogeneous d) :
    (pieceMap f i).IsHomogeneous d := fun e x hx => by
  show pieceVal ((pieceMap f i).toLin x) ∈ M'.deg (e + d)
  rw [pieceVal_pieceMap]; exact hf e _ hx

@[simp] lemma pieceMap_id : pieceMap (𝟙 M) i = 𝟙 _ :=
  hom_ext_apply fun x => piece_ext (by simp)

@[simp] lemma pieceMap_comp (f : M ⟶ M') (g : M' ⟶ M'') :
    pieceMap (f ≫ g) i = pieceMap f i ≫ pieceMap g i :=
  hom_ext_apply fun x => piece_ext (by simp)

@[simp] lemma pieceMap_add (f g : M ⟶ M') : pieceMap (f + g) i = pieceMap f i + pieceMap g i :=
  hom_ext_apply fun x => piece_ext (by simp)

@[simp] lemma pieceMap_smul (c : k) (f : M ⟶ M') : pieceMap (c • f) i = c • pieceMap f i :=
  hom_ext_apply fun x => piece_ext (by simp)

@[simp] lemma pieceMap_zero : pieceMap (0 : M ⟶ M') i = 0 :=
  hom_ext_apply fun x => piece_ext (by simp)

variable (A B i) in
/-- The weight piece `M ↦ e_i M` as a functor `GrBimod (∏ A) B ⥤ GrBimod (A i) B`. -/
@[simps]
noncomputable def pieceFunctor : GrBimod (GrAlg.pi A) B ⥤ GrBimod (A i) B where
  obj M := piece M i
  map f := pieceMap f i

instance : (pieceFunctor A B i).Additive where
  map_add := pieceMap_add _ _

instance : (pieceFunctor A B i).Linear k where
  map_smul _ _ := pieceMap_smul _ _

/-- The morphism `inflate A i N ⟶ inflate A i N'` induced by `g : N ⟶ N'` (same map). -/
noncomputable def inflateMap {N N' : GrBimod (A i) B} (g : N ⟶ N') : inflate A i N ⟶ inflate A i N' :=
  restrictMap _ _ g

@[simp] lemma inflateMap_toLin {N N' : GrBimod (A i) B} (g : N ⟶ N') :
    (inflateMap g).toLin = g.toLin := rfl

lemma inflateMap_eq {N N' : GrBimod (A i) B} (g : N ⟶ N') :
    inflateMap g = (inflateFunctor A B i).map g := rfl

lemma inflateMap_isHomogeneous {N N' : GrBimod (A i) B} {g : N ⟶ N'} {d : ℤ}
    (hg : g.IsHomogeneous d) : (inflateMap g).IsHomogeneous d := hg

@[simp] lemma inflateMap_id (N : GrBimod (A i) B) : inflateMap (𝟙 N) = 𝟙 _ := rfl

@[simp] lemma inflateMap_comp {N N' N'' : GrBimod (A i) B} (g : N ⟶ N') (g' : N' ⟶ N'') :
    inflateMap (g ≫ g') = inflateMap g ≫ inflateMap g' := rfl

@[simp] lemma inflateMap_zero {N N' : GrBimod (A i) B} : inflateMap (0 : N ⟶ N') = 0 := rfl

/-- The isomorphism `inflate A i N ≅ inflate A i N'` induced by `e : N ≅ N'`. -/
noncomputable def inflateMapIso {N N' : GrBimod (A i) B} (e : N ≅ N') :
    inflate A i N ≅ inflate A i N' where
  hom := inflateMap e.hom
  inv := inflateMap e.inv
  hom_inv_id := by rw [← inflateMap_comp, e.hom_inv_id]; rfl
  inv_hom_id := by rw [← inflateMap_comp, e.inv_hom_id]; rfl

@[simp] lemma inflateMapIso_hom {N N' : GrBimod (A i) B} (e : N ≅ N') :
    (inflateMapIso e).hom = inflateMap e.hom := rfl

@[simp] lemma inflateMapIso_inv {N N' : GrBimod (A i) B} (e : N ≅ N') :
    (inflateMapIso e).inv = inflateMap e.inv := rfl

lemma pieceInflateIso_naturality {N N' : GrBimod (A i) B} (g : N ⟶ N') :
    pieceMap (inflateMap g) i ≫ (pieceInflateIso N').hom = (pieceInflateIso N).hom ≫ g :=
  hom_ext_apply fun x => by simp; rfl

variable (A B i) in
/-- `piece (inflate A i N) i ≅ N`, naturally in `N` (degree `0`). -/
noncomputable def pieceInflateNatIso : inflateFunctor A B i ⋙ pieceFunctor A B i ≅ 𝟭 _ :=
  NatIso.ofComponents (fun N => pieceInflateIso N) fun f => pieceInflateIso_naturality f

@[simp] lemma pieceInflateNatIso_hom_app (N : GrBimod (A i) B) :
    (pieceInflateNatIso A B i).hom.app N = (pieceInflateIso N).hom := rfl

@[simp] lemma pieceInflateNatIso_inv_app (N : GrBimod (A i) B) :
    (pieceInflateNatIso A B i).inv.app N = (pieceInflateIso N).inv := rfl

lemma pieceInflateIso_inv_isHomogeneous (N : GrBimod (A i) B) :
    (pieceInflateIso N).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (pieceInflateIso_hom_isHomogeneous N)

/-- A morphism is recovered from its pieces through the weight decompositions. -/
lemma hom_eq_pieceMap (f : M ⟶ M') :
    f = (pieceIso M).hom ≫ directSumMap (fun i => inflateMap (pieceMap f i)) ≫
      (pieceIso M').inv := by
  refine hom_ext_apply fun x => ?_
  simp only [comp_toLin, LinearMap.comp_apply, pieceIso_hom_toLin, pieceIso_inv_toLin,
    LinearEquiv.coe_coe]
  rw [pieceEquiv_symm_apply]
  conv_lhs => rw [← sum_lact_idem x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [directSumMap_toLin_apply]
  exact (pieceVal_pieceMap (i := j) f ((pieceEquiv M x : ∀ j, piece M j) j)).symm

lemma eq_zero_iff_pieceMap (f : M ⟶ M') : f = 0 ↔ ∀ i, pieceMap f i = 0 := by
  refine ⟨fun h i => by rw [h, pieceMap_zero], fun h => ?_⟩
  rw [hom_eq_pieceMap f]
  have : directSumMap (fun i => inflateMap (pieceMap f i)) = 0 := by
    simp only [h, inflateMap_zero]
    exact hom_ext_apply fun x => funext fun j => by simp; rfl
  rw [this, zero_comp, comp_zero]

lemma hom_ext_piece {f g : M ⟶ M'} (h : ∀ i, pieceMap f i = pieceMap g i) : f = g := by
  rw [← sub_eq_zero, eq_zero_iff_pieceMap]
  intro i
  rw [show pieceMap (f - g) i = pieceMap f i - pieceMap g i from
    (pieceFunctor A B i).map_sub, h i, sub_self]

lemma isIso_iff_pieceMap (f : M ⟶ M') : IsIso f ↔ ∀ i, IsIso (pieceMap f i) := by
  refine ⟨fun _ i => (inferInstance : IsIso ((pieceFunctor A B i).map f)), fun h => ?_⟩
  rw [hom_eq_pieceMap f]
  have : IsIso (directSumMap (fun i => inflateMap (pieceMap f i))) :=
    (directSumIso fun i => inflateMapIso (asIso (pieceMap f i))).isIso_hom
  infer_instance

lemma isZero_iff_piece : IsZero M ↔ ∀ i, IsZero (piece M i) := by
  refine ⟨fun h i => (pieceFunctor A B i).map_isZero h, fun h => ?_⟩
  rw [IsZero.iff_id_eq_zero, eq_zero_iff_pieceMap]
  intro i
  rw [pieceMap_id]
  exact (h i).eq_of_src _ _

end PieceFunctor


/-! ### Pinched bimodules -/

section Pinch

variable (A) (i j : ι)

/-- The `(∏ A, ∏ A)`-bimodule `e_i X e_j` ("matrix-unit bimodule") attached to an
`(A_i, A_j)`-bimodule `X`: restriction of scalars along the projections `∏ A → A_i`,
`∏ A → A_j`. -/
noncomputable abbrev pinch (X : GrBimod (A i) (A j)) : GrBimod (GrAlg.pi A) (GrAlg.pi A) :=
  restrict (GrAlg.pi.proj A i) (GrAlg.pi.proj A j) X

variable {A i j}

@[simp] lemma pinch_lact_apply (X : GrBimod (A i) (A j)) (a : GrAlg.pi A) (x : pinch A i j X) :
    (pinch A i j X).lact a x = X.lact (a i) x := rfl

@[simp] lemma pinch_ract_apply (X : GrBimod (A i) (A j)) (a : GrAlg.pi A) (x : pinch A i j X) :
    (pinch A i j X).ract a x = X.ract (a j) x := rfl

@[simp] lemma pinch_deg (X : GrBimod (A i) (A j)) (d : ℤ) : (pinch A i j X).deg d = X.deg d := rfl

lemma pinch_lact_idem (X : GrBimod (A i) (A j)) (x : pinch A i j X) :
    (pinch A i j X).lact (GrAlg.pi.idem A i) x = x := by
  rw [pinch_lact_apply, GrAlg.pi.idem_apply_self, map_one]; rfl

lemma pinch_ract_idem (X : GrBimod (A i) (A j)) (x : pinch A i j X) :
    (pinch A i j X).ract (GrAlg.pi.idem A j) x = x := by
  rw [pinch_ract_apply, GrAlg.pi.idem_apply_self, map_one]; rfl

lemma pinch_shift (X : GrBimod (A i) (A j)) (t : ℤ) :
    pinch A i j (X.shift t) = (pinch A i j X).shift t := rfl

lemma pinch_directSum {S : Type} [Fintype S] [DecidableEq S] (X : S → GrBimod (A i) (A j)) :
    pinch A i j (directSum X) = directSum (fun s => pinch A i j (X s)) := rfl

/-- The morphism `pinch i j X ⟶ pinch i j Y` induced by `f : X ⟶ Y` (same map). -/
noncomputable def pinchMap {X Y : GrBimod (A i) (A j)} (f : X ⟶ Y) : pinch A i j X ⟶ pinch A i j Y :=
  restrictMap _ _ f

@[simp] lemma pinchMap_toLin {X Y : GrBimod (A i) (A j)} (f : X ⟶ Y) :
    (pinchMap f).toLin = f.toLin := rfl

lemma pinchMap_isHomogeneous {X Y : GrBimod (A i) (A j)} {f : X ⟶ Y} {d : ℤ}
    (hf : f.IsHomogeneous d) : (pinchMap f).IsHomogeneous d := hf

@[simp] lemma pinchMap_id (X : GrBimod (A i) (A j)) : pinchMap (𝟙 X) = 𝟙 _ := rfl

@[simp] lemma pinchMap_comp {X Y Z : GrBimod (A i) (A j)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pinchMap (f ≫ g) = pinchMap f ≫ pinchMap g := rfl

@[simp] lemma pinchMap_add {X Y : GrBimod (A i) (A j)} (f g : X ⟶ Y) :
    pinchMap (f + g) = pinchMap f + pinchMap g := rfl

@[simp] lemma pinchMap_smul {X Y : GrBimod (A i) (A j)} (c : k) (f : X ⟶ Y) :
    pinchMap (c • f) = c • pinchMap f := rfl

@[simp] lemma pinchMap_zero {X Y : GrBimod (A i) (A j)} : pinchMap (0 : X ⟶ Y) = 0 := rfl

/-- The isomorphism `pinch i j X ≅ pinch i j Y` induced by `e : X ≅ Y`. -/
noncomputable def pinchMapIso {X Y : GrBimod (A i) (A j)} (e : X ≅ Y) :
    pinch A i j X ≅ pinch A i j Y where
  hom := pinchMap e.hom
  inv := pinchMap e.inv
  hom_inv_id := by rw [← pinchMap_comp, e.hom_inv_id]; rfl
  inv_hom_id := by rw [← pinchMap_comp, e.inv_hom_id]; rfl

@[simp] lemma pinchMapIso_hom {X Y : GrBimod (A i) (A j)} (e : X ≅ Y) :
    (pinchMapIso e).hom = pinchMap e.hom := rfl

@[simp] lemma pinchMapIso_inv {X Y : GrBimod (A i) (A j)} (e : X ≅ Y) :
    (pinchMapIso e).inv = pinchMap e.inv := rfl

/-- The morphisms `pinch i j X ⟶ pinch i j Y` are the morphisms `X ⟶ Y` (same linear maps). -/
noncomputable def pinchHomEquiv {X Y : GrBimod (A i) (A j)} :
    (pinch A i j X ⟶ pinch A i j Y) ≃ (X ⟶ Y) where
  toFun f := ⟨f.toLin, mem_homAll_of_homDeg (M := pinch A i j X) (N := pinch A i j Y)
    (M' := X) (N' := Y) LinearMap.id id
    (fun _ g hg => ⟨⟨fun b x => by
        have := hg.1.1 (GrAlg.pi.single A i b) x
        change g (X.lact (GrAlg.pi.single A i b i) x) =
          Y.lact (GrAlg.pi.single A i b i) (g x) at this
        rw [GrAlg.pi.single_apply_self] at this
        exact this, fun b x => by
        have := hg.1.2 (GrAlg.pi.single A j b) x
        change g (X.ract (GrAlg.pi.single A j b j) x) =
          Y.ract (GrAlg.pi.single A j b j) (g x) at this
        rw [GrAlg.pi.single_apply_self] at this
        exact this⟩, hg.2⟩) f.mem⟩
  invFun g := pinchMap g
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma pinchHomEquiv_toLin {X Y : GrBimod (A i) (A j)} (f : pinch A i j X ⟶ pinch A i j Y) :
    (pinchHomEquiv f).toLin = f.toLin := rfl

@[simp] lemma pinchHomEquiv_symm_apply {X Y : GrBimod (A i) (A j)} (g : X ⟶ Y) :
    pinchHomEquiv.symm g = pinchMap g := rfl

lemma pinchHomEquiv_isHomogeneous {X Y : GrBimod (A i) (A j)} {f : pinch A i j X ⟶ pinch A i j Y}
    {d : ℤ} : (pinchHomEquiv f).IsHomogeneous d ↔ f.IsHomogeneous d := Iff.rfl

variable (A i j) in
/-- `X ↦ pinch i j X` as a functor `GrBimod (A i) (A j) ⥤ GrBimod (∏ A) (∏ A)`. -/
@[simps!]
noncomputable def pinchFunctor : GrBimod (A i) (A j) ⥤ GrBimod (GrAlg.pi A) (GrAlg.pi A) :=
  restrictFunctor (GrAlg.pi.proj A i) (GrAlg.pi.proj A j)

instance : (pinchFunctor A i j).Additive where
  map_add := rfl

instance : (pinchFunctor A i j).Linear k where
  map_smul _ _ := rfl

instance : (pinchFunctor A i j).Faithful where
  map_injective h := by
    have := congrArg Hom.toLin h
    exact Hom.ext this

instance : (pinchFunctor A i j).Full where
  map_surjective f := ⟨pinchHomEquiv f, rfl⟩

variable (A i j) in
/-- The functor `pinchFunctor A i j` is fully faithful. -/
noncomputable def pinchFullyFaithful : (pinchFunctor A i j).FullyFaithful :=
  .ofFullyFaithful _

/-- Morphisms between pinched bimodules with different indices vanish. -/
lemma pinch_hom_eq_zero {i' j' : ι} (h : ¬ (i = i' ∧ j = j')) {X : GrBimod (A i) (A j)}
    {Y : GrBimod (A i') (A j')} (f : pinch A i j X ⟶ pinch A i' j' Y) : f = 0 := by
  ext x
  by_cases hi : i = i'
  · have hj : j ≠ j' := fun hj => h ⟨hi, hj⟩
    rw [← pinch_ract_idem X x, Hom.map_ract]
    show Y.ract (GrAlg.pi.idem A j j') (f.toLin x) = 0
    rw [GrAlg.pi.idem_apply_ne (Ne.symm hj), map_zero]; rfl
  · rw [← pinch_lact_idem X x, Hom.map_lact]
    show Y.lact (GrAlg.pi.idem A i i') (f.toLin x) = 0
    rw [GrAlg.pi.idem_apply_ne (Ne.symm hi), map_zero]; rfl

end Pinch

/-! ### Tensor products of pinched bimodules -/

section PinchTensor

variable {i j l : ι}

/-- (Auxiliary) The canonical map `pinch i j X ⊗_{∏A} pinch j l Y → X ⊗_{A_j} Y`. -/
noncomputable def pinchTensorHomₗ (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l)) :
    tensor (pinch A i j X) (pinch A j l Y) →ₗ[k] pinch A i l (tensor X Y) :=
  lift (M := pinch A i j X) (N := pinch A j l Y) (tmulₗ X Y) fun a x y =>
    tmul_ract (M := X) (N := Y) (a j) x y

/-- (Auxiliary) The canonical map `X ⊗_{A_j} Y → pinch i j X ⊗_{∏A} pinch j l Y`. -/
noncomputable def pinchTensorInvₗ (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l)) :
    pinch A i l (tensor X Y) →ₗ[k] tensor (pinch A i j X) (pinch A j l Y) :=
  lift (M := X) (N := Y) (tmulₗ (pinch A i j X) (pinch A j l Y)) fun b x y => by
    have := tmul_ract (M := pinch A i j X) (N := pinch A j l Y) (GrAlg.pi.single A j b) x y
    change tmul (M := pinch A i j X) (N := pinch A j l Y) (X.ract (GrAlg.pi.single A j b j) x) y =
      tmul (M := pinch A i j X) (N := pinch A j l Y) x (Y.lact (GrAlg.pi.single A j b j) y) at this
    rw [GrAlg.pi.single_apply_self] at this
    exact this

/-- `e_i X e_j ⊗_{∏ A} e_j Y e_l ≅ e_i (X ⊗_{A_j} Y) e_l`, `x ⊗ y ↦ x ⊗ y` (degree `0`). -/
noncomputable def pinchTensorIso (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l)) :
    tensor (pinch A i j X) (pinch A j l Y) ≅ pinch A i l (tensor X Y) :=
  isoMk₀ (pinchTensorHomₗ X Y) (pinchTensorInvₗ X Y) (tensor_ext fun _ _ => rfl)
    (tensor_ext fun _ _ => rfl)
    (isBimodMap_of_tmul _ (fun _ _ _ => rfl) (fun _ _ _ => rfl))
    (isHomogeneousOfDegree_of_tmul _ _ fun _ _ _ _ hx hy => by
      rw [add_zero]; exact tmul_mem_deg (M := X) (N := Y) hx hy)

@[simp] lemma pinchTensorIso_hom_tmul (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l))
    (x : X) (y : Y) :
    (pinchTensorIso X Y).hom.toLin (tmul (M := pinch A i j X) (N := pinch A j l Y) x y) =
      (tmul x y : tensor X Y) := rfl

@[simp] lemma pinchTensorIso_inv_tmul (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l))
    (x : X) (y : Y) :
    (pinchTensorIso X Y).inv.toLin (tmul x y : tensor X Y) =
      tmul (M := pinch A i j X) (N := pinch A j l Y) x y := rfl

lemma pinchTensorIso_hom_isHomogeneous (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l)) :
    (pinchTensorIso X Y).hom.IsHomogeneous 0 := isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma pinchTensorIso_inv_isHomogeneous (X : GrBimod (A i) (A j)) (Y : GrBimod (A j) (A l)) :
    (pinchTensorIso X Y).inv.IsHomogeneous 0 := isoMk₀_inv_isHomogeneous _ _ _ _ _ _

/-- Naturality of `pinchTensorIso` in both variables. -/
lemma pinchTensorIso_naturality {X X' : GrBimod (A i) (A j)} {Y Y' : GrBimod (A j) (A l)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom (pinchMap f) (pinchMap g) ≫ (pinchTensorIso X' Y').hom =
      (pinchTensorIso X Y).hom ≫ pinchMap (tensorHom f g) :=
  tensor_hom_ext fun _ _ => rfl

lemma pinchTensorIso_inv_naturality {X X' : GrBimod (A i) (A j)} {Y Y' : GrBimod (A j) (A l)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pinchMap (tensorHom f g) ≫ (pinchTensorIso X' Y').inv =
      (pinchTensorIso X Y).inv ≫ tensorHom (pinchMap f) (pinchMap g) :=
  hom_ext (tensor_ext (M := X) (N := Y) fun _ _ => rfl)

/-- `e_i X e_j ⊗_{∏ A} e_{j'} Y e_l = 0` for `j ≠ j'`. -/
lemma isZero_tensor_pinch_pinch {j' : ι} (h : j ≠ j') (X : GrBimod (A i) (A j))
    (Y : GrBimod (A j') (A l)) : IsZero (tensor (pinch A i j X) (pinch A j' l Y)) := by
  refine (IsZero.iff_id_eq_zero _).2 (hom_ext_apply fun z => ?_)
  show z = 0
  induction z using tensor_induction with
  | tmul x y =>
    rw [← pinch_ract_idem X x, tmul_ract, pinch_lact_apply, GrAlg.pi.idem_apply_ne (Ne.symm h),
      map_zero]
    exact tmul_zero_right _
  | add x y hx hy => rw [hx, hy, add_zero]
  | zero => rfl

/-! #### Pinched bimodules acting on `(∏ A, B)`-bimodules -/

variable {M M' : GrBimod (GrAlg.pi A) B}

/-- (Auxiliary) the bilinear map `(x, m) ↦ x ⊗ e_j m`. -/
noncomputable def pinchTensorBilin (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    pinch A i j X →ₗ[k] M →ₗ[k] inflate A i (tensor X (piece M j)) :=
  LinearMap.compl₂ (R := k) (tmulₗ X (piece M j)) (pieceProj M j)

/-- (Auxiliary) the bilinear map `(x, p) ↦ x ⊗ p`. -/
noncomputable def pinchTensorBilin' (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    X →ₗ[k] piece M j →ₗ[k] tensor (pinch A i j X) M :=
  LinearMap.compl₂ (R := k) (tmulₗ (pinch A i j X) M) pieceVal

/-- (Auxiliary) `x ⊗ m ↦ x ⊗ e_j m`. -/
noncomputable def pinchTensorHomₗ' (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    tensor (pinch A i j X) M →ₗ[k] inflate A i (tensor X (piece M j)) :=
  lift (M := pinch A i j X) (N := M) (pinchTensorBilin X M) fun a x m => by
    show tmul (M := X) (N := piece M j) (X.ract (a j) x) (pieceProj M j m) =
      tmul (M := X) (N := piece M j) x (pieceProj M j (M.lact a m))
    rw [pieceProj_lact]
    exact tmul_ract _ _ _

/-- (Auxiliary) `x ⊗ p ↦ x ⊗ p`. -/
noncomputable def pinchTensorInvₗ' (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    inflate A i (tensor X (piece M j)) →ₗ[k] tensor (pinch A i j X) M :=
  lift (M := X) (N := piece M j) (pinchTensorBilin' X M) fun b x p => by
    have := tmul_ract (M := pinch A i j X) (N := M) (GrAlg.pi.single A j b) x (pieceVal p)
    change tmul (M := pinch A i j X) (N := M) (X.ract (GrAlg.pi.single A j b j) x) (pieceVal p) =
      tmul (M := pinch A i j X) (N := M) x (M.lact (GrAlg.pi.single A j b) (pieceVal p)) at this
    rw [GrAlg.pi.single_apply_self] at this
    exact this

/-- `e_i X e_j ⊗_{∏ A} M ≅ inflate_i (X ⊗_{A_j} e_j M)`, `x ⊗ m ↦ x ⊗ e_j m` (degree `0`). -/
noncomputable def pinchTensorIso' (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    tensor (pinch A i j X) M ≅ inflate A i (tensor X (piece M j)) :=
  isoMk₀ (pinchTensorHomₗ' X M) (pinchTensorInvₗ' X M)
    (tensor_ext fun x m => by
      show tmul (M := pinch A i j X) (N := M) x (M.lact (GrAlg.pi.idem A j) m) =
        tmul (M := pinch A i j X) (N := M) x m
      rw [← tmul_ract, pinch_ract_idem])
    (tensor_ext fun x p => by
      show tmul (M := X) (N := piece M j) x (pieceProj M j (pieceVal p)) =
        tmul (M := X) (N := piece M j) x p
      rw [pieceProj_pieceVal])
    (isBimodMap_of_tmul _ (fun _ _ _ => rfl) (fun c x m => by
      show tmul (M := X) (N := piece M j) x (pieceProj M j (M.ract c m)) =
        tmul (M := X) (N := piece M j) x ((piece M j).ract c (pieceProj M j m))
      rw [pieceProj_ract]))
    (isHomogeneousOfDegree_of_tmul _ _ fun _ _ _ _ hx hm => by
      rw [add_zero]; exact tmul_mem_deg (M := X) (N := piece M j) hx (pieceProj_mem_deg hm))

@[simp] lemma pinchTensorIso'_hom_tmul (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B)
    (x : X) (m : M) :
    (pinchTensorIso' X M).hom.toLin (tmul (M := pinch A i j X) x m) =
      (tmul x (pieceProj M j m) : tensor X (piece M j)) := rfl

@[simp] lemma pinchTensorIso'_inv_tmul (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B)
    (x : X) (p : piece M j) :
    (pinchTensorIso' X M).inv.toLin (tmul x p : tensor X (piece M j)) =
      tmul (M := pinch A i j X) x (pieceVal p) := rfl

lemma pinchTensorIso'_hom_isHomogeneous (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    (pinchTensorIso' X M).hom.IsHomogeneous 0 := isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma pinchTensorIso'_inv_isHomogeneous (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    (pinchTensorIso' X M).inv.IsHomogeneous 0 := isoMk₀_inv_isHomogeneous _ _ _ _ _ _

/-- Naturality of `pinchTensorIso'` in `M`. -/
lemma pinchTensorIso'_naturality_right (X : GrBimod (A i) (A j)) (f : M ⟶ M') :
    whiskerLeft (pinch A i j X) f ≫ (pinchTensorIso' X M').hom =
      (pinchTensorIso' X M).hom ≫ inflateMap (whiskerLeft X (pieceMap f j)) :=
  tensor_hom_ext fun x m => by
    show tmul (M := X) (N := piece M' j) x (pieceProj M' j (f.toLin m)) =
      tmul (M := X) (N := piece M' j) x ((pieceMap f j).toLin (pieceProj M j m))
    rw [pieceMap_toLin_pieceProj]

/-- Naturality of `pinchTensorIso'` in `X`. -/
lemma pinchTensorIso'_naturality_left {X X' : GrBimod (A i) (A j)} (g : X ⟶ X')
    (M : GrBimod (GrAlg.pi A) B) :
    whiskerRight M (pinchMap g) ≫ (pinchTensorIso' X' M).hom =
      (pinchTensorIso' X M).hom ≫ inflateMap (whiskerRight (piece M j) g) :=
  tensor_hom_ext fun _ _ => rfl

/-- `e_i X e_j ⊗_{∏ A} inflate_j N ≅ inflate_i (X ⊗_{A_j} N)` (degree `0`). -/
noncomputable def pinchTensorInflateIso (X : GrBimod (A i) (A j)) (N : GrBimod (A j) B) :
    tensor (pinch A i j X) (inflate A j N) ≅ inflate A i (tensor X N) :=
  pinchTensorIso' X (inflate A j N) ≪≫ inflateMapIso (tensorIso (Iso.refl X) (pieceInflateIso N))

@[simp] lemma pinchTensorInflateIso_hom_tmul (X : GrBimod (A i) (A j)) (N : GrBimod (A j) B)
    (x : X) (n : N) :
    (pinchTensorInflateIso X N).hom.toLin (tmul (M := pinch A i j X) (N := inflate A j N) x n) =
      (tmul x n : tensor X N) := by
  show tmul (M := X) (N := N) x (N.lact (GrAlg.pi.idem A j j) n) = tmul (M := X) (N := N) x n
  rw [GrAlg.pi.idem_apply_self, map_one]; rfl

lemma pinchTensorInflateIso_hom_isHomogeneous (X : GrBimod (A i) (A j)) (N : GrBimod (A j) B) :
    (pinchTensorInflateIso X N).hom.IsHomogeneous 0 :=
  Hom.IsHomogeneous.comp₀ (pinchTensorIso'_hom_isHomogeneous X _)
    (inflateMap_isHomogeneous (tensorIso_hom_isHomogeneous (Hom.isHomogeneous_id X)
      (pieceInflateIso_hom_isHomogeneous N)))

lemma pinchTensorInflateIso_inv_isHomogeneous (X : GrBimod (A i) (A j)) (N : GrBimod (A j) B) :
    (pinchTensorInflateIso X N).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (pinchTensorInflateIso_hom_isHomogeneous X N)

/-- `e_i X e_j ⊗_{∏ A} inflate_{j'} N = 0` for `j ≠ j'`. -/
lemma isZero_tensor_pinch_inflate {j' : ι} (h : j ≠ j') (X : GrBimod (A i) (A j))
    (N : GrBimod (A j') B) : IsZero (tensor (pinch A i j X) (inflate A j' N)) :=
  IsZero.of_iso ((inflateFunctor A B i).map_isZero
    (isZero_tensor_right X (isZero_piece_inflate N h))) (pinchTensorIso' X (inflate A j' N))

end PinchTensor

/-! ### Weight pieces: compatibilities -/

section PieceCompat

variable {i j : ι}

/-- (Auxiliary) `m ⊗ n ↦ e_i m ⊗ n`, `M ⊗_B N → e_i M ⊗_B N`. -/
noncomputable def pieceTensorAuxₗ (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (i : ι) :
    tensor M N →ₗ[k] tensor (piece M i) N :=
  lift ((tmulₗ (piece M i) N).comp (pieceProj M i)) fun b m n => by
    simp only [LinearMap.comp_apply, tmulₗ_apply, pieceProj_ract]
    exact tmul_ract _ _ _

@[simp] lemma pieceTensorAuxₗ_tmul (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (m : M) (n : N) :
    pieceTensorAuxₗ M N i (tmul m n) = tmul (pieceProj M i m) n := rfl

/-- (Auxiliary) `p ⊗ n ↦ p ⊗ n`, `e_i M ⊗_B N → M ⊗_B N`. -/
noncomputable def pieceTensorIncₗ (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (i : ι) :
    tensor (piece M i) N →ₗ[k] tensor M N :=
  lift ((tmulₗ M N).comp pieceVal) fun b p n => by
    simp only [LinearMap.comp_apply, tmulₗ_apply, pieceVal_ract]
    exact tmul_ract _ _ _

@[simp] lemma pieceTensorIncₗ_tmul (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (p : piece M i)
    (n : N) : pieceTensorIncₗ M N i (tmul p n) = tmul (pieceVal p) n := rfl

lemma pieceTensorIncₗ_comp_auxₗ (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) :
    pieceTensorIncₗ M N i ∘ₗ pieceTensorAuxₗ M N i = (tensor M N).lact (GrAlg.pi.idem A i) :=
  tensor_ext fun _ _ => rfl

lemma pieceTensorAuxₗ_mem_deg {M : GrBimod (GrAlg.pi A) B} {N : GrBimod B C} {d : ℤ}
    {w : tensor M N} (hw : w ∈ (tensor M N).deg d) :
    pieceTensorAuxₗ M N i w ∈ (tensor (piece M i) N).deg d := by
  refine tensor_deg_induction
    (motive := fun w => pieceTensorAuxₗ M N i w ∈ (tensor (piece M i) N).deg d) ?_ ?_ ?_ ?_ hw
  · intro a b m n hm hn h
    rw [pieceTensorAuxₗ_tmul]
    exact tmul_mem_deg' (pieceProj_mem_deg hm) hn h
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Right tensoring acts piecewise: `e_i (M ⊗_B N) ≅ (e_i M) ⊗_B N` (degree `0`). -/
noncomputable def pieceTensorIso (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (i : ι) :
    piece (tensor M N) i ≅ tensor (piece M i) N :=
  isoMk₀ (pieceTensorAuxₗ M N i ∘ₗ pieceVal) (pieceProj (tensor M N) i ∘ₗ pieceTensorIncₗ M N i)
    (LinearMap.ext fun z => piece_ext (by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, pieceVal_pieceProj]
      rw [← LinearMap.comp_apply (pieceTensorIncₗ M N i), pieceTensorIncₗ_comp_auxₗ,
        pieceVal_eq_lact_idem, pieceVal_eq_lact_idem]))
    (tensor_ext fun p n => by
      show pieceTensorAuxₗ M N i (tmul (M.lact (GrAlg.pi.idem A i) (pieceVal p)) n) = tmul p n
      rw [pieceVal_eq_lact_idem, pieceTensorAuxₗ_tmul, pieceProj_pieceVal])
    ⟨fun b z => by
      show pieceTensorAuxₗ M N i ((tensor M N).lact (GrAlg.pi.single A i b) (pieceVal z)) =
        (tensor (piece M i) N).lact b (pieceTensorAuxₗ M N i (pieceVal z))
      rw [← LinearMap.comp_apply (pieceTensorAuxₗ M N i),
        ← LinearMap.comp_apply ((tensor (piece M i) N).lact b)]
      congr 1
      refine tensor_ext fun m n => ?_
      show tmul (pieceProj M i (M.lact (GrAlg.pi.single A i b) m)) n =
        tmul ((piece M i).lact b (pieceProj M i m)) n
      rw [pieceProj_lact, GrAlg.pi.single_apply_self],
     fun c z => by
      show pieceTensorAuxₗ M N i ((tensor M N).ract c (pieceVal z)) =
        (tensor (piece M i) N).ract c (pieceTensorAuxₗ M N i (pieceVal z))
      rw [← LinearMap.comp_apply (pieceTensorAuxₗ M N i),
        ← LinearMap.comp_apply ((tensor (piece M i) N).ract c)]
      congr 1
      exact tensor_ext fun m n => rfl⟩
    (fun d z hz => by
      rw [add_zero]
      exact pieceTensorAuxₗ_mem_deg hz)

@[simp] lemma pieceTensorIso_hom_tmul (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (m : M)
    (n : N) (h : tmul m n ∈ pieceSub (tensor M N) i) :
    (pieceTensorIso M N i).hom.toLin (pieceMk (tmul m n) h) = tmul (pieceProj M i m) n := rfl

@[simp] lemma pieceVal_pieceTensorIso_inv_tmul (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C)
    (p : piece M i) (n : N) :
    pieceVal ((pieceTensorIso M N i).inv.toLin (tmul p n)) = tmul (pieceVal p) n := by
  show (tensor M N).lact _ (tmul (pieceVal p) n) = _
  rw [tensor_lact_tmul, pieceVal_eq_lact_idem]

lemma pieceTensorIso_hom_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (i : ι) :
    (pieceTensorIso M N i).hom.IsHomogeneous 0 := isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma pieceTensorIso_inv_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (N : GrBimod B C) (i : ι) :
    (pieceTensorIso M N i).inv.IsHomogeneous 0 := isoMk₀_inv_isHomogeneous _ _ _ _ _ _

/-- Naturality of `pieceTensorIso` in `M` and `N`. -/
lemma pieceTensorIso_naturality {M M' : GrBimod (GrAlg.pi A) B} {N N' : GrBimod B C}
    (f : M ⟶ M') (g : N ⟶ N') (i : ι) :
    pieceMap (tensorHom f g) i ≫ (pieceTensorIso M' N' i).hom =
      (pieceTensorIso M N i).hom ≫ tensorHom (pieceMap f i) g := by
  have h : tensorHom (pieceMap f i) g ≫ (pieceTensorIso M' N' i).inv =
      (pieceTensorIso M N i).inv ≫ pieceMap (tensorHom f g) i :=
    tensor_hom_ext fun p n => piece_ext (by
      simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap,
        pieceVal_pieceTensorIso_inv_tmul, tensorHom_toLin_tmul])
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, h]

/-- `e_i (M{t}) = (e_i M){t}` (identity map, degree `0`). -/
noncomputable def pieceShiftIso (M : GrBimod (GrAlg.pi A) B) (t : ℤ) (i : ι) :
    piece (M.shift t) i ≅ (piece M i).shift t :=
  isoMk₀ LinearMap.id LinearMap.id rfl rfl ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ _ hx => by rw [add_zero]; exact hx)

@[simp] lemma pieceShiftIso_hom_toLin (M : GrBimod (GrAlg.pi A) B) (t : ℤ) (i : ι) :
    (pieceShiftIso M t i).hom.toLin = LinearMap.id := rfl

@[simp] lemma pieceShiftIso_inv_toLin (M : GrBimod (GrAlg.pi A) B) (t : ℤ) (i : ι) :
    (pieceShiftIso M t i).inv.toLin = LinearMap.id := rfl

lemma pieceShiftIso_hom_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (t : ℤ) (i : ι) :
    (pieceShiftIso M t i).hom.IsHomogeneous 0 := isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma pieceShiftIso_inv_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (t : ℤ) (i : ι) :
    (pieceShiftIso M t i).inv.IsHomogeneous 0 := isoMk₀_inv_isHomogeneous _ _ _ _ _ _

lemma pieceShiftIso_naturality {M M' : GrBimod (GrAlg.pi A) B} (f : M ⟶ M') (t : ℤ) (i : ι) :
    pieceMap (shiftMap f t) i ≫ (pieceShiftIso M' t i).hom =
      (pieceShiftIso M t i).hom ≫ shiftMap (pieceMap f i) t := rfl

section DirectSum

variable {S : Type} [Fintype S] [DecidableEq S] (M : S → GrBimod (GrAlg.pi A) B) (i : ι)

/-- (Auxiliary) `e_i (⨁ M) → ⨁ e_i M`. -/
noncomputable def pieceDirectSumHomₗ : piece (directSum M) i →ₗ[k] directSum fun s => piece (M s) i :=
  LinearMap.pi fun s => pieceProj (M s) i ∘ₗ LinearMap.proj s ∘ₗ pieceVal

/-- (Auxiliary) `⨁ e_i M → e_i (⨁ M)`. -/
noncomputable def pieceDirectSumInvₗ : (directSum fun s => piece (M s) i) →ₗ[k] piece (directSum M) i :=
  pieceProj (directSum M) i ∘ₗ LinearMap.pi fun s => pieceVal ∘ₗ LinearMap.proj s

/-- `e_i (⨁_s M_s) ≅ ⨁_s e_i M_s` (degree `0`). -/
noncomputable def pieceDirectSumIso : piece (directSum M) i ≅ directSum fun s => piece (M s) i :=
  isoMk₀ (pieceDirectSumHomₗ M i) (pieceDirectSumInvₗ M i)
    (LinearMap.ext fun z => piece_ext (funext fun s => by
      have h : (M s).lact (GrAlg.pi.idem A i) ((pieceVal z : ∀ s, M s) s) =
          (pieceVal z : ∀ s, M s) s := congrFun (pieceVal_eq_lact_idem z) s
      show (M s).lact (GrAlg.pi.idem A i) ((M s).lact (GrAlg.pi.idem A i)
        ((pieceVal z : ∀ s, M s) s)) = (pieceVal z : ∀ s, M s) s
      rw [h, h]))
    (LinearMap.ext fun y => funext fun s => piece_ext (by
      show (M s).lact (GrAlg.pi.idem A i) ((M s).lact (GrAlg.pi.idem A i)
        (pieceVal ((y : ∀ s, piece (M s) i) s))) = pieceVal ((y : ∀ s, piece (M s) i) s)
      rw [pieceVal_eq_lact_idem, pieceVal_eq_lact_idem]))
    ⟨fun b z => funext fun s => piece_ext (by
      show (M s).lact (GrAlg.pi.idem A i) ((M s).lact (GrAlg.pi.single A i b)
          ((pieceVal z : ∀ s, M s) s)) =
        (M s).lact (GrAlg.pi.single A i b) ((M s).lact (GrAlg.pi.idem A i)
          ((pieceVal z : ∀ s, M s) s))
      rw [← lact_mul_apply, ← lact_mul_apply, mul_comm]),
     fun c z => funext fun s => piece_ext (by
      show (M s).lact (GrAlg.pi.idem A i) ((M s).ract c ((pieceVal z : ∀ s, M s) s)) =
        (M s).ract c ((M s).lact (GrAlg.pi.idem A i) ((pieceVal z : ∀ s, M s) s))
      exact (M s).lact_ract _ _ _)⟩
    (fun d z hz => by
      rw [add_zero]
      refine (mem_directSum_deg _).2 fun s => pieceProj_mem_deg ?_
      exact (mem_directSum_deg _).1 hz s)

@[simp] lemma pieceVal_pieceDirectSumIso_hom (z : piece (directSum M) i) (s : S) :
    pieceVal (((pieceDirectSumIso M i).hom.toLin z : ∀ s, piece (M s) i) s) =
      (pieceVal z : ∀ s, M s) s := by
  have := congrFun (pieceVal_eq_lact_idem z) s
  exact this

@[simp] lemma pieceVal_pieceDirectSumIso_inv (y : directSum fun s => piece (M s) i) (s : S) :
    (pieceVal ((pieceDirectSumIso M i).inv.toLin y) : ∀ s, M s) s =
      pieceVal ((y : ∀ s, piece (M s) i) s) :=
  pieceVal_eq_lact_idem _

lemma pieceDirectSumIso_hom_isHomogeneous : (pieceDirectSumIso M i).hom.IsHomogeneous 0 :=
  isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma pieceDirectSumIso_inv_isHomogeneous : (pieceDirectSumIso M i).inv.IsHomogeneous 0 :=
  isoMk₀_inv_isHomogeneous _ _ _ _ _ _

lemma pieceDirectSumIso_naturality {M' : S → GrBimod (GrAlg.pi A) B} (f : ∀ s, M s ⟶ M' s) :
    pieceMap (directSumMap f) i ≫ (pieceDirectSumIso M' i).hom =
      (pieceDirectSumIso M i).hom ≫ directSumMap (fun s => pieceMap (f s) i) :=
  hom_ext_apply fun z => funext fun s => piece_ext (by
    simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceDirectSumIso_hom,
      directSumMap_toLin_apply, pieceVal_pieceMap])

end DirectSum

/-- `e_i (e_i X e_j ⊗_{∏ A} M) ≅ X ⊗_{A_j} e_j M` (degree `0`). -/
noncomputable def piecePinchTensorIso (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B) :
    piece (tensor (pinch A i j X) M) i ≅ tensor X (piece M j) :=
  (pieceFunctor A B i).mapIso (pinchTensorIso' X M) ≪≫ pieceInflateIso _

lemma piecePinchTensorIso_hom_isHomogeneous (X : GrBimod (A i) (A j))
    (M : GrBimod (GrAlg.pi A) B) : (piecePinchTensorIso X M).hom.IsHomogeneous 0 :=
  Hom.IsHomogeneous.comp₀ (pieceMap_isHomogeneous (pinchTensorIso'_hom_isHomogeneous X M))
    (pieceInflateIso_hom_isHomogeneous _)

lemma piecePinchTensorIso_inv_isHomogeneous (X : GrBimod (A i) (A j))
    (M : GrBimod (GrAlg.pi A) B) : (piecePinchTensorIso X M).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (piecePinchTensorIso_hom_isHomogeneous X M)

@[simp] lemma piecePinchTensorIso_hom_apply (X : GrBimod (A i) (A j)) (M : GrBimod (GrAlg.pi A) B)
    (z : piece (tensor (pinch A i j X) M) i) :
    (piecePinchTensorIso X M).hom.toLin z = (pinchTensorIso' X M).hom.toLin (pieceVal z) := by
  show pieceVal ((pieceMap (pinchTensorIso' X M).hom i).toLin z) = _
  rw [pieceVal_pieceMap]

/-- `e_{i'} (e_i X e_j ⊗_{∏ A} M) = 0` for `i' ≠ i`. -/
lemma isZero_piece_tensor_pinch {i' : ι} (h : i' ≠ i) (X : GrBimod (A i) (A j))
    (M : GrBimod (GrAlg.pi A) B) : IsZero (piece (tensor (pinch A i j X) M) i') :=
  IsZero.of_iso (isZero_piece_inflate _ h) ((pieceFunctor A B i').mapIso (pinchTensorIso' X M))

end PieceCompat

/-! ### The unit -/

section Regular

variable (A)

/-- The unit bimodule of `∏ A` is the direct sum of the pinched unit bimodules:
`∏ A ≅ ⨁_i e_i A_i e_i`, `a ↦ (a i)_i` (degree `0`). -/
noncomputable def regularPiIso :
    regular' (GrAlg.pi A) ≅ directSum (fun i => pinch A i i (regular' (A i))) :=
  isoMk₀ LinearMap.id LinearMap.id rfl rfl ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun d x hx => by
      rw [add_zero]
      exact (mem_directSum_deg _).2 fun i => GrAlg.pi.mem_deg.1 hx i)

lemma regularPiIso_hom_isHomogeneous : (regularPiIso A).hom.IsHomogeneous 0 :=
  isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma regularPiIso_inv_isHomogeneous : (regularPiIso A).inv.IsHomogeneous 0 :=
  isoMk₀_inv_isHomogeneous _ _ _ _ _ _

variable {A}

@[simp] lemma regularPiIso_hom_apply (a : GrAlg.pi A) (i : ι) :
    ((regularPiIso A).hom.toLin a : ∀ i, A i) i = a i := rfl

@[simp] lemma regularPiIso_inv_apply (y : directSum (fun i => pinch A i i (regular' (A i)))) (i : ι) :
    ((regularPiIso A).inv.toLin y : GrAlg.pi A) i = (y : ∀ i, A i) i := rfl

/-- The `i`-th component of `regularPiIso` is `a ↦ a i`. -/
@[simp] lemma regularPiIso_hom_π_apply (i : ι) (a : GrAlg.pi A) :
    ((regularPiIso A).hom ≫ directSumπ _ i).toLin a = a i := rfl

/-- The `i`-th inclusion into `regular' (∏ A)` is `b ↦ single i b`. -/
@[simp] lemma ι_regularPiIso_inv_apply (i : ι) (b : A i) :
    (directSumι _ i ≫ (regularPiIso A).inv).toLin b = GrAlg.pi.single A i b := rfl

end Regular

/-! ### Matrix entries between direct sums of pinched bimodules -/

/-- The entry `(s, t)` of a morphism `⨁_s e_{a s} X_s e_{b s} ⟶ ⨁_t e_{c t} Y_t e_{d t}`
vanishes unless `a s = c t` and `b s = d t`. -/
lemma directSumEntry_pinch_eq_zero {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] {a b : S → ι} {c d : T → ι} {X : ∀ s, GrBimod (A (a s)) (A (b s))}
    {Y : ∀ t, GrBimod (A (c t)) (A (d t))}
    (f : directSum (fun s => pinch A (a s) (b s) (X s)) ⟶
      directSum (fun t => pinch A (c t) (d t) (Y t)))
    {s : S} {t : T} (h : ¬ (a s = c t ∧ b s = d t)) : directSumEntry f s t = 0 :=
  pinch_hom_eq_zero h _

/-- A morphism between direct sums of pinched bimodules is the sum of its entries over the
pairs `(s, t)` with matching indices. -/
lemma eq_sum_pinch_entries {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] {a b : S → ι} {c d : T → ι} {X : ∀ s, GrBimod (A (a s)) (A (b s))}
    {Y : ∀ t, GrBimod (A (c t)) (A (d t))}
    (f : directSum (fun s => pinch A (a s) (b s) (X s)) ⟶
      directSum (fun t => pinch A (c t) (d t) (Y t))) :
    f = ∑ s, ∑ t, if a s = c t ∧ b s = d t then
      directSumπ (fun s => pinch A (a s) (b s) (X s)) s ≫ directSumEntry f s t ≫
        directSumι (fun t => pinch A (c t) (d t) (Y t)) t else 0 := by
  conv_lhs => rw [eq_directSumOfMatrix f]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rfl
  · rw [directSumEntry_pinch_eq_zero f h, zero_comp, comp_zero]

end GrBimod

end CatSW
