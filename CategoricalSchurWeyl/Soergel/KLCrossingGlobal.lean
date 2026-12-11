/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLCrossingDiag
public import CategoricalSchurWeyl.Soergel.KLCrossingDown
public import CategoricalSchurWeyl.Soergel.VmnGlobal

/-!
# The global crossings `𝕍_{m,n}(τ_ij)` (paper, §5.2)

We assemble the local crossings of `KLCrossing*.lean` into 2-morphisms
`tauGlobal i j : Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i`.

* `shift2 φ` : the grading-shifted version of a 2-morphism `φ : X ≫ Y ⟶ X' ≫ Y'`
  (`X{s} ≫ Y{t} ⟶ X'{s'} ≫ Y'{t'}`, the same map on elements).
* `crossLocal s1 s2 s3 s4 : S ⟶ T` : the local crossing of the appropriate case
  (`|i-j| > 1`: `crossFar`, `j = i+1`: `crossUp`, `j = i-1`: `crossDown`, `i = j`: `crossDiag`),
  and `crossShift` its shifted version `E_i(μ+α_j){…} ≫ E_j(μ){…} ⟶ E_j(μ+α_i){…} ≫ E_i(μ){…}`.
* `incl s1 s2` / `proj s1 s2` : the inclusion / projection of the summand
  `e_{μij} (E_i(μj) ⊗ E_j(μ)) e_μ` of `Ebimod i ≫ Ebimod j` (a composable pair of steps
  `μ → μj = μ+α_j → μij = μj+α_i`).
* `Sq i j` : the "squares" `(μ, μi, μj, μij)` with the four steps; `tauGlobal i j` is the sum over
  squares of `proj ≫ pinchMap (crossShift) ≫ incl`.  Its matrix: the entry from the summand
  `(μ → μj → μij)` to the summand `(μ → μi → μij)` is the pinched local crossing, all other
  entries vanish; if `μ + α_i` is not a weak composition the summand is killed
  (`incl_tauGlobal`, `incl_tauGlobal_eq_zero`).
* `tauGlobal_isHomogeneous` : `tauGlobal i j` is homogeneous of degree `-a_ij`.
* `hom_ext_incl` : 2-morphisms out of `Ebimod i ≫ Ebimod j` are determined by their restrictions
  to the summands `incl s1 s2`.
* Weight-local description: `tauGlobal_piece`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open WeakComp GrBimod

/-! ### Grading shifts of 2-morphisms between composites -/

section Shift

variable {k : Type u} [CommRing k] {A B C : GrAlg k}

/-- The grading shift `X{s}` of a 1-morphism of `GrAlg k`. -/
noncomputable abbrev sh (X : A ⟶ B) (s : ℤ) : A ⟶ B := GrBimod.shift X s

/-- `X{s} ≫ Y{t} ≅ X ≫ Y` (the identity on elements). -/
noncomputable def shTensorIso (X : A ⟶ B) (Y : B ⟶ C) (s t : ℤ) :
    sh X s ≫ sh Y t ≅ X ≫ Y :=
  GrBimod.tensorIso (GrBimod.shiftIso X s) (GrBimod.shiftIso Y t)

lemma shTensorIso_hom_toLin (X : A ⟶ B) (Y : B ⟶ C) (s t : ℤ) :
    (shTensorIso X Y s t).hom.toLin = (LinearMap.id : (X ≫ Y).carrier →ₗ[k] (X ≫ Y).carrier) :=
  tensor_ext fun _ _ => rfl

lemma shTensorIso_inv_toLin (X : A ⟶ B) (Y : B ⟶ C) (s t : ℤ) :
    (shTensorIso X Y s t).inv.toLin = (LinearMap.id : (X ≫ Y).carrier →ₗ[k] (X ≫ Y).carrier) :=
  tensor_ext fun _ _ => rfl

lemma shTensorIso_hom_isHomogeneous (X : A ⟶ B) (Y : B ⟶ C) (s t : ℤ) :
    (shTensorIso X Y s t).hom.IsHomogeneous (s + t) :=
  tensorHom_isHomogeneous (shiftIso_hom_isHomogeneous X s) (shiftIso_hom_isHomogeneous Y t)

lemma shTensorIso_inv_isHomogeneous (X : A ⟶ B) (Y : B ⟶ C) (s t : ℤ) :
    (shTensorIso X Y s t).inv.IsHomogeneous (-(s + t)) := by
  rw [neg_add]
  exact tensorHom_isHomogeneous (shiftIso_inv_isHomogeneous X s) (shiftIso_inv_isHomogeneous Y t)

variable {B' B'' : GrAlg k} {X : A ⟶ B} {Y : B ⟶ C} {X' : A ⟶ B'} {Y' : B' ⟶ C}
  {X'' : A ⟶ B''} {Y'' : B'' ⟶ C}

/-- The grading-shifted version `X{s} ≫ Y{t} ⟶ X'{s'} ≫ Y'{t'}` of `φ : X ≫ Y ⟶ X' ≫ Y'`
(the same map on elements). -/
noncomputable def shift2 (s t s' t' : ℤ) (φ : X ≫ Y ⟶ X' ≫ Y') :
    sh X s ≫ sh Y t ⟶ sh X' s' ≫ sh Y' t' :=
  (shTensorIso X Y s t).hom ≫ φ ≫ (shTensorIso X' Y' s' t').inv

lemma shift2_toLin (s t s' t' : ℤ) (φ : X ≫ Y ⟶ X' ≫ Y') (z : (sh X s ≫ sh Y t).carrier) :
    (shift2 s t s' t' φ).toLin z = φ.toLin z := by
  change (shTensorIso X' Y' s' t').inv.toLin (φ.toLin ((shTensorIso X Y s t).hom.toLin z)) =
    φ.toLin z
  have h1 := LinearMap.congr_fun (shTensorIso_hom_toLin X Y s t) z
  have h2 := LinearMap.congr_fun (shTensorIso_inv_toLin X' Y' s' t') (φ.toLin z)
  exact (congrArg _ (congrArg φ.toLin h1)).trans h2

lemma shift2_comp (s t s' t' s'' t'' : ℤ) (φ : X ≫ Y ⟶ X' ≫ Y') (ψ : X' ≫ Y' ⟶ X'' ≫ Y'') :
    shift2 s t s' t' φ ≫ shift2 s' t' s'' t'' ψ = shift2 s t s'' t'' (φ ≫ ψ) := by
  simp [shift2]

lemma shift2_id (s t : ℤ) : shift2 s t s t (𝟙 (X ≫ Y)) = 𝟙 _ := by
  simp [shift2]

lemma shift2_add (s t s' t' : ℤ) (φ ψ : X ≫ Y ⟶ X' ≫ Y') :
    shift2 s t s' t' (φ + ψ) = shift2 s t s' t' φ + shift2 s t s' t' ψ := by
  simp [shift2]

lemma shift2_sub (s t s' t' : ℤ) (φ ψ : X ≫ Y ⟶ X' ≫ Y') :
    shift2 s t s' t' (φ - ψ) = shift2 s t s' t' φ - shift2 s t s' t' ψ := by
  simp [shift2]

lemma shift2_zero (s t s' t' : ℤ) : shift2 s t s' t' (0 : X ≫ Y ⟶ X' ≫ Y') = 0 := by
  simp [shift2]

lemma shift2_isHomogeneous (s t s' t' : ℤ) {φ : X ≫ Y ⟶ X' ≫ Y'} {d : ℤ}
    (hφ : φ.IsHomogeneous d) : (shift2 s t s' t' φ).IsHomogeneous (s + t + d - (s' + t')) := by
  have := ((shTensorIso_hom_isHomogeneous X Y s t).comp hφ).comp
    (shTensorIso_inv_isHomogeneous X' Y' s' t')
  rwa [← sub_eq_add_neg] at this

lemma shift2_whiskerRight (s t : ℤ) {X₁ X₂ : A ⟶ B} (f : X₁ ⟶ X₂) :
    shift2 s t s t (f ▷ Y) =
      ((GrBimod.shiftIso X₁ s).hom ≫ f ≫ (GrBimod.shiftIso X₂ s).inv) ▷ sh Y t := by
  apply GrBimod.hom_ext
  apply tensor_ext
  intro x y
  rfl

lemma shift2_whiskerLeft (s t : ℤ) {Y₁ Y₂ : B ⟶ C} (g : Y₁ ⟶ Y₂) :
    shift2 s t s t (X ◁ g) =
      sh X s ◁ ((GrBimod.shiftIso Y₁ t).hom ≫ g ≫ (GrBimod.shiftIso Y₂ t).inv) := by
  apply GrBimod.hom_ext
  apply tensor_ext
  intro x y
  rfl

end Shift

/-! ### The local crossing of each case, with the paper's grading shifts -/

section LocalCross

variable {n m : ℕ} {i j : Fin n} {μ μi μj μij : WeakComp n m}

lemma _root_.CatSW.GrBimod.Hom.IsHomogeneous.of_deg_eq {k : Type u} [CommRing k] {A B : GrAlg k}
    {M N : GrBimod A B} {f : M ⟶ N} {d d' : ℤ} (h : f.IsHomogeneous d) (hd : d = d') :
    f.IsHomogeneous d' := hd ▸ h

/-- The generalized Cartan matrix of `𝔰𝔩_{n+1}`: `a_ii = 2`, `a_ij = -1` if `|i - j| = 1`,
`a_ij = 0` otherwise. -/
def cartan (i j : Fin n) : ℤ :=
  if i = j then 2 else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then -1 else 0

lemma eq_of_not_cases (hfar : ¬ ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)) (hup : ¬ (j : ℕ) = i + 1)
    (hdown : ¬ (i : ℕ) = j + 1) : i = j :=
  Fin.ext (by omega)

variable (k : Type u) [CommRing k] [IsDomain k]

/-- **The local crossing** `𝕍(τ_ij 1_μ) : E_i(μ+α_j) ⊗ E_j(μ) ⟶ E_j(μ+α_i) ⊗ E_i(μ)`
(unshifted), according to the four cases of §5.2: `crossFar` (`|i-j| > 1`), `crossUp`
(`j = i+1`), `crossDown` (`j = i-1`), `crossDiag` (`i = j`; then `μ + α_j = μ + α_i`). -/
noncomputable def crossLocal (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) : CatSW.Bim k μj μij ≫ CatSW.Bim k μ μj ⟶ CatSW.Bim k μi μij ≫ CatSW.Bim k μ μi :=
  if hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i then KLCross.crossFar s1 s2 s3 s4 hfar
  else if hup : (j : ℕ) = i + 1 then KLCross.crossUp s1 s2 s3 s4 hup
  else if hdown : (i : ℕ) = j + 1 then KLCross.crossDown s1 s2 s3 s4 hdown
  else
    KLCross.crossDiag (i := i) ((eq_of_not_cases hfar hup hdown).symm ▸ s1 : CatSW.StepRel i μ μj) s2 ≫
      eqToHom (by
        rw [Vmn.StepRel.right_unique ((eq_of_not_cases hfar hup hdown).symm ▸ s1 : CatSW.StepRel i μ μj) s3])

variable {k}

lemma crossLocal_far (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    crossLocal k s1 s2 s3 s4 = KLCross.crossFar s1 s2 s3 s4 hfar := dite_eq_left hfar

lemma crossLocal_up (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) (hup : (j : ℕ) = i + 1) :
    crossLocal k s1 s2 s3 s4 = KLCross.crossUp s1 s2 s3 s4 hup := by
  rw [crossLocal, dite_eq_right (by omega), dite_eq_left hup]

lemma crossLocal_down (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) (hdown : (i : ℕ) = j + 1) :
    crossLocal k s1 s2 s3 s4 = KLCross.crossDown s1 s2 s3 s4 hdown := by
  rw [crossLocal, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hdown]

lemma crossLocal_diag (s1 : CatSW.StepRel i μ μi) (s2 : CatSW.StepRel i μi μij) :
    crossLocal k s1 s2 s1 s2 = KLCross.crossDiag s1 s2 := by
  rw [crossLocal, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  simp

/-- The shifted local crossing
`E_i(μ+α_j){(μ+α_j)_{i+1}-1} ≫ E_j(μ){μ_{j+1}-1} ⟶ E_j(μ+α_i){(μ+α_i)_{j+1}-1} ≫ E_i(μ){μ_{i+1}-1}`
(the same map on elements as `crossLocal`). -/
noncomputable def crossShift (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) : Ep k i μj μij ≫ Ep k j μ μj ⟶ Ep k j μi μij ≫ Ep k i μ μi :=
  shift2 (X := CatSW.Bim k μj μij) (Y := CatSW.Bim k μ μj) (X' := CatSW.Bim k μi μij)
    (Y' := CatSW.Bim k μ μi) ((μj.1 i.succ : ℤ) - 1) ((μ.1 j.succ : ℤ) - 1)
    ((μi.1 j.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1) (crossLocal k s1 s2 s3 s4)

lemma crossShift_toLin (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij) (s3 : CatSW.StepRel i μ μi)
    (s4 : CatSW.StepRel j μi μij) (z : (Ep k i μj μij ≫ Ep k j μ μj).carrier) :
    (crossShift s1 s2 s3 s4).toLin z = (crossLocal k s1 s2 s3 s4).toLin z :=
  shift2_toLin _ _ _ _ _ z

/-- **Degree of the crossing** (paper §7.1): with the paper's shifts `E_i(μ){μ_{i+1}-1}`, the local
crossing is homogeneous of degree `-a_ij`. -/
lemma crossShift_isHomogeneous (s1 : CatSW.StepRel j μ μj) (s2 : CatSW.StepRel i μj μij)
    (s3 : CatSW.StepRel i μ μi) (s4 : CatSW.StepRel j μi μij) :
    (crossShift (k := k) s1 s2 s3 s4).IsHomogeneous (-cartan i j) := by
  unfold crossShift
  by_cases hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i
  · have h := shift2_isHomogeneous ((μj.1 i.succ : ℤ) - 1) ((μ.1 j.succ : ℤ) - 1)
      ((μi.1 j.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1) (KLCross.crossFar_isHomogeneous (k := k)
        s1 s2 s3 s4 hfar)
    rw [← crossLocal_far s1 s2 s3 s4 hfar] at h
    have e1 := s1.part_eq i.succ (by simp; omega) (by simp; omega)
    have e2 := s3.part_eq j.succ (by simp; omega) (by simp; omega)
    have hc : cartan i j = 0 := by
      unfold cartan
      split_ifs with h1 h2 <;> first | rfl | (subst h1; omega) | omega
    exact h.of_deg_eq (by rw [hc, e1, e2]; ring)
  by_cases hup : (j : ℕ) = i + 1
  · have h := shift2_isHomogeneous ((μj.1 i.succ : ℤ) - 1) ((μ.1 j.succ : ℤ) - 1)
      ((μi.1 j.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1) (KLCross.crossUp_isHomogeneous (k := k)
        s1 s2 s3 s4 hup)
    rw [← crossLocal_up s1 s2 s3 s4 hup] at h
    have hij : i.succ = j.castSucc := Fin.ext (by simp; omega)
    have e1 : μj.1 i.succ = μ.1 i.succ + 1 := by rw [hij]; exact s1.1
    have e2 := s3.part_eq j.succ (by simp; omega) (by simp; omega)
    have hc : cartan i j = -1 := by
      unfold cartan
      split_ifs with h1 h2 <;> first | rfl | (subst h1; omega) | omega
    exact h.of_deg_eq (by rw [hc, e1, e2]; push_cast; ring)
  by_cases hdown : (i : ℕ) = j + 1
  · have h := shift2_isHomogeneous ((μj.1 i.succ : ℤ) - 1) ((μ.1 j.succ : ℤ) - 1)
      ((μi.1 j.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1) (KLCross.crossDown_isHomogeneous (k := k)
        s1 s2 s3 s4 hdown)
    rw [← crossLocal_down s1 s2 s3 s4 hdown] at h
    have e1 := s1.part_eq i.succ (by simp; omega) (by simp; omega)
    have e2 : μi.1 j.succ = μ.1 j.succ + 1 := KLCross.down_card_mui s3 hdown
    have hc : cartan i j = -1 := by
      unfold cartan
      split_ifs with h1 h2 <;> first | rfl | (subst h1; omega) | omega
    exact h.of_deg_eq (by rw [hc, e1, e2]; push_cast; ring)
  · obtain rfl := eq_of_not_cases hfar hup hdown
    obtain rfl := Vmn.StepRel.right_unique s1 s3
    have h := shift2_isHomogeneous ((μj.1 i.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1)
      ((μj.1 i.succ : ℤ) - 1) ((μ.1 i.succ : ℤ) - 1) (KLCross.crossDiag_isHomogeneous (k := k)
        s1 s2)
    rw [← crossLocal_diag s1 s2] at h
    have hc : cartan i i = 2 := by unfold cartan; simp
    exact h.of_deg_eq (by rw [hc]; ring)

end LocalCross

/-! ### The summands of `Ebimod i ≫ Ebimod j` -/

section TensorSum

variable {k : Type u} [CommRing k] {A B C : GrAlg k} {κ : Type*}

lemma tensorHom_sum_left {M M' : GrBimod A B} {N N' : GrBimod B C} (s : Finset κ)
    (f : κ → (M ⟶ M')) (g : N ⟶ N') :
    tensorHom (∑ p ∈ s, f p) g = ∑ p ∈ s, tensorHom (f p) g :=
  map_sum (AddMonoidHom.mk' (fun f => tensorHom f g) (fun a b => by simp)) f s

lemma tensorHom_sum_right {M M' : GrBimod A B} {N N' : GrBimod B C} (s : Finset κ)
    (f : M ⟶ M') (g : κ → (N ⟶ N')) :
    tensorHom f (∑ p ∈ s, g p) = ∑ p ∈ s, tensorHom f (g p) :=
  map_sum (AddMonoidHom.mk' (fun g => tensorHom f g) (fun a b => by simp)) g s

end TensorSum

section Summands

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The inclusion of the summand `p` of `Ebimod i`. -/
noncomputable abbrev ιE (i : Fin n) (p : Step n m i) :
    pin (RL k n m) p.1.2 p.1.1 (Ep k i p.1.1 p.1.2) ⟶ Ebimod k m i :=
  ιs (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) p

/-- The projection onto the summand `p` of `Ebimod i`. -/
noncomputable abbrev πE (i : Fin n) (p : Step n m i) :
    Ebimod k m i ⟶ pin (RL k n m) p.1.2 p.1.1 (Ep k i p.1.1 p.1.2) :=
  πs (A := RL k n m) (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => Ep k i p.1.1 p.1.2) p

variable {i j : Fin n} {μ μj μij μ' μj' μij' : WeakComp n m}

/-- The inclusion of the summand `e_{μij} (E_i(μj){…} ⊗ E_j(μ){…}) e_μ` of `Ebimod i ≫ Ebimod j`,
for a composable pair of steps `μ → μj = μ+α_j → μij = μj+α_i`. -/
noncomputable def incl (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    pin (RL k n m) μij μ (Ep k i μj μij ≫ Ep k j μ μj) ⟶ Ebimod k m i ≫ Ebimod k m j :=
  (pinchTensorIso (A := RL k n m) (Ep k i μj μij) (Ep k j μ μj)).inv ≫
    tensorHom (ιE (k := k) i ⟨(μj, μij), s2⟩) (ιE (k := k) j ⟨(μ, μj), s1⟩)

/-- The projection of `Ebimod i ≫ Ebimod j` onto the summand of a composable pair of steps. -/
noncomputable def proj (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    Ebimod k m i ≫ Ebimod k m j ⟶ pin (RL k n m) μij μ (Ep k i μj μij ≫ Ep k j μ μj) :=
  tensorHom (πE (k := k) i ⟨(μj, μij), s2⟩) (πE (k := k) j ⟨(μ, μj), s1⟩) ≫
    (pinchTensorIso (A := RL k n m) (Ep k i μj μij) (Ep k j μ μj)).hom

lemma ιE_isHomogeneous (i : Fin n) (p : Step n m i) : (ιE (k := k) i p).IsHomogeneous 0 :=
  directSumι_isHomogeneous _ _

lemma πE_isHomogeneous (i : Fin n) (p : Step n m i) : (πE (k := k) i p).IsHomogeneous 0 :=
  directSumπ_isHomogeneous _ _

lemma ιE_πE_self (i : Fin n) (p : Step n m i) : ιE (k := k) i p ≫ πE i p = 𝟙 _ :=
  ιs_πs_self _ _ _ _

lemma ιE_πE_ne (i : Fin n) {p p' : Step n m i} (h : p ≠ p') : ιE (k := k) i p ≫ πE i p' = 0 :=
  ιs_πs_ne _ _ _ h

lemma incl_isHomogeneous (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    (incl (k := k) s1 s2).IsHomogeneous 0 := by
  have h1 : (pinchTensorIso (A := RL k n m) (Ep k i μj μij) (Ep k j μ μj)).inv.IsHomogeneous 0 :=
    Iso.inv_isHomogeneous₀ _ (pinchTensorIso_hom_isHomogeneous _ _)
  have h2 : (tensorHom (ιE (k := k) i ⟨(μj, μij), s2⟩)
      (ιE (k := k) j ⟨(μ, μj), s1⟩)).IsHomogeneous (0 + 0) :=
    tensorHom_isHomogeneous (ιE_isHomogeneous _ _) (ιE_isHomogeneous _ _)
  exact (h1.comp h2).of_deg_eq (by simp)

lemma proj_isHomogeneous (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    (proj (k := k) s1 s2).IsHomogeneous 0 := by
  have h1 : (pinchTensorIso (A := RL k n m) (Ep k i μj μij) (Ep k j μ μj)).hom.IsHomogeneous 0 :=
    pinchTensorIso_hom_isHomogeneous _ _
  have h2 : (tensorHom (πE (k := k) i ⟨(μj, μij), s2⟩)
      (πE (k := k) j ⟨(μ, μj), s1⟩)).IsHomogeneous (0 + 0) :=
    tensorHom_isHomogeneous (πE_isHomogeneous _ _) (πE_isHomogeneous _ _)
  exact (h2.comp h1).of_deg_eq (by simp)

@[reassoc (attr := simp)]
lemma incl_proj (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    incl (k := k) s1 s2 ≫ proj s1 s2 = 𝟙 _ := by
  simp only [incl, proj, Category.assoc]
  rw [← Category.assoc (tensorHom _ _) (tensorHom _ _), ← tensorHom_comp, ιE_πE_self,
    ιE_πE_self, tensorHom_id, Category.id_comp, Iso.inv_hom_id]

@[reassoc]
lemma incl_proj_ne (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (s1' : StepRel j μ' μj')
    (s2' : StepRel i μj' μij') (h : ¬ (μ = μ' ∧ μj = μj' ∧ μij = μij')) :
    incl (k := k) s1 s2 ≫ proj s1' s2' = 0 := by
  simp only [incl, proj, Category.assoc]
  rw [← Category.assoc (tensorHom _ _) (tensorHom _ _), ← tensorHom_comp]
  by_cases h2 : (μj, μij) = (μj', μij')
  · have h1 : (μ, μj) ≠ (μ', μj') := fun e => h ⟨congrArg Prod.fst e,
        congrArg Prod.snd e, congrArg Prod.snd h2⟩
    have hne : (⟨(μ, μj), s1⟩ : Step n m j) ≠ ⟨(μ', μj'), s1'⟩ :=
      fun e => h1 (congrArg Subtype.val e)
    rw [ιE_πE_ne _ hne, tensorHom_zero_right, zero_comp, comp_zero]
  · have hne : (⟨(μj, μij), s2⟩ : Step n m i) ≠ ⟨(μj', μij'), s2'⟩ :=
      fun e => h2 (congrArg Subtype.val e)
    rw [ιE_πE_ne _ hne, tensorHom_zero_left, zero_comp, comp_zero]

lemma ιE_xGlobal (i : Fin n) (p : Step n m i) :
    ιE (k := k) i p ≫ xGlobal i = pinchMap (A := RL k n m) (dotShift (k := k) p.2) ≫ ιE i p := by
  apply GrBimod.hom_ext
  apply LinearMap.ext
  intro e
  obtain ⟨⟨μ, ν⟩, hs⟩ := p
  exact xGlobal_toLin_single hs e

/-- The dot on the left factor, on a summand: `x_i E_j` restricted to
`E_i(μj){…} ⊗ E_j(μ){…}` is `dot ▷ E_j(μ){…}`. -/
@[reassoc]
lemma incl_xLeft (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    incl (k := k) s1 s2 ≫ xGlobal i ▷ Ebimod k m j =
      pinchMap (A := RL k n m) (dotShift (k := k) s2 ▷ Ep k j μ μj) ≫ incl s1 s2 := by
  unfold incl
  change _ ≫ tensorHom _ _ ≫ tensorHom (xGlobal i) (𝟙 _) = _
  rw [← tensorHom_comp, Category.comp_id, ιE_xGlobal,
    show ιE (k := k) j ⟨(μ, μj), s1⟩ =
      pinchMap (A := RL k n m) (𝟙 (Ep k j μ μj)) ≫ ιE (k := k) j ⟨(μ, μj), s1⟩ by
        rw [pinchMap_id, Category.id_comp],
    tensorHom_comp, ← Category.assoc, ← pinchTensorIso_inv_naturality, Category.assoc]
  rfl

/-- The dot on the right factor, on a summand: `E_i x_j` restricted to
`E_i(μj){…} ⊗ E_j(μ){…}` is `E_i(μj){…} ◁ dot`. -/
@[reassoc]
lemma incl_xRight (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) :
    incl (k := k) s1 s2 ≫ Ebimod k m i ◁ xGlobal j =
      pinchMap (A := RL k n m) (Ep k i μj μij ◁ dotShift (k := k) s1) ≫ incl s1 s2 := by
  unfold incl
  change _ ≫ tensorHom _ _ ≫ tensorHom (𝟙 _) (xGlobal j) = _
  rw [← tensorHom_comp, Category.comp_id, ιE_xGlobal,
    show ιE (k := k) i ⟨(μj, μij), s2⟩ =
      pinchMap (A := RL k n m) (𝟙 (Ep k i μj μij)) ≫ ιE (k := k) i ⟨(μj, μij), s2⟩ by
        rw [pinchMap_id, Category.id_comp],
    tensorHom_comp, ← Category.assoc, ← pinchTensorIso_inv_naturality, Category.assoc]
  rfl

/-- 2-morphisms out of `Ebimod i ≫ Ebimod j` are determined by their restrictions to the
summands `incl s1 s2` of composable pairs of steps. -/
lemma hom_ext_incl {Z : AA k n m ⟶ AA k n m} {f g : Ebimod k m i ≫ Ebimod k m j ⟶ Z}
    (h : ∀ (μ μj μij : WeakComp n m) (s1 : StepRel j μ μj) (s2 : StepRel i μj μij),
      incl (k := k) s1 s2 ≫ f = incl s1 s2 ≫ g) : f = g := by
  have key : ∀ (p : Step n m i) (q : Step n m j),
      tensorHom (ιE (k := k) i p) (ιE (k := k) j q) ≫ f =
        tensorHom (ιE (k := k) i p) (ιE (k := k) j q) ≫ g := by
    rintro ⟨⟨a, b⟩, hp⟩ ⟨⟨c, d⟩, hq⟩
    by_cases hda : d = a
    · subst hda
      have e : tensorHom (ιE (k := k) i ⟨(d, b), hp⟩) (ιE (k := k) j ⟨(c, d), hq⟩) =
          (pinchTensorIso (A := RL k n m) (Ep k i d b) (Ep k j c d)).hom ≫ incl hq hp := by
        rw [incl, Iso.hom_inv_id_assoc]
      rw [e, Category.assoc, Category.assoc, h]
    · exact (isZero_tensor_pinch_pinch (A := RL k n m) (fun e => hda e.symm) (Ep k i a b)
        (Ep k j c d)).eq_of_src _ _
  have totI : (𝟙 (Ebimod k m i) : Ebimod k m i ⟶ Ebimod k m i) = ∑ p, πE (k := k) i p ≫ ιE i p :=
    (directSum_total _).symm
  have totJ : (𝟙 (Ebimod k m j) : Ebimod k m j ⟶ Ebimod k m j) = ∑ q, πE (k := k) j q ≫ ιE j q :=
    (directSum_total _).symm
  have hid : (𝟙 (Ebimod k m i ≫ Ebimod k m j) : Ebimod k m i ≫ Ebimod k m j ⟶ _) =
      ∑ p, ∑ q, tensorHom (πE (k := k) i p) (πE (k := k) j q) ≫
        tensorHom (ιE (k := k) i p) (ιE (k := k) j q) := by
    have : (𝟙 (Ebimod k m i ≫ Ebimod k m j) : Ebimod k m i ≫ Ebimod k m j ⟶ _) =
        tensorHom (𝟙 (Ebimod k m i)) (𝟙 (Ebimod k m j)) := tensorHom_id.symm
    rw [this, totI, totJ]
    rw [tensorHom_sum_left]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorHom_sum_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [tensorHom_comp]
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = 𝟙 _ ≫ g := by
      rw [hid, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Category.assoc, Category.assoc, key]
    _ = g := Category.id_comp g

end Summands

/-! ### The global crossing -/

section TauGlobal

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

omit [IsDomain k] in
/-- `pinchMap` commutes with differences. -/
lemma pinchMap_sub' {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → GrAlg k} {a b : ι}
    {X Y : A a ⟶ A b} (f g : X ⟶ Y) :
    pinchMap (A := A) (f - g) = pinchMap f - pinchMap g := rfl

variable (n m) in
/-- The squares of weights `(μ, μi, μj, μij)` with steps `μ → μj` (colour `j`), `μj → μij`
(colour `i`), `μ → μi` (colour `i`), `μi → μij` (colour `j`). -/
abbrev SqRel (i j : Fin n) (w : WeakComp n m × WeakComp n m × WeakComp n m × WeakComp n m) :
    Prop :=
  StepRel j w.1 w.2.2.1 ∧ StepRel i w.2.2.1 w.2.2.2 ∧ StepRel i w.1 w.2.1 ∧ StepRel j w.2.1 w.2.2.2

variable (n m) in
/-- The type of squares `(μ, μ+α_i, μ+α_j, μ+α_i+α_j)` (all four weak compositions). -/
abbrev Sq (i j : Fin n) := {w : WeakComp n m × WeakComp n m × WeakComp n m × WeakComp n m //
  SqRel n m i j w}

/-- The summand of `tauGlobal` indexed by a square: project onto the source summand
`e_{μij} (E_i(μj) ⊗ E_j(μ)) e_μ`, apply the pinched shifted local crossing, include into the
target summand `e_{μij} (E_j(μi) ⊗ E_i(μ)) e_μ`. -/
noncomputable def tauSummand (i j : Fin n) (c : Sq n m i j) :
    Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i :=
  proj c.2.1 c.2.2.1 ≫
    pinchMap (A := RL k n m) (crossShift (k := k) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) ≫
      incl c.2.2.2.1 c.2.2.2.2

/-- **The global crossing** `𝕍_{m,n}(τ_ij) : E_i E_j ⟶ E_j E_i` (paper §5.2), as a 2-morphism
`Ebimod i ≫ Ebimod j ⟶ Ebimod j ≫ Ebimod i` of `GrAlg k`.  On the summand
`E_i(μ+α_j){…} ⊗ E_j(μ){…}` it is the local crossing (`crossFar`, `crossUp`, `crossDown`,
`crossDiag` according to the case), landing in the summand `E_j(μ+α_i){…} ⊗ E_i(μ){…}`; it is
zero on the summands for which `μ + α_i` is not a weak composition ("if the image of the source
or target is zero, the corresponding bimodule map is zero"). -/
noncomputable def tauGlobal (i j : Fin n) :
    Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i :=
  ∑ c : Sq n m i j, tauSummand i j c

variable {i j : Fin n} {μ μi μj μij : WeakComp n m}

/-- **Matrix of `tauGlobal`**: on the summand of `μ → μj → μij`, `tauGlobal i j` is the pinched
local crossing followed by the inclusion of the summand `μ → μi → μij`. -/
@[reassoc]
theorem incl_tauGlobal (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (s3 : StepRel i μ μi)
    (s4 : StepRel j μi μij) :
    incl (k := k) s1 s2 ≫ tauGlobal i j =
      pinchMap (A := RL k n m) (crossShift (k := k) s1 s2 s3 s4) ≫ incl s3 s4 := by
  rw [tauGlobal, Preadditive.comp_sum,
    Finset.sum_eq_single (⟨(μ, μi, μj, μij), s1, s2, s3, s4⟩ : Sq n m i j)]
  · rw [tauSummand, incl_proj_assoc]
  · rintro ⟨⟨a, b, c, d⟩, t1, t2, t3, t4⟩ _ hne
    rw [tauSummand, incl_proj_ne_assoc, zero_comp]
    rintro ⟨rfl, rfl, rfl⟩
    obtain rfl := StepRel.right_unique s3 t3
    exact hne rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `μ + α_i` is not a weak composition (`μ_{i+1} = 0`), `tauGlobal i j` vanishes on the
summand of `μ → μj → μij`. -/
@[reassoc]
theorem incl_tauGlobal_eq_zero (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (h : μ.1 i.succ = 0) : incl (k := k) s1 s2 ≫ tauGlobal i j = 0 := by
  rw [tauGlobal, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [tauSummand, incl_proj_ne_assoc, zero_comp]
  rintro ⟨e, -, -⟩
  have := c.2.2.2.1.pos
  rw [← e, h] at this
  exact lt_irrefl _ this

/-- **Degree** (paper §7.1): `tauGlobal i j` is homogeneous of degree `-a_ij`
(`-2` if `i = j`, `1` if `|i - j| = 1`, `0` otherwise). -/
theorem tauGlobal_isHomogeneous (i j : Fin n) :
    (tauGlobal (k := k) (m := m) i j).IsHomogeneous (-cartan i j) := by
  unfold tauGlobal
  refine Finset.sum_induction _ (fun f : Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i =>
      f.IsHomogeneous (-cartan i j))
    (fun _ _ ha hb => ha.add hb) (GrBimod.Hom.isHomogeneous_zero _) fun c _ => ?_
  have h1 := proj_isHomogeneous (k := k) c.2.1 c.2.2.1
  have h2 := pinchMap_isHomogeneous (A := RL k n m)
    (crossShift_isHomogeneous (k := k) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
  have h3 := incl_isHomogeneous (k := k) c.2.2.2.1 c.2.2.2.2
  exact (h1.comp (h2.comp h3)).of_deg_eq (by ring)

end TauGlobal

/-! ### Weight-local description of `tauGlobal` -/

section Pieces

variable {k : Type u} [CommRing k] {n m : ℕ} {i j : Fin n} {μ μi μj μij : WeakComp n m}

lemma incl_toLin_tmul (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (e : Ep k i μj μij)
    (f : Ep k j μ μj) :
    (incl (k := k) s1 s2).toLin (tmul (M := Ep k i μj μij) (N := Ep k j μ μj) e f) =
      tmul (M := Ebimod k m i) (N := Ebimod k m j)
        (Pi.single (⟨(μj, μij), s2⟩ : Step n m i) e) (Pi.single (⟨(μ, μj), s1⟩ : Step n m j) f) :=
  rfl

/-- The iterated piece isomorphism `(E_i ≫ E_j ≫ M)_{μij} ≅ E_i(μj){…} ⊗ (E_j(μ){…} ⊗ M_μ)`
(`EpieceIso` applied twice). -/
noncomputable def pieceIso2 (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (M : AA k n m ⟶ RR k m) :
    piece (Ebimod k m i ≫ Ebimod k m j ≫ M) μij ≅
      tensor (Ep k i μj μij) (tensor (Ep k j μ μj) (piece M μ)) :=
  EpieceIso s2 (Ebimod k m j ≫ M) ≪≫ tensorIso (Iso.refl _) (EpieceIso s1 M)

lemma pieceVal_pieceIso2_inv_tmul (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (M : AA k n m ⟶ RR k m) (e : Ep k i μj μij) (f : Ep k j μ μj) (q : piece M μ) :
    pieceVal ((pieceIso2 s1 s2 M).inv.toLin (tmul e (tmul f q))) =
      tmul (M := Ebimod k m i) (N := Ebimod k m j ≫ M)
        (Pi.single (⟨(μj, μij), s2⟩ : Step n m i) e)
        (tmul (M := Ebimod k m j) (N := M) (Pi.single (⟨(μ, μj), s1⟩ : Step n m j) f)
          (pieceVal q)) := by
  exact (pieceVal_EpieceIso_inv_tmul s2 (Ebimod k m j ≫ M) e _).trans
    (congrArg (fun z => tmul (M := Ebimod k m i) (N := Ebimod k m j ≫ M)
      (Pi.single (⟨(μj, μij), s2⟩ : Step n m i) e) z) (pieceVal_EpieceIso_inv_tmul s1 M f q))

lemma pieceVal_pieceIso2_inv_assoc (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (M : AA k n m ⟶ RR k m) (w : (Ep k i μj μij ≫ Ep k j μ μj).carrier) (q : piece M μ) :
    pieceVal ((pieceIso2 s1 s2 M).inv.toLin
      ((α_ (Ep k i μj μij) (Ep k j μ μj) (piece M μ)).hom.toLin (tmul w q))) =
      (α_ (Ebimod k m i) (Ebimod k m j) M).hom.toLin
        (tmul ((incl (k := k) s1 s2).toLin w) (pieceVal q)) := by
  induction w using tensor_induction with
  | tmul e f => exact pieceVal_pieceIso2_inv_tmul s1 s2 M e f q
  | add x y hx hy =>
    have e := map_add (incl (k := k) s1 s2).toLin x y
    simp only [tmul_add_left, map_add, hx, hy]
    erw [e, tmul_add_left, map_add]
    rfl
  | zero =>
    have e := map_zero (incl (k := k) s1 s2).toLin
    simp only [tmul_zero_left, map_zero]
    erw [e, tmul_zero_left, map_zero]

variable [IsDomain k]

/-- **The crossing on weight pieces** (inverse form): under the iterated piece isomorphisms,
`τ_ij` acting on `E_i E_j M` (piece of weight `μ+α_i+α_j`) is the shifted local crossing
`crossShift ▷ M_μ`. -/
theorem pieceIso2_inv_tauGlobal (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) (M : AA k n m ⟶ RR k m) :
    (pieceIso2 s1 s2 M).inv ≫
        pieceMap ((α_ (Ebimod k m i) (Ebimod k m j) M).inv ≫ tauGlobal i j ▷ M ≫
          (α_ (Ebimod k m j) (Ebimod k m i) M).hom) μij =
      (α_ (Ep k i μj μij) (Ep k j μ μj) (piece M μ)).inv ≫
        crossShift (k := k) s1 s2 s3 s4 ▷ piece M μ ≫
          (α_ (Ep k j μi μij) (Ep k i μ μi) (piece M μ)).hom ≫ (pieceIso2 s3 s4 M).inv := by
  apply tensor_hom_ext₃_right
  intro e f q
  apply pieceVal_injective
  have hτ := congrArg (fun φ => φ.toLin (tmul (M := Ep k i μj μij) (N := Ep k j μ μj) e f))
    (incl_tauGlobal (k := k) s1 s2 s3 s4)
  have h1 := pieceVal_pieceIso2_inv_tmul s1 s2 M e f q
  have h2 := pieceVal_pieceIso2_inv_assoc s3 s4 M
    ((crossShift (k := k) s1 s2 s3 s4).toLin (tmul e f)) q
  simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap]
  calc _ = (α_ (Ebimod k m j) (Ebimod k m i) M).hom.toLin (tmul ((tauGlobal (k := k) i j).toLin
        ((incl (k := k) s1 s2).toLin (tmul e f))) (pieceVal q)) := by rw [h1]; rfl
    _ = (α_ (Ebimod k m j) (Ebimod k m i) M).hom.toLin (tmul ((incl (k := k) s3 s4).toLin
        ((crossShift (k := k) s1 s2 s3 s4).toLin (tmul e f))) (pieceVal q)) :=
          congrArg (fun z => (α_ (Ebimod k m j) (Ebimod k m i) M).hom.toLin
            (tmul (M := Ebimod k m j ≫ Ebimod k m i) (N := M) z (pieceVal q))) hτ
    _ = _ := h2.symm

/-- **The crossing on weight pieces**: the square
`(E_i E_j M)_{μij} ⟶ (E_j E_i M)_{μij}` / `E_i(μj){…} ⊗ (E_j(μ){…} ⊗ M_μ) ⟶ E_j(μi){…} ⊗ (E_i(μ){…} ⊗ M_μ)`
commutes, the vertical maps being `EpieceIso` applied twice and the bottom map the local crossing
`crossShift ▷ M_μ` (up to associators). -/
theorem tauGlobal_piece (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (s3 : StepRel i μ μi) (s4 : StepRel j μi μij) (M : AA k n m ⟶ RR k m) :
    pieceMap ((α_ (Ebimod k m i) (Ebimod k m j) M).inv ≫ tauGlobal i j ▷ M ≫
          (α_ (Ebimod k m j) (Ebimod k m i) M).hom) μij ≫ (pieceIso2 s3 s4 M).hom =
      (pieceIso2 s1 s2 M).hom ≫ (α_ (Ep k i μj μij) (Ep k j μ μj) (piece M μ)).inv ≫
        crossShift (k := k) s1 s2 s3 s4 ▷ piece M μ ≫
          (α_ (Ep k j μi μij) (Ep k i μ μi) (piece M μ)).hom := by
  rw [← cancel_epi (pieceIso2 s1 s2 M).inv, reassoc_of% (pieceIso2_inv_tauGlobal s1 s2 s3 s4 M)]
  simp

/-- If `μ + α_i` is not a weak composition, `τ_ij` vanishes on the piece of weight
`μ + α_j + α_i` of `E_i E_j M` coming from `μ`. -/
theorem pieceIso2_inv_tauGlobal_eq_zero (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    (h : μ.1 i.succ = 0) (M : AA k n m ⟶ RR k m) :
    (pieceIso2 s1 s2 M).inv ≫
        pieceMap ((α_ (Ebimod k m i) (Ebimod k m j) M).inv ≫ tauGlobal i j ▷ M ≫
          (α_ (Ebimod k m j) (Ebimod k m i) M).hom) μij = 0 := by
  apply tensor_hom_ext₃_right
  intro e f q
  apply pieceVal_injective
  have hτ := congrArg (fun φ => φ.toLin (tmul (M := Ep k i μj μij) (N := Ep k j μ μj) e f))
    (incl_tauGlobal_eq_zero (k := k) s1 s2 h)
  have h1 := pieceVal_pieceIso2_inv_tmul s1 s2 M e f q
  simp only [comp_toLin, LinearMap.comp_apply, pieceVal_pieceMap]
  calc _ = (α_ (Ebimod k m j) (Ebimod k m i) M).hom.toLin (tmul ((tauGlobal (k := k) i j).toLin
        ((incl (k := k) s1 s2).toLin (tmul e f))) (pieceVal q)) := by rw [h1]; rfl
    _ = 0 := (congrArg (fun z => (α_ (Ebimod k m j) (Ebimod k m i) M).hom.toLin
            (tmul (M := Ebimod k m j ≫ Ebimod k m i) (N := M) z (pieceVal q))) hτ).trans
          (by
            change (α_ (Ebimod k m j) (Ebimod k m i) M).hom.toLin
              (tmul (M := Ebimod k m j ≫ Ebimod k m i) (N := M) 0 (pieceVal q)) = 0
            rw [tmul_zero_left, map_zero])
    _ = _ := by simp

end Pieces

end Vmn

end CatSW
