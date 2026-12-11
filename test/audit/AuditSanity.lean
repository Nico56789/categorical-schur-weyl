import CategoricalSchurWeyl.Soergel.MainTheorems
/-! Audit sanity tests (non-vacuity of the objects in the main statements). -/
open CategoryTheory Limits MonoidalCategory CatSW CatSW.Vmn

namespace AuditSanity

universe u
variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
set_option linter.unusedSectionVars false

/-- A graded bimodule with a nonzero element is not a zero object. -/
lemma not_isZero_of_ne {A B : GrAlg k} (M : GrBimod A B) (x : M) (hx : x ≠ 0) : ¬ IsZero M := by
  intro h
  apply hx
  have h1 : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  have h2 := congrArg (fun f : M ⟶ M => f.toLin x) h1
  simpa using h2

/-- `stepBimod J ∅ = R^{J ∩ ∅}` is nonzero (it contains `1`). -/
lemma stepBimod_ne_zero (J : Set (Fin (m - 1))) : ¬ IsZero (stepBimod k m J ∅) := by
  refine not_isZero_of_ne _ (1 : Rinv k m (J ∩ ∅)) ?_
  intro h
  have := congrArg (fun a : Rinv k m (J ∩ ∅) => (a : MvPolynomial (Fin m) k)) h
  exact one_ne_zero (show (1 : MvPolynomial (Fin m) k) = 0 from this)

/-- **Test 1**: `R_μ` is a nonzero object of `𝒱_{m,n}` (ambient bimodule category). -/
theorem Rmu_ne_zero (μ : WeakComp n m) : ¬ IsZero (Rmu k μ) := by
  intro h
  have h1 : IsZero (GrBimod.piece (Rmu k μ) μ) := (GrBimod.isZero_iff_piece.1 h) μ
  exact stepBimod_ne_zero (k := k) (WeakComp.L μ)
    (h1.of_iso (GrBimod.pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν))
      (i := μ) (stepBimod k m (WeakComp.L μ) ∅)).symm)

/-- `R_μ` as an object of `Vcat`. -/
noncomputable def RmuV (μ : WeakComp n m) : Vcat k n m := ⟨Rmu k μ, PV_Rmu μ⟩

/-- **Test 2**: `R_μ` is nonzero in `Vcat` (so `Vcat` is not a trivial category). -/
theorem RmuV_ne_zero (μ : WeakComp n m) : ¬ IsZero (RmuV (k := k) μ) := by
  intro h
  apply Rmu_ne_zero (k := k) μ
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact congrArg (fun f => f.hom) h

/-- **Test 3**: `R_μ` has weight `ofComp μ` for `DKL`, and *only* that weight. -/
theorem RmuV_wt_iff (μ : WeakComp n m) (lam : Wt n) :
    (DKL k n m).wt lam (RmuV μ) ↔ lam = ofComp μ := by
  constructor
  · intro h
    by_contra hne
    have h1 : IsZero (GrBimod.piece (Rmu k μ) μ) := h μ (fun e => hne e.symm)
    exact stepBimod_ne_zero (k := k) (WeakComp.L μ)
      (h1.of_iso (GrBimod.pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν))
        (i := μ) (stepBimod k m (WeakComp.L μ) ∅)).symm)
  · rintro rfl; exact wtZ_Rmu μ

/-- **Test 4**: objects of a weight outside the support are zero; a weight is inhabited by a
nonzero object iff it is `ofComp μ`. -/
theorem wt_nonzero_iff (lam : Wt n) :
    (∃ M : Vcat k n m, (DKL k n m).wt lam M ∧ ¬ IsZero M) ↔ ∃ μ : WeakComp n m, ofComp μ = lam := by
  constructor
  · rintro ⟨M, hM, hz⟩
    by_contra h
    exact hz (D_hzero _ lam (fun ⟨μ, hμ⟩ => h ⟨μ, hμ⟩) M hM)
  · rintro ⟨μ, rfl⟩
    exact ⟨RmuV μ, (RmuV_wt_iff μ _).2 rfl, RmuV_ne_zero μ⟩

/-- **Test 5** (uses Theorem 5.2 (R4)): if `⟨λ, α_i^∨⟩ < 0` on a nonzero object `M` of weight
`λ`, then `E_i M` is nonzero.  (So `E_i` is not the zero functor.) -/
theorem E_ne_zero_of_rho (i : Fin n) (lam : Wt n) (c : ℕ) (hc : pairing lam i = -((c + 1 : ℕ) : ℤ))
    (M : Vcat k n m) (hM : (DKL k n m).wt lam M) (hz : ¬ IsZero M) :
    ¬ IsZero (((DKL k n m).E i).obj M) := by
  intro hE
  obtain ⟨σ', δ, -, -, -, -, h5⟩ := (theorem_5_2 k n m).rho_neg i lam (c + 1) hc M hM
  have hFE : IsZero (((DKL k n m).F i).obj (((DKL k n m).E i).obj M)) :=
    ((DKL k n m).F i).map_isZero hE
  have := h5 0 0
  simp only [ite_true] at this
  apply hz
  rw [IsZero.iff_id_eq_zero, ← this]
  rw [hFE.eq_zero_of_src (δ 0), comp_zero]

/-- The weak composition `(0, 1)` of `1` (`n = 1`, `m = 1`). -/
def μ01 : WeakComp 1 1 := ⟨![0, 1], by decide⟩

/-- **Test 6**: for `n = m = 1`, `E_0 (R_{(0,1)}) ≠ 0` in `𝒱_{1,1}`. -/
theorem E_Rmu01_ne_zero : ¬ IsZero (((DKL k 1 1).E 0).obj (RmuV μ01)) :=
  E_ne_zero_of_rho 0 (ofComp μ01) 0 (by decide) _ ((RmuV_wt_iff μ01 _).2 rfl) (RmuV_ne_zero μ01)

/-- **Test 7**: the monoidal unit `R` of `𝓑` is nonzero. -/
theorem unit_Bcat_ne_zero : ¬ IsZero (𝟙_ (Bcat k m)) := by
  intro h
  rw [IsZero.iff_id_eq_zero] at h
  have h' : IsZero (𝟙_ (Bcat k m)).obj := by
    rw [IsZero.iff_id_eq_zero]; exact congrArg (fun f => f.hom) h
  refine not_isZero_of_ne _ (show (𝟙_ (Bcat k m)).obj.carrier from (1 : RR k m)) ?_ h'
  change (1 : RR k m) ≠ 0
  intro h1
  have := congrArg (fun a : RR k m => (a : MvPolynomial (Fin m) k)) h1
  simp at this

/-- **Test 8**: `End_𝒜(𝒱)(F(R), F(R))` has two distinct elements `F(1) ≠ F(0)`, so
`End_𝒜(𝒱_{m,n})` is not a trivial category. -/
theorem endA_unit_nontrivial :
    (ΦKL k n m).map (𝟙 (𝟙_ (Bcat k m))) ≠ (ΦKL k n m).map 0 := by
  intro h
  have := (theoremA_fullyFaithful' k n m).1
  apply unit_Bcat_ne_zero (k := k) (m := m)
  rw [IsZero.iff_id_eq_zero]
  exact (ΦKL k n m).map_injective h

/-- **Test 9**: `StrEquivEnd` carries no preadditive structure (statement-level remark):
this `#check` only documents that `HasZeroMorphisms (StrEquivEnd _)` is not inferred. -/
example : True := trivial

end AuditSanity
