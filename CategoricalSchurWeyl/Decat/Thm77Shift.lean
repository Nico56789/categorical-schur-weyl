/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Thm76

/-!
# The `𝒜`-algebra structure of `[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]` (for Theorem 7.7, `decategorification`)

Paper, §7.1 (`sec:graded-tensor`): "We shift functors by shifting their values."  Thus
`v^t · [G] = [G{t}]`, where `G{t}(M) = G(M){t}`.  In the reversed convention of the project
(`G ⊗ H = G ⋙ H`, i.e. `K0 (EndGr D)` is the *opposite* ring of the paper's
`[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]`, see `Decat/EndGr.lean`), `G{t} = G ⊗ SVgr τ t`, where
`SVgr τ t` is the shift functor `M ↦ M{t}` of `𝒱_{m,n}` with its canonical strongly equivariant
structure (`Soergel/TheoremGradedShift.lean`).

For `K0 (EndGr (D τ))` to be an `𝒜`-*algebra* (rather than only a module) the classes
`[SVgr τ t]` must be central.  We prove this here, independently of any other development of
the shift functor on `End^gr`:

* `shiftV_map_eq`: the shift functor of `𝒱_{m,n}` is conjugation by `M{t} ≅ M` (identity maps);
* `SV_ζ_hom_app`: the strongly equivariant structure of `SV τ t` is the canonical one,
  `E_i(M{t}) ≅ E_i(M) ≅ (E_i M){t}` (identity on pure tensors);
* `decatShiftCommIso G t : G ⊗ SVgr τ t ≅ SVgr τ t ⊗ G` in `End^gr` — the paper's "the shift
  isomorphisms are strongly equivariant by naturality of the `ζ_i`": components
  `G(M){t} ≅ G(M) ≅ G(M{t})` (degree `0`);
* `shiftRingHom τ : 𝒜 →+* K0 (EndGr (D τ))`, `v^t ↦ [SVgr τ t]` (`shiftRingHom_T`), defined as
  `[F] ∘ (𝒜 → [𝓑_m])` (`[F(R{t})] = [SVgr τ t]`, `ΦgrUnitShiftIso`), with central image
  (`shiftRingHom_comm`);
* `instance : Algebra 𝒜 (K0 (EndGr (D τ)))`, with `T t • [G] = [G ⊗ SVgr τ t] = [G{t}]`
  (`T_smul_mk`: "shifting the values").  Since the image is central, the opposite ring
  `(K0 (EndGr (D τ)))ᵐᵒᵖ` — the paper's `[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]` — is an `𝒜`-algebra with
  the same scalar action (Mathlib's `MulOpposite.instAlgebra`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory LaurentPolynomial

namespace CatSW

open HomGrading

namespace Vmn

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-! ### The shift functor of `𝒱_{m,n}` -/

omit [IsDomain k] in
/-- Morphisms of `𝒱_{m,n}` are determined by their underlying linear maps. -/
lemma vcatHomExt {X Y : Vcat k n m} {f g : X ⟶ Y} (h : f.hom.toLin = g.hom.toLin) : f = g :=
  ObjectProperty.hom_ext _ (GrBimod.hom_ext h)

/-- `M{t} ≅ M` in `𝒱_{m,n}` (identity map, degree `t`), with source `(shiftV t).obj M`. -/
noncomputable abbrev shV (t : ℤ) (M : Vcat k n m) : (shiftV k n m t).obj M ≅ M :=
  ObjectProperty.isoMk _ (M.obj.shiftIso t)

omit [IsDomain k] in
lemma shV_hom_isDeg (t : ℤ) (M : Vcat k n m) : IsDeg (shV t M).hom t :=
  M.obj.shiftIso_hom_isHomogeneous t

omit [IsDomain k] in
lemma shV_inv_isDeg (t : ℤ) (M : Vcat k n m) : IsDeg (shV t M).inv (-t) :=
  isDeg_inv (shV t M) (shV_hom_isDeg t M)

omit [IsDomain k] in
/-- The shift functor is conjugation by `M{t} ≅ M`. -/
lemma shiftV_map_eq (t : ℤ) {M N : Vcat k n m} (f : M ⟶ N) :
    (shiftV k n m t).map f = (shV t M).hom ≫ f ≫ (shV t N).inv :=
  vcatHomExt rfl

/-- **The strongly equivariant structure of the shift functor is the canonical one**:
`ζ_i : E_i(M{t}) ≅ (E_i M){t}` is `E_i(M{t}) ≅ E_i M ≅ (E_i M){t}` (identity maps). -/
lemma SV_ζ_hom_app (t : ℤ) (i : Fin n) (M : Vcat k n m) :
    ((SV τ t).ζ i).hom.app M =
      ((D τ).E i).map (shV t M).hom ≫ (shV t (((D τ).E i).obj M)).inv := by
  apply ObjectProperty.hom_ext
  apply GrBimod.tensor_hom_ext
  intro x y
  change (Ebimod k m i ≫ M.obj).ract 1 (GrBimod.tmul x y) = GrBimod.tmul x y
  simp only [map_one, one_apply_eq_self]
  rfl

/-! ### The shift commutes with every graded strongly equivariant functor -/

section Comm

variable {τ} (G : EndGr (D τ)) (t : ℤ)

/-- The components `G(M){t} ≅ G(M) ≅ G(M{t})` (degree `0`). -/
noncomputable def decatShiftCommNat :
    (EndGr.toStr _ G).G ⋙ shiftV k n m t ≅ shiftV k n m t ⋙ (EndGr.toStr _ G).G :=
  NatIso.ofComponents
    (fun M => shV t ((EndGr.toStr _ G).G.obj M) ≪≫ (EndGr.toStr _ G).G.mapIso (shV t M).symm)
    (fun {M N} f => by
      simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, shiftV_map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
        Iso.inv_hom_id_assoc])

lemma decatShiftCommNat_hom_app (M : Vcat k n m) :
    (decatShiftCommNat G t).hom.app M =
      (shV t ((EndGr.toStr _ G).G.obj M)).hom ≫ (EndGr.toStr _ G).G.map (shV t M).inv := rfl

lemma decatShiftCommNat_hom_app_isDeg (M : Vcat k n m) :
    IsDeg ((decatShiftCommNat G t).hom.app M) 0 := by
  rw [decatShiftCommNat_hom_app]
  exact isDeg_comp' (shV_hom_isDeg t _)
    ((EndGr.isGraded G).map_deg _ _ (shV_inv_isDeg t M)) (by omega)

/-- `G ⊗ SV_t ≅ SV_t ⊗ G` as strongly equivariant functors (paper, §7.1: "the shift isomorphisms
are strongly equivariant by naturality of the `ζ_i`"). -/
noncomputable def decatShiftCommStr :
    (EndGr.toStr _ G) ⊗ SV τ t ≅ SV τ t ⊗ (EndGr.toStr _ G) :=
  StrEquivEnd.isoMk (decatShiftCommNat G t) (fun i M => by
    set Gs := EndGr.toStr _ G
    have hnat := (Gs.ζ i).hom.naturality (shV t M).inv
    simp only [Functor.comp_obj, Functor.comp_map] at hnat
    simp only [StrEquivEnd.tensorObj_G, StrEquivEnd.tensorObj_ζ_hom_app, Functor.comp_obj,
      decatShiftCommNat_hom_app, SV_ζ_hom_app, SV_G, shiftV_map_eq, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [Functor.map_comp, Category.assoc, reassoc_of% hnat, ← Gs.G.map_comp,
      ← ((D τ).E i).map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp])

/-- **`G ⊗ SVgr t ≅ SVgr t ⊗ G` in `End^gr_𝒜(𝒱_{m,n})`**, i.e. `G(M){t} ≅ G(M{t})`: shifting the
values of `G` is the same as shifting its arguments. -/
noncomputable def decatShiftCommIso : G ⊗ SVgr τ t ≅ SVgr τ t ⊗ G :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk (decatShiftCommStr G t))
    (fun M => decatShiftCommNat_hom_app_isDeg G t M)
    (fun M => isDeg_inv₀ ((decatShiftCommNat G t).app M) (decatShiftCommNat_hom_app_isDeg G t M))

/-- `[G] [SVgr t] = [SVgr t] [G]` in `K0 (EndGr (D τ))`. -/
lemma mk_mul_SVgr_comm : K0.mk G * K0.mk (SVgr τ t) = K0.mk (SVgr τ t) * K0.mk G := by
  rw [K0.mk_mul_mk, K0.mk_mul_mk]
  exact K0.mk_eq_of_iso (decatShiftCommIso G t)

end Comm

/-- The classes `[SVgr t]` are central in `K0 (EndGr (D τ))`. -/
lemma SVgr_comm (t : ℤ) (a : K0 (EndGr (D τ))) :
    a * K0.mk (SVgr τ t) = K0.mk (SVgr τ t) * a := by
  induction a using K0.induction_on with
  | zero => simp
  | neg a h => rw [neg_mul, mul_neg, h]
  | add a a' h h' => rw [add_mul, mul_add, h, h']
  | mk G => exact mk_mul_SVgr_comm G t

/-! ### The `𝒜`-algebra structure -/

/-- `𝒜 → K0 (EndGr (D τ))`, `v^t ↦ [F(R{t})] = [SVgr t]`. -/
noncomputable def shiftRingHom : LA →+* K0 (EndGr (D τ)) :=
  (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)).comp
    (algebraMap LA (KB k m))

/-- `v^t ↦ [SVgr t]`, the shift functor `M ↦ M{t}`. -/
lemma shiftRingHom_T (t : ℤ) : shiftRingHom τ (T t) = K0.mk (SVgr τ t) := by
  rw [shiftRingHom, RingHom.comp_apply, K0.algebraMap_T, K0.PhiRingHom_mkGr]
  exact K0.mk_eq_of_iso (ΦgrUnitShiftIso τ t)

/-- The image of `𝒜` is central. -/
lemma shiftRingHom_comm (r : LA) (a : K0 (EndGr (D τ))) :
    shiftRingHom τ r * a = a * shiftRingHom τ r := by
  refine (LaurentPolynomial.induction_on' (motive := fun r =>
    Commute (shiftRingHom τ r) a) r (fun p q hp hq => ?_) (fun t c => ?_)).eq
  · rw [map_add]; exact hp.add_left hq
  · have hC : shiftRingHom τ (C c) = (c : K0 (EndGr (D τ))) := by
      rw [eq_intCast (C : ℤ →+* LA) c, map_intCast]
    rw [map_mul, hC, shiftRingHom_T]
    exact (Int.cast_commute c a).mul_left (SVgr_comm τ t a).symm

/-- **The `𝒜`-algebra structure of `K0 (EndGr (D τ))`**: `r • a = shiftRingHom r * a`, with
`v^t • [G] = [G{t}]` (`T_smul_mk`; paper §7.1: "we shift functors by shifting their values"). -/
noncomputable instance instAlgebraK0EndGr : Algebra LA (K0 (EndGr (D τ))) :=
  RingHom.toAlgebra' (shiftRingHom τ) (fun r a => shiftRingHom_comm τ r a)

lemma algebraMap_K0EndGr : algebraMap LA (K0 (EndGr (D τ))) = shiftRingHom τ := rfl

/-- **`v^t · [G] = [G{t}]`**, where `G{t} = G ⊗ SVgr τ t` is `G` with its values shifted by `t`
(underlying functor `M ↦ G(M){t}`, `shift_tensor_G_obj`). -/
lemma T_smul_mk (t : ℤ) (G : EndGr (D τ)) :
    (T t : LA) • K0.mk G = K0.mk (G ⊗ SVgr τ t) := by
  rw [Algebra.smul_def, algebraMap_K0EndGr, shiftRingHom_T, ← SVgr_comm, K0.mk_mul_mk]

/-- `v^t · [G] = [SV_t ∘ G] = [G ∘ SV_t]` (both orders, by centrality). -/
lemma T_smul_mk' (t : ℤ) (G : EndGr (D τ)) :
    (T t : LA) • K0.mk G = K0.mk (SVgr τ t ⊗ G) := by
  rw [Algebra.smul_def, algebraMap_K0EndGr, shiftRingHom_T, K0.mk_mul_mk]

end Vmn

end CatSW
