/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremGradedShift2

/-!
# Theorem 7.2 (`thm:graded`): shifts and the monoidal structures

Complements to `TheoremGradedShift2.lean` (where `F = Φgr τ` is shown to commute with the
`ℤ`-actions by shifts, `Φgr_commShift`).

## Shifts are tensoring with invertible objects

* `shiftBTensorIso t : Σ_t ≅ tensorRight R{t}` on `𝓑^gr` (`B{t} ≅ B ⊗ R{t}`, degree `0`,
  natural in `B`);
* the shift of `End^gr` is `tensorRight (SVgr t)` by definition (`shiftFunctor_EndGr`), and
  `F(R{t}) ≅ SVgr t` (`ΦgrUnitShiftIso`, `TheoremGradedShift.lean`);
* `Φgr_commShiftIso_eq_μ`: the commutation isomorphism of `F` with the shifts is the composite
  `F(B{t}) ≅ F(B ⊗ R{t}) ≅ F(B) ⊗ F(R{t}) ≅ F(B) ⊗ SVgr t` of these with the monoidal structure
  `μ` of `F` — "commuting with shifts" is induced by the monoidality of `F`.

## The shift isomorphisms `G(M{t}) ≅ G(M){t}` (paper, §7.1)

Paper, §7.1: "applying `G` to the identity on the underlying bimodule, viewed as a map
`M{1} → M` of degree one, gives a natural isomorphism `G(M{1}) ≅ G(M){1}` of degree zero.
[...] The above shift isomorphisms are strongly equivariant by naturality of the `ζ_i`."

* `shiftCommSE G t : SV t ⊗ G ≅ G ⊗ SV t` in `End_𝒜(𝒱_{m,n})^rev`, with components
  `G(M{t}) --G(id)--> G(M) --id--> G(M){t}`: strongly equivariant (for every strongly equivariant
  `G`, proved from the naturality of `ζ_{G,i}` as in the paper);
* `shiftComm G t : SVgr t ⊗ G ≅ G ⊗ SVgr t` in `End^gr` (degree `0` because `G` is graded), and
  `shiftCommNatIso t : tensorLeft (SVgr t) ≅ tensorRight (SVgr t)`, natural in `G` (for all
  morphisms of `End^gr`): the shift of `End^gr` can equivalently be defined by shifting
  arguments, `G ↦ G ∘ (-){t}`, or values, `G ↦ (-){t} ∘ G`.

## Compatibility of the commutation isomorphisms with the tensor products

* `Φgr_commShift_tensor_right`: for `B, B' ∈ 𝓑^gr`, the square relating
  `F(B ⊗ B'{t}) ≅ F((B ⊗ B'){t}) ≅ F(B ⊗ B'){t}` and
  `F(B ⊗ B'{t}) ≅ F(B) ⊗ F(B'{t}) ≅ F(B) ⊗ F(B'){t} ≅ (F(B) ⊗ F(B')){t}` commutes;
* `Φgr_commShift_tensor_left`: the same for `B{t} ⊗ B'`, using the half-braiding `shiftComm`.
-/

@[expose] public section

open CategoryTheory Bicategory MonoidalCategory

namespace CatSW

namespace Vmn

universe u

open GrBimod HomGrading

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### `B{t} ≅ B ⊗ R{t}` -/

variable (k m) in
/-- **On `𝓑^gr` the shift is tensoring with `R{t}`**: `Σ_t ≅ - ⊗ R{t}`, with components
`B{t} ≅ B ⊗ R{t}` (`b ↦ b ⊗ 1`, degree `0`). -/
noncomputable def shiftBTensorIso (t : ℤ) :
    CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t ≅
      tensorRight (⟨unitShift k m t⟩ : Deg0 (Bcat k m)) :=
  NatIso.ofComponents (fun B => (BshiftIso B.obj t).symm)
    (fun _ => deg0B_hom_ext (LinearMap.ext fun _ => rfl))

omit [IsDomain k] in
lemma shiftBTensorIso_app (t : ℤ) (B : Deg0 (Bcat k m)) :
    (shiftBTensorIso k m t).app B = (BshiftIso B.obj t).symm := rfl

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **The commutation of `F` with the shifts is induced by its monoidal structure**: its
component at `B` is `F(B{t}) ≅ F(B ⊗ R{t}) ≅ F(B) ⊗ F(R{t}) ≅ F(B) ⊗ SVgr t = F(B){t}`. -/
lemma Φgr_commShiftIso_eq_μ (t : ℤ) (B : Deg0 (Bcat k m)) :
    ((Φgr τ).commShiftIso t).app B =
      (Φgr τ).mapIso ((shiftBTensorIso k m t).app B) ≪≫
        (Functor.Monoidal.μIso (Φgr τ) B ⟨unitShift k m t⟩).symm ≪≫
          whiskerLeftIso ((Φgr τ).obj B) (ΦgrUnitShiftIso τ t) :=
  Φgr_commShiftIso_app τ t B

/-! ### The shift isomorphisms `G(M{t}) ≅ G(M){t}` -/

variable (k n m) in
/-- `M{t} ≅ M` in `𝒱_{m,n}`: the identity map, of degree `t`. -/
noncomputable def shiftIsoV (M : Vcat k n m) (t : ℤ) : (shiftV k n m t).obj M ≅ M :=
  ObjectProperty.isoMk _ (M.obj.shiftIso t)

omit [IsDomain k] in
lemma shiftIsoV_hom_isDeg (M : Vcat k n m) (t : ℤ) : IsDeg (shiftIsoV k n m M t).hom t :=
  (isDeg_Vcat_iff _ _).2 (M.obj.shiftIso_hom_isHomogeneous t)

omit [IsDomain k] in
lemma shiftIsoV_inv_isDeg (M : Vcat k n m) (t : ℤ) : IsDeg (shiftIsoV k n m M t).inv (-t) :=
  (isDeg_Vcat_iff _ _).2 (M.obj.shiftIso_inv_isHomogeneous t)

omit [IsDomain k] in
@[reassoc]
lemma shiftIsoV_hom_naturality {M N : Vcat k n m} (f : M ⟶ N) (t : ℤ) :
    (shiftV k n m t).map f ≫ (shiftIsoV k n m N t).hom = (shiftIsoV k n m M t).hom ≫ f :=
  vcat_hom_ext rfl

omit [IsDomain k] in
@[reassoc]
lemma shiftIsoV_inv_naturality {M N : Vcat k n m} (f : M ⟶ N) (t : ℤ) :
    (shiftIsoV k n m M t).inv ≫ (shiftV k n m t).map f = f ≫ (shiftIsoV k n m N t).inv :=
  vcat_hom_ext rfl

/-- `(ζ_{SV t})_M` followed by `E_i(M){t} → E_i(M)` is `E_i(M{t} → M)`. -/
@[reassoc]
lemma SV_ζ_shiftIsoV_hom (t : ℤ) (i : Fin n) (M : Vcat k n m) :
    ((SV τ t).ζ i).hom.app M ≫ (shiftIsoV k n m (((D τ).E i).obj M) t).hom =
      ((D τ).E i).map (shiftIsoV k n m M t).hom :=
  E_hom_ext τ i (fun x y => by
    have h := congrArg (fun f : GrBimod.Hom _ _ => f.toLin (tmul x y)) (SV_ζ_hom_app_hom τ t i M)
    exact congrArg ((shiftIsoV k n m (((D τ).E i).obj M) t).hom.hom.toLin) h)

/-- `E_i(M → M{t})` followed by `(ζ_{SV t})_M` is `E_i(M) → E_i(M){t}`. -/
@[reassoc]
lemma shiftIsoV_inv_SV_ζ (t : ℤ) (i : Fin n) (M : Vcat k n m) :
    ((D τ).E i).map (shiftIsoV k n m M t).inv ≫ ((SV τ t).ζ i).hom.app M =
      (shiftIsoV k n m (((D τ).E i).obj M) t).inv :=
  E_hom_ext τ i (fun x y => by
    have h := LinearMap.congr_fun (congrArg GrBimod.Hom.toLin (SV_ζ_hom_app_hom τ t i M)) (tmul x y)
    change (((SV τ t).ζ i).hom.app M).hom.toLin (tmul x y) = _
    exact h.trans rfl)

/-- The natural isomorphism `G(M{t}) ≅ G(M){t}`: `G` applied to the identity `M{t} → M`
(degree `t`), followed by the identity `G(M) → G(M){t}` (degree `-t`). -/
noncomputable def shiftCommNat (G : StrEquivEnd (D τ)) (t : ℤ) :
    (SV τ t ⊗ G).G ≅ (G ⊗ SV τ t).G :=
  NatIso.ofComponents
    (fun M => G.G.mapIso (shiftIsoV k n m M t) ≪≫ (shiftIsoV k n m (G.G.obj M) t).symm)
    (fun {M N} f => by
      change G.G.map ((shiftV k n m t).map f) ≫ G.G.map (shiftIsoV k n m N t).hom ≫
          (shiftIsoV k n m (G.G.obj N) t).inv =
        (G.G.map (shiftIsoV k n m M t).hom ≫ (shiftIsoV k n m (G.G.obj M) t).inv) ≫
          (shiftV k n m t).map (G.G.map f)
      rw [← G.G.map_comp_assoc, shiftIsoV_hom_naturality, G.G.map_comp_assoc, Category.assoc,
        shiftIsoV_inv_naturality])

lemma shiftCommNat_hom_app (G : StrEquivEnd (D τ)) (t : ℤ) (M : Vcat k n m) :
    (shiftCommNat τ G t).hom.app M =
      G.G.map (shiftIsoV k n m M t).hom ≫ (shiftIsoV k n m (G.G.obj M) t).inv := rfl

/-- **The shift isomorphisms `G(M{t}) ≅ G(M){t}` are strongly equivariant** (paper, §7.1:
"by naturality of the `ζ_i`"): an isomorphism `SV t ⊗ G ≅ G ⊗ SV t` in `End_𝒜(𝒱_{m,n})^rev`,
for every strongly equivariant `G`. -/
noncomputable def shiftCommSE (G : StrEquivEnd (D τ)) (t : ℤ) : SV τ t ⊗ G ≅ G ⊗ SV τ t :=
  StrEquivEnd.isoMk (shiftCommNat τ G t) (fun i M => by
    rw [StrEquivEnd.tensorObj_ζ_hom_app, StrEquivEnd.tensorObj_ζ_hom_app, shiftCommNat_hom_app,
      shiftCommNat_hom_app]
    have h := (G.ζ i).hom.naturality (shiftIsoV k n m M t).hom
    dsimp only [Functor.comp_map] at h
    have hA := SV_ζ_shiftIsoV_hom τ t i M
    have hB := shiftIsoV_inv_SV_ζ τ t i (G.G.obj M)
    dsimp only [Functor.comp_obj, SV_G, StrEquivEnd.tensorObj_G] at h hA hB ⊢
    rw [Category.assoc, ← G.G.map_comp_assoc, hA, ← reassoc_of% h,
      Functor.map_comp, Category.assoc, reassoc_of% hB, shiftIsoV_inv_naturality]
    )

/-- The shift isomorphisms have degree-`0` components when `G` is graded. -/
lemma shiftCommNat_hom_app_isDeg {G : StrEquivEnd (D τ)} (hG : G.IsGraded) (t : ℤ)
    (M : Vcat k n m) : IsDeg ((shiftCommNat τ G t).hom.app M) 0 := by
  rw [shiftCommNat_hom_app]
  exact isDeg_comp' (hG.map_deg _ t (shiftIsoV_hom_isDeg M t)) (shiftIsoV_inv_isDeg _ t)
    (by omega)

/-- **The shift isomorphisms in `End^gr`**: `SVgr t ⊗ G ≅ G ⊗ SVgr t`, i.e.
`G(M{t}) ≅ G(M){t}`, strongly equivariant with degree-`0` components, for every graded `G`. -/
noncomputable def shiftComm (G : EndGr (D τ)) (t : ℤ) : SVgr τ t ⊗ G ≅ G ⊗ SVgr τ t :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk (shiftCommSE τ G.obj.obj t))
    (fun M => shiftCommNat_hom_app_isDeg τ G.obj.property t M)
    (fun M => isDeg_inv₀ ((shiftCommNat τ G.obj.obj t).app M)
      (shiftCommNat_hom_app_isDeg τ G.obj.property t M))

lemma shiftComm_hom_app (G : EndGr (D τ)) (t : ℤ) (M : Vcat k n m) :
    (shiftComm τ G t).hom.hom.hom.nat.app M =
      G.obj.obj.G.map (shiftIsoV k n m M t).hom ≫ (shiftIsoV k n m (G.obj.obj.G.obj M) t).inv :=
  rfl

omit [IsDomain k] in
lemma endGr_hom_ext' {D' : KMData k (Fin n) (Wt n) (Vcat k n m)} {X Y : EndGr D'} {f g : X ⟶ Y}
    (h : ∀ M, f.hom.hom.nat.app M = g.hom.hom.nat.app M) : f = g := by
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply StrEquivEnd.Hom.ext
  apply NatTrans.ext
  funext M
  exact h M

/-- **Naturality of the shift isomorphisms in `G`** (for all morphisms of `End^gr`; this uses
the naturality of `θ` with respect to the degree-`t` map `M{t} → M`, paper: "we still have
naturality for maps of all degrees"): `tensorLeft (SVgr t) ≅ tensorRight (SVgr t)`. -/
noncomputable def shiftCommNatIso (t : ℤ) :
    tensorLeft (SVgr τ t) ≅ tensorRight (SVgr τ t) :=
  NatIso.ofComponents (fun G => shiftComm τ G t) (fun {G G'} θ => endGr_hom_ext' (fun M => by
    change θ.hom.hom.nat.app ((shiftV k n m t).obj M) ≫
        G'.obj.obj.G.map (shiftIsoV k n m M t).hom ≫ (shiftIsoV k n m (G'.obj.obj.G.obj M) t).inv =
      (G.obj.obj.G.map (shiftIsoV k n m M t).hom ≫ (shiftIsoV k n m (G.obj.obj.G.obj M) t).inv) ≫
        (shiftV k n m t).map (θ.hom.hom.nat.app M)
    rw [← θ.hom.hom.nat.naturality_assoc, Category.assoc, shiftIsoV_inv_naturality]))

/-! ### Compatibility with the tensor products -/

omit [IsDomain k] in
/-- `B ⊗ B'{t} ≅ (B ⊗ B'){t}` in `𝓑^gr` (identity on pure tensors, degree `0`). -/
noncomputable def tensorShiftRightIsoB (B B' : Deg0 (Bcat k m)) (t : ℤ) :
    B ⊗ (CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).obj B' ≅
      (CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).obj (B ⊗ B') :=
  WideSubcategory.isoMk (ObjectProperty.isoMk _ (tensorShiftRightIso B.obj.obj B'.obj.obj t))
    (tensorShiftRightIso_hom_isHomogeneous _ _ _)
    (Iso.inv_isHomogeneous₀ _ (tensorShiftRightIso_hom_isHomogeneous _ _ _))

omit [IsDomain k] in
/-- `B{t} ⊗ B' ≅ (B ⊗ B'){t}` in `𝓑^gr` (identity on pure tensors, degree `0`). -/
noncomputable def tensorShiftLeftIsoB (B B' : Deg0 (Bcat k m)) (t : ℤ) :
    (CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).obj B ⊗ B' ≅
      (CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).obj (B ⊗ B') :=
  WideSubcategory.isoMk (ObjectProperty.isoMk _ (tensorShiftLeftIso B.obj.obj B'.obj.obj t))
    (tensorShiftLeftIso_hom_isHomogeneous _ _ _)
    (Iso.inv_isHomogeneous₀ _ (tensorShiftLeftIso_hom_isHomogeneous _ _ _))

lemma endGrΦ₂_hom_ext {B B' : Deg0 (Bcat k m)} {Y : EndGr (D τ)} {f g : (Φgr τ).obj (B ⊗ B') ⟶ Y}
    (h : ∀ (M : Vcat k n m) (x : M.obj.carrier) (y : B.obj.obj.carrier) (z : B'.obj.obj.carrier),
      (f.hom.hom.nat.app M).hom.toLin (tmul x (tmul y z)) =
        (g.hom.hom.nat.app M).hom.toLin (tmul x (tmul y z))) :
    f = g :=
  endGr_hom_ext (fun M => congrArg GrBimod.Hom.toLin (tensor_hom_ext₃_right (h M)))

/-- **Compatibility of the commutation with shifts with the tensor product (right factor)**:
`F(B ⊗ B'{t}) → F((B ⊗ B'){t}) → F(B ⊗ B'){t}` equals
`F(B ⊗ B'{t}) → F(B) ⊗ F(B'{t}) → F(B) ⊗ F(B'){t} → (F(B) ⊗ F(B')){t} → F(B ⊗ B'){t}`. -/
lemma Φgr_commShift_tensor_right (B B' : Deg0 (Bcat k m)) (t : ℤ) :
    (Φgr τ).map (tensorShiftRightIsoB B B' t).hom ≫ ((Φgr τ).commShiftIso t).hom.app (B ⊗ B') =
      (Functor.Monoidal.μIso (Φgr τ) B _).inv ≫
        ((Φgr τ).obj B ◁ ((Φgr τ).commShiftIso t).hom.app B') ≫
          (α_ ((Φgr τ).obj B) ((Φgr τ).obj B') (SVgr τ t)).inv ≫
            ((Functor.Monoidal.μIso (Φgr τ) B B').hom ▷ SVgr τ t) :=
  endGrΦ₂_hom_ext τ (fun _ _ _ _ => rfl)

/-- **Compatibility of the commutation with shifts with the tensor product (left factor)**:
`F(B{t} ⊗ B') → F((B ⊗ B'){t}) → F(B ⊗ B'){t}` equals
`F(B{t} ⊗ B') → F(B{t}) ⊗ F(B') → (F(B) ⊗ SV t) ⊗ F(B') ≅ F(B) ⊗ (SV t ⊗ F(B'))
 → F(B) ⊗ (F(B') ⊗ SV t) ≅ (F(B) ⊗ F(B')) ⊗ SV t → F(B ⊗ B'){t}`, using the shift isomorphism
`SV t ⊗ F(B') ≅ F(B') ⊗ SV t` (`shiftComm`). -/
lemma Φgr_commShift_tensor_left (B B' : Deg0 (Bcat k m)) (t : ℤ) :
    (Φgr τ).map (tensorShiftLeftIsoB B B' t).hom ≫ ((Φgr τ).commShiftIso t).hom.app (B ⊗ B') =
      (Functor.Monoidal.μIso (Φgr τ) _ B').inv ≫
        (((Φgr τ).commShiftIso t).hom.app B ▷ (Φgr τ).obj B') ≫
          (α_ ((Φgr τ).obj B) (SVgr τ t) ((Φgr τ).obj B')).hom ≫
            ((Φgr τ).obj B ◁ (shiftComm τ ((Φgr τ).obj B') t).hom) ≫
              (α_ ((Φgr τ).obj B) ((Φgr τ).obj B') (SVgr τ t)).inv ≫
                ((Functor.Monoidal.μIso (Φgr τ) B B').hom ▷ SVgr τ t) :=
  endGrΦ₂_hom_ext τ (fun _ _ _ _ => rfl)

end Vmn

end CatSW
