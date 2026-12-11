/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.Lift
public import CategoricalSchurWeyl.Soergel.VmnObjects

/-!
# `𝒜_{n+1}` with the weight lattice of the project

The 2-Kac–Moody algebra `𝒜_{n+1} = 𝒜(𝔰𝔩_{n+1})` (Definition 4.1) with the weight lattice used in
the rest of the project: `Vmn.Wt n = ℤ^{n+1}`, simple roots `Vmn.α i = e_i - e_{i+1}` and
pairing `Vmn.pairing lam i = lam_i - lam_{i+1}` (the paper's `P`, translated as in
`Soergel/VmnObjects.lean`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w

/-- **The 2-Kac–Moody algebra `𝒜_{n+1}`** of Definition 4.1, over the commutative ring `k`, with
weights `Vmn.Wt n = ℤ^{n+1}`.  It is a bicategory (`TwoKM.bicategory`) with `k`-linear
hom-categories (`TwoKM.preadditive`, `TwoKM.linear`). -/
abbrev TwoKMsl (k : Type w) [CommRing k] (n : ℕ) : Type :=
  TwoKM k n (Vmn.Wt n) Vmn.α Vmn.pairing

example (k : Type w) [CommRing k] (n : ℕ) : Bicategory (TwoKMsl k n) := inferInstance

example (k : Type w) [CommRing k] (n : ℕ) (a b : TwoKMsl k n) : Linear k (a ⟶ b) :=
  inferInstance

end CatSW
