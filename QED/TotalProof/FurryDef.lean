/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.Contraction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Furry contractions

Helper level for the total three-loop headline (H₆)
`QED.ThreeLoop.isFormFactorPair_vertexOrderSeven_pauli_limit` (decision D-64).
A contraction of the vertex function is a *Furry contraction* if its closed fermion loops carry an
odd number of photon fields. These are the graphs of the order-`7` 1PI vertex outside the five
gauge-invariant sets (a)–(e); they cancel in the family vertex at every fixed `ε` (Furry's
theorem, proved at helper level by reversing every closed loop), whether their values are genuine
integrals or junk values (decision D-64.5).

* `loopPhotonCount C`: the number of photon fields of the fermion vertices that are not on the
  cycle of the fermion pairing through the external field `Ψ(x)`.
* `IsFurry C`: this number is odd.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.TotalProof

open scoped Classical in
/-- The number of photon fields on the closed fermion loops of `C`: the photon slots of the
fermion vertices that are not on the cycle of the fermion pairing through the external `Ψ(x)`. -/
noncomputable def loopPhotonCount {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) : ℕ :=
  ∑ v ∈ Finset.univ.filter
      (fun v : Wick.FermionVertex κ => ¬ (C.1.1).SameCycle (.inl 0) (.inr v)),
    (κ v.1).photonSlots

/-- A Furry contraction: its closed fermion loops carry an odd number of photon fields. -/
def IsFurry {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) : Prop :=
  Odd (loopPhotonCount C)

end QED.TotalProof

end
