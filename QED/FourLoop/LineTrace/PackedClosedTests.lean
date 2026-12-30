/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelTests

/-! # The change to labels from several registers without open indices

The runs of self-energies and of vertices with the charge reading end in registers without open
indices, one or more. `okLabC` is the test of their notes, as `okLab` for the two registers of a
vertex with the Pauli projection; `Cleaned` says that the kernel has tested the bits which the notes
exclude. The proofs are in `QED.FourLoop.GroupV.TraceLabels.FactorLines`. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab

/-- The change to labels from the registers `rs` to the register `e`. -/
def okLabC (P : Par) (T : Table) (rs : List (Nat × List (Nat × Nat))) (qs : List LabPart) (e : Nat)
    : Bool :=
  rs.all (fun r => okBad r.2 .one) && match labParts P qs (rs.map fun r => (r.1, .start r.2 .one))
      with
    | none => false
    | some B => okEnd T e B
/-- The numbers of the registers `rs` have no records that the notes exclude. -/
def Cleaned (T : Table) : List (Nat × List (Nat × Nat)) → Prop
  | [] => True
  | r :: l => (∃ N, PackedTest.clean N (bad r.2 .one) (T.reg r.1).2.2 = true) ∧ Cleaned T l
end QED.FourLoop.LineTrace.PackedSound
