/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsFiniteResidual

/-! # Checking the packed digit masks on subtrees -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage.Leg

noncomputable section

/-- The digits in a subtree fit the mask of the chart. -/
def packedDigitsFit (L : LegData) (U : ITree (Fn ℕ)) : Bool :=
  headDigitsFit (headLimit L) ({L with U := U}).wide

/-- A node's digits fit the mask when both subtrees pass. -/
theorem packedDigitsFit_node {L : LegData} {U V : ITree (Fn ℕ)} {k : ℕ}
    (h : packedDigitsFit L U = true) (h' : packedDigitsFit L V = true) :
    packedDigitsFit L (.node k U V) = true := by
  change (packedDigitsFit L U && packedDigitsFit L V) = true
  rw [h, h']
  rfl

/-- The common mask and the tree's digit test imply the complete digit conditions. -/
theorem finiteDigitBase_of_parts {L : LegData}
    (h : Nat.beq (Nat.land L.pieces.2 (headLimit L)) L.pieces.2 = true)
    (h' : packedDigitsFit L L.U = true) : finiteDigitBase L = true := by
  change (Nat.beq (Nat.land L.pieces.2 (headLimit L)) L.pieces.2 &&
    packedDigitsFit L L.U) = true
  rw [h, h']
  rfl

/-- The common scale conditions and digit conditions imply the shared head check. -/
theorem headBase_of_digitBase {L : LegData} {m : ℕ}
    (h : (Nat.ble L.v L.w && Nat.blt (Nat.mul 2 (headMagnitude L m)) (Nat.pow 2 L.w)) = true)
    (h' : finiteDigitBase L = true) : headBase L m = true := by
  change ((Nat.ble L.v L.w && Nat.blt (Nat.mul 2 (headMagnitude L m)) (Nat.pow 2 L.w)) &&
    finiteDigitBase L) = true
  rw [h, h']
  rfl

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
