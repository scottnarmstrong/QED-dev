/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.JointAtOne.Equation
public import QED.FourLoop.GroupV.SetThree.RowAbove.Row
public import QED.FourLoop.Passage.PathRowsJoint
public import QED.FourLoop.Passage.RowLegLowTag

/-!
# The singular terms of the row above one at `t = 1`

`termsAbove` has the singular terms of the first leg of the row at `t = 1`, and
`termsAboveData` is the proof of this, the form in which the joint of the two rows needs it.
`hasTaylorAbove` says that `partsAbove` contains the first Taylor coefficients of the finite part.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.JointAtOne

open Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The singular terms of the leg at `t = 1` are the stored ones. -/
theorem headTestsAbove : headTestsT 142 RowAbove.system.all RowAbove.leadSum termsAbove
    denominatorAbove [RowAbove.block0_0, RowAbove.block0_1] 1 = true := by
  decide +kernel

/-- **The row above one at `t = 1`.** -/
def termsAboveData : SingularTermsAtOne RowAbove.functions 0 5 where
  T := termsAbove
  Q := 16
  R := 3
  n' := denominatorAbove
  d := 0
  m₁ := RowAbove.leadSum
  m₂ := RowAbove.entrySum
  hk := by decide
  hQ := by norm_num
  hn := by decide +kernel
  sum := by
    rw [withCols_eq, show cols 1 RowAbove.functions.D.cs = RowAbove.system.all from
      RowAbove.row_sys]
    exact RowAbove.sumTest_system
  centred := by decide +kernel
  fin := RowAbove.finChecks0
  poles := by decide +kernel
  heads := by
    rw [show RowAbove.functions.D.sys = RowAbove.system.all from RowAbove.row_sys, ← headTestsT_eq]
    exact headTestsAbove

/-- The Taylor coefficients of the parts are the stored ones. -/
private theorem partsAbove_test : partsTest termsAbove 16 0 5 142
    (heads [RowAbove.block0_0, RowAbove.block0_1]) partsAbove = true := by
  decide +kernel

/-- **The first Taylor coefficients of the finite part.** -/
theorem hasTaylorAbove {j : ℕ} (hj : j < 142) :
    HasTaylor (5 + 1) (C partsDenominatorAbove * termsAboveData.finitePart j) (partsAbove.get j) :=
  partsTest_sound (Q := 16) (d := 0) (K := 5) partsAbove_test numbers_ok.2.2.2.2.2.2.2.2 hj

end

end QED.FourLoop.GroupV.SetThree.JointAtOne
