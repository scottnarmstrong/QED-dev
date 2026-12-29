/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.JointAtOne.Equation
public import QED.FourLoop.GroupV.SetThree.RowBelow.Row
public import QED.FourLoop.Passage.PathRowsJoint
public import QED.FourLoop.Passage.RowLegLowTag

/-!
# The singular terms of the row below one at `t = 1`

`termsBelow` has the singular terms of the last leg of the row at `t = 1`, and
`termsBelowData` is the proof of this, the form in which the joint of the two rows needs it.
`hasTaylorBelow` says that `partsBelow` contains the first Taylor coefficients of the finite part.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.JointAtOne

open Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The singular terms of the leg at `t = 1` are the stored ones. -/
theorem headTestsBelow : headTestsT 354 RowBelow.system.all RowBelow.leadSum termsBelow
    denominatorBelow [RowBelow.block4_0, RowBelow.block4_1] 1 = true := by
  decide +kernel

/-- **The row below one at `t = 1`.** -/
def termsBelowData : SingularTermsAtOne RowBelow.functions 4 5 where
  T := termsBelow
  Q := 16
  R := 1
  n' := denominatorBelow
  d := 0
  m₁ := RowBelow.leadSum
  m₂ := RowBelow.entrySum
  hk := by decide
  hQ := by norm_num
  hn := by decide +kernel
  sum := by
    rw [withCols_eq, show cols 1 RowBelow.functions.D.cs = RowBelow.system.all from
      RowBelow.row_sys]
    exact RowBelow.sumTest_system
  centred := by decide +kernel
  fin := RowBelow.finChecks4
  poles := by decide +kernel
  heads := by
    rw [show RowBelow.functions.D.sys = RowBelow.system.all from RowBelow.row_sys, ← headTestsT_eq]
    exact headTestsBelow

/-- The Taylor coefficients of the parts are the stored ones. -/
private theorem partsBelow_test : partsTest termsBelow 16 0 5 354
    (heads [RowBelow.block4_0, RowBelow.block4_1]) partsBelow = true := by
  decide +kernel

/-- **The first Taylor coefficients of the finite part.** -/
theorem hasTaylorBelow {j : ℕ} (hj : j < 354) :
    HasTaylor (5 + 1) (C partsDenominatorBelow * termsBelowData.finitePart j) (partsBelow.get j) :=
  partsTest_sound (Q := 16) (d := 0) (K := 5) partsBelow_test numbers_ok.2.2.2.2.2.2.2.1 hj

end

end QED.FourLoop.GroupV.SetThree.JointAtOne
