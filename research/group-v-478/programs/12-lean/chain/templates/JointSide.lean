/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.JointAtOne.Equation
public import QED.FourLoop.GroupV.@@NS@@.Row@@Side@@.Row
public import QED.FourLoop.Passage.PathRowsJoint
public import QED.FourLoop.Passage.RowLegLowTag

/-!
# The singular terms of the row @@side@@ one at `t = 1`

`terms@@Side@@` has the singular terms of the @@which@@ leg of the row at `t = 1`, and
`terms@@Side@@Data` is the proof of this, the form in which the joint of the two rows needs it.
`hasTaylor@@Side@@` says that `parts@@Side@@` contains the first Taylor coefficients of the finite part.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.JointAtOne

open Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The singular terms of the leg at `t = 1` are the stored ones. -/
theorem headTests@@Side@@ : headTestsT @@N@@ Row@@Side@@.system.all Row@@Side@@.leadSum terms@@Side@@
    denominator@@Side@@ @@blocks@@ 1 = true := by
  decide +kernel

/-- **The row @@side@@ one at `t = 1`.** -/
def terms@@Side@@Data : SingularTermsAtOne Row@@Side@@.functions @@k@@ @@K@@ where
  T := terms@@Side@@
  Q := @@Q@@
  R := @@R@@
  n' := denominator@@Side@@
  d := 0
  m₁ := Row@@Side@@.leadSum
  m₂ := Row@@Side@@.entrySum
  hk := by decide
  hQ := by norm_num
  hn := by decide +kernel
  sum := by
    rw [withCols_eq, show cols 1 Row@@Side@@.functions.D.cs = Row@@Side@@.system.all from
      Row@@Side@@.row_sys]
    exact Row@@Side@@.sumTest_system
  centred := by decide +kernel
  fin := Row@@Side@@.finChecks@@k@@
  poles := by decide +kernel
  heads := by
    rw [show Row@@Side@@.functions.D.sys = Row@@Side@@.system.all from Row@@Side@@.row_sys, ← headTestsT_eq]
    exact headTests@@Side@@

/-- The Taylor coefficients of the parts are the stored ones. -/
private theorem parts@@Side@@_test : partsTest terms@@Side@@ @@Q@@ 0 @@K@@ @@N@@
    (heads @@blocks@@) parts@@Side@@ = true := by
  decide +kernel

/-- **The first Taylor coefficients of the finite part.** -/
theorem hasTaylor@@Side@@ {j : ℕ} (hj : j < @@N@@) :
    HasTaylor (@@K@@ + 1) (C partsDenominator@@Side@@ * terms@@Side@@Data.finitePart j) (parts@@Side@@.get j) :=
  partsTest_sound (Q := @@Q@@) (d := 0) (K := @@K@@) parts@@Side@@_test numbers_ok.@@ok@@ hj

end

end QED.FourLoop.GroupV.@@NS@@.JointAtOne
