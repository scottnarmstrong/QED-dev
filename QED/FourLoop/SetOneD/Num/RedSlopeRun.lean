/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedSlopeCheck
import Mathlib.Tactic.IntervalCases

/-!
# The kernel checks of the derivatives of the masters: the run

`slope_check`: the combinations `slopeItems a` are zero for the 36 masters `a`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Red

theorem slope_check0 : linK relW relD relTree fac₂ (slopeItems 0) = true := by
  decide +kernel

theorem slope_check1 : linK relW relD relTree fac₂ (slopeItems 1) = true := by
  decide +kernel

theorem slope_check2 : linK relW relD relTree fac₂ (slopeItems 2) = true := by
  decide +kernel

theorem slope_check3 : linK relW relD relTree fac₂ (slopeItems 3) = true := by
  decide +kernel

theorem slope_check4 : linK relW relD relTree fac₂ (slopeItems 4) = true := by
  decide +kernel

theorem slope_check5 : linK relW relD relTree fac₂ (slopeItems 5) = true := by
  decide +kernel

theorem slope_check6 : linK relW relD relTree fac₂ (slopeItems 6) = true := by
  decide +kernel

theorem slope_check7 : linK relW relD relTree fac₂ (slopeItems 7) = true := by
  decide +kernel

theorem slope_check8 : linK relW relD relTree fac₂ (slopeItems 8) = true := by
  decide +kernel

theorem slope_check9 : linK relW relD relTree fac₂ (slopeItems 9) = true := by
  decide +kernel

theorem slope_check10 : linK relW relD relTree fac₂ (slopeItems 10) = true := by
  decide +kernel

theorem slope_check11 : linK relW relD relTree fac₂ (slopeItems 11) = true := by
  decide +kernel

theorem slope_check12 : linK relW relD relTree fac₂ (slopeItems 12) = true := by
  decide +kernel

theorem slope_check13 : linK relW relD relTree fac₂ (slopeItems 13) = true := by
  decide +kernel

theorem slope_check14 : linK relW relD relTree fac₂ (slopeItems 14) = true := by
  decide +kernel

theorem slope_check15 : linK relW relD relTree fac₂ (slopeItems 15) = true := by
  decide +kernel

theorem slope_check16 : linK relW relD relTree fac₂ (slopeItems 16) = true := by
  decide +kernel

theorem slope_check17 : linK relW relD relTree fac₂ (slopeItems 17) = true := by
  decide +kernel

theorem slope_check18 : linK relW relD relTree fac₂ (slopeItems 18) = true := by
  decide +kernel

theorem slope_check19 : linK relW relD relTree fac₂ (slopeItems 19) = true := by
  decide +kernel

theorem slope_check20 : linK relW relD relTree fac₂ (slopeItems 20) = true := by
  decide +kernel

theorem slope_check21 : linK relW relD relTree fac₂ (slopeItems 21) = true := by
  decide +kernel

theorem slope_check22 : linK relW relD relTree fac₂ (slopeItems 22) = true := by
  decide +kernel

theorem slope_check23 : linK relW relD relTree fac₂ (slopeItems 23) = true := by
  decide +kernel

theorem slope_check24 : linK relW relD relTree fac₂ (slopeItems 24) = true := by
  decide +kernel

theorem slope_check25 : linK relW relD relTree fac₂ (slopeItems 25) = true := by
  decide +kernel

theorem slope_check26 : linK relW relD relTree fac₂ (slopeItems 26) = true := by
  decide +kernel

theorem slope_check27 : linK relW relD relTree fac₂ (slopeItems 27) = true := by
  decide +kernel

theorem slope_check28 : linK relW relD relTree fac₂ (slopeItems 28) = true := by
  decide +kernel

theorem slope_check29 : linK relW relD relTree fac₂ (slopeItems 29) = true := by
  decide +kernel

theorem slope_check30 : linK relW relD relTree fac₂ (slopeItems 30) = true := by
  decide +kernel

theorem slope_check31 : linK relW relD relTree fac₂ (slopeItems 31) = true := by
  decide +kernel

theorem slope_check32 : linK relW relD relTree fac₂ (slopeItems 32) = true := by
  decide +kernel

theorem slope_check33 : linK relW relD relTree fac₂ (slopeItems 33) = true := by
  decide +kernel

theorem slope_check34 : linK relW relD relTree fac₂ (slopeItems 34) = true := by
  decide +kernel

theorem slope_check35 : linK relW relD relTree fac₂ (slopeItems 35) = true := by
  decide +kernel

/-- **The checks of the derivatives.** -/
theorem slope_check (a : ℕ) (ha : a < 36) :
    linK relW relD relTree fac₂ (slopeItems a) = true := by
  interval_cases a
  · exact slope_check0
  · exact slope_check1
  · exact slope_check2
  · exact slope_check3
  · exact slope_check4
  · exact slope_check5
  · exact slope_check6
  · exact slope_check7
  · exact slope_check8
  · exact slope_check9
  · exact slope_check10
  · exact slope_check11
  · exact slope_check12
  · exact slope_check13
  · exact slope_check14
  · exact slope_check15
  · exact slope_check16
  · exact slope_check17
  · exact slope_check18
  · exact slope_check19
  · exact slope_check20
  · exact slope_check21
  · exact slope_check22
  · exact slope_check23
  · exact slope_check24
  · exact slope_check25
  · exact slope_check26
  · exact slope_check27
  · exact slope_check28
  · exact slope_check29
  · exact slope_check30
  · exact slope_check31
  · exact slope_check32
  · exact slope_check33
  · exact slope_check34
  · exact slope_check35

end QED.FourLoop.QuenchedLoop.Num.Red
