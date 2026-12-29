/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.EndTest00
public import QED.FourLoop.GroupV.SetThree.RowBelow.EndTest01
public import QED.FourLoop.GroupV.SetThree.RowBelow.EndTest02

/-!
# The row for `0 < t < 1` at `t = 0`

`finCon_atZero` states all conditions for the limit of the row at `t = 0`, and `finCon_eq` gives
the weights of the limits of the functions of the row.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The degrees of the further rows. -/
theorem furtherDeg_used : furtherDeg further.used 42 = true := by decide +kernel

/-- The functions with a limit in the block 0. -/
theorem conTest_atZero0 : (block0_0.finEnd atZero0.den atZero0.w atZero0.coef).conTest
    (fun j => .bd (functionExponents.get j) 16) limits.get (0 + 0) size = true := by
  decide +kernel

/-- The test of the block 0 without the functions of the row. -/
theorem endHead_atZero0 : finEndHead block0_0 system.all atZero0 further.used
    (fun a => .bd (furtherExponents.get a) 16) size 0 42 7 = true := by
  decide +kernel

/-- **The test of the block 0.** -/
theorem endOk_atZero0 : FinEndOk block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 (fun a => .bd (furtherExponents.get a) 16) limits.get
    limitWeights.get size 0 42 7 [160, 60, 40, 34, 15, 15, 15, 15] :=
  ⟨endHead_atZero0, by decide +kernel, List.ne_nil_of_length_pos (by decide +kernel),
    atZeroPart0_0,
    atZeroPart0_160,
    atZeroPart0_220,
    atZeroPart0_260,
    atZeroPart0_294,
    atZeroPart0_309,
    atZeroPart0_324,
    atZeroPart0_339, trivial⟩

/-- The functions with a limit in the block 1. -/
theorem conTest_atZero1 : (block0_1.finEnd atZero1.den atZero1.w atZero1.coef).conTest
    (fun j => .bd (functionExponents.get j) 16) limits.get (0 + 0) size = true := by
  decide +kernel

/-- The test of the block 1 without the functions of the row. -/
theorem endHead_atZero1 : finEndHead block0_1 system.all atZero1 further.used
    (fun a => .bd (furtherExponents.get a) 16) size 0 42 5 = true := by
  decide +kernel

/-- **The test of the block 1.** -/
theorem endOk_atZero1 : FinEndOk block0_1 system.all leadSum atZero1 further.used
    functionExponents.get 16 (fun a => .bd (furtherExponents.get a) 16) limits.get
    (fun _ => 0) size 0 42 5 [280, 74] :=
  ⟨endHead_atZero1, by decide +kernel, List.ne_nil_of_length_pos (by decide +kernel),
    atZeroPart1_0,
    atZeroPart1_280, trivial⟩

/-- **The conditions of the row at `t = 0`.** -/
theorem finCon_atZero : FinCon [(block0_0, atZero0), (block0_1, atZero1)] system.all size 0 3 16 0
    42
    further.used (fun j => .bd (functionExponents.get j) 16)
    (fun a => .bd (furtherExponents.get a) 16) limits.get :=
  finCon_of (by simpa using ⟨⟨small0_0.1, rfl, rfl, rfl⟩, small0_1.1, rfl, rfl, rfl⟩) (by norm_num)
    sumTest_system furtherDeg_used (by simpa using ⟨conTest_atZero0, conTest_atZero1⟩)
    (by simpa using ⟨⟨limitWeights.get, _, _, endOk_atZero0⟩, fun _ => 0, _, _, endOk_atZero1⟩)

/-- The common denominator of the weights of the limits. -/
def limitDenominator : ℕ := 307408039750782552637440 * 2 ^ 340 * 16 ^ 28

/-- **The weights of the limits of the functions at `t = 0`.** -/
theorem finCon_eq (j : ℕ) (hj : j < size) : finCon [(block0_0, atZero0), (block0_1, atZero1)] 0 3
    16 0 42
    further.used (fun j => .bd (functionExponents.get j) 16) limits.get j =
      limitWeights.get j / limitDenominator := by
  have h0 := (finEndTest_sound (R := 3) (Q := 16) rfl rfl (by decide) furtherDeg_used
    endOk_atZero0).2.2 j hj
  have h1 := (finEndTest_sound (R := 3) (Q := 16) rfl rfl (by decide) furtherDeg_used
    endOk_atZero1).2.2 j hj
  rw [Int.cast_zero, zero_div] at h1
  have h2 : atZero0.den * 2 ^ block0_0.P * 16 ^ block0_0.L.D * 16 ^ min 42 (7 - 1) =
      limitDenominator := by decide +kernel
  simp only [finCon, endCon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (congrArg₂ (· + ·) h0 h1).trans ?_
  rw [add_zero, ← h2]
  push_cast
  rfl

end QED.FourLoop.GroupV.SetThree.RowBelow
