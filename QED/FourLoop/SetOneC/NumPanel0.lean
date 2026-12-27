/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPanel0Data

/-!
# Group I(c), decimals: the tests on the first panel `(0, 1 / 2]`

The finite tests `Digits.FirstData.Tests` for the data of this panel, and the
comparison with the approximate solution on `[1 / 2, 3 / 4]` at the common end point.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.Panel0

theorem residual0 :
    rows 28 273 313 5 267 den sol0 sol0 eqs = true := by decide +kernel

theorem residual1 :
    rows 28 273 313 5 267 den sol1 sol1 eqs = true := by decide +kernel

theorem residual2 :
    rows 28 273 313 5 267 den sol2 sol2 eqs = true := by decide +kernel

theorem match_test :
    matchAll 28 2 0 1 2 den eqs Path.firstDen Path.firstNum = true := by decide +kernel

theorem rate_test :
    rateAll 0 1 64 5101704438476101816320 57 10 wt ((tl Path.firstDen).map (Int.mul (hd (tl
      Path.firstDen)))) (rests (tl Path.firstDen) Path.firstNum) 16 = true := by decide +kernel

theorem size_test :
    errAll 1 2147484 eqs wt = true := by decide +kernel

theorem sign_test :
    signs 1 100 (tl Path.firstDen) Path.firstNum wt = true := by decide +kernel

theorem origin_test :
    Path.originTest 273 252 135135 data.P = true := by decide +kernel

theorem integral0_0 :
    row 34 273 320 4 269 denInt sol0 sol0_18 eqnInt0 = true := by decide +kernel

theorem integral0_1 :
    row 34 273 320 4 269 denInt sol1 sol1_18 eqnInt0 = true := by decide +kernel

theorem integral0_2 :
    row 34 273 320 4 269 denInt sol2 sol2_18 eqnInt0 = true := by decide +kernel

theorem match_int0 :
    matchAll 34 64 0 1 2 denInt [eqnInt0] (Path.startDen ++ List.replicate 7 0)
      [Path.startNum.getD 0 []] = true := by decide +kernel

theorem rate_int0 :
    rateAll 0 1 64 185146368200457655959945216 938 1 wt (Path.startDen.drop 4 ++ List.replicate
      7 0) [Path.startNum.getD 0 []] 16 = true := by decide +kernel

theorem integral1_0 :
    row 34 273 320 4 269 denInt sol0 sol0_19 eqnInt1 = true := by decide +kernel

theorem integral1_1 :
    row 34 273 320 4 269 denInt sol1 nil eqnInt1 = true := by decide +kernel

theorem integral1_2 :
    row 34 273 320 4 269 denInt sol2 nil eqnInt1 = true := by decide +kernel

theorem match_int1 :
    matchAll 34 64 0 1 2 denInt [eqnInt1] (Path.startDen ++ List.replicate 7 0)
      [Path.startNum.getD 1 []] = true := by decide +kernel

theorem rate_int1 :
    rateAll 0 1 64 185146368200457655959945216 938 1 wt (Path.startDen.drop 4 ++ List.replicate
      7 0) [Path.startNum.getD 1 []] 16 = true := by decide +kernel

/-- **The tests on the first panel.** -/
theorem tests : data.Tests where
  length := by decide +kernel
  side := by decide +kernel
  pos := by decide +kernel
  lengths := by decide +kernel
  residual := by
    intro σ; fin_cases σ
    exacts [residual0, residual1, residual2]
  system := match_test
  rate := rate_test
  size := size_test
  sign := sign_test
  origin := origin_test
  side' := by decide +kernel
  residual₁ := by
    intro σ; fin_cases σ
    exacts [integral0_0, integral0_1, integral0_2]
  system₁ := match_int0
  rate₁ := rate_int0
  noInh₂ := by decide +kernel
  residual₂ := by
    intro σ; fin_cases σ
    exacts [integral1_0, integral1_1, integral1_2]
  system₂ := match_int1
  rate₂ := rate_int1
  posY := by decide +kernel
  growth := by decide +kernel
  bound := by decide +kernel
  bound₁ := by decide +kernel
  bound₂ := by decide +kernel

/-- **The passage at `x = 1 / 2`** to the approximate solution on `[1 / 2, 3 / 4]`. -/
theorem joins : data.Joins := by
  unfold Digits.FirstData.Joins
  decide +kernel

end QED.FourLoop.DressedLoop.Num.Panel0

end
