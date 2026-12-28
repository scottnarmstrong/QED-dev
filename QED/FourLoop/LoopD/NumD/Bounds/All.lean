/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Bounds.B0
public import QED.FourLoop.LoopD.NumD.Bounds.B1
public import QED.FourLoop.LoopD.NumD.Bounds.B2
public import QED.FourLoop.LoopD.NumD.Bounds.B3
public import QED.FourLoop.LoopD.NumD.Bounds.B4
public import QED.FourLoop.LoopD.NumD.Bounds.B5
public import QED.FourLoop.LoopD.NumD.Bounds.B6
public import QED.FourLoop.LoopD.NumD.Bounds.B7
public import QED.FourLoop.LoopD.NumD.Bounds.B8
public import QED.FourLoop.LoopD.NumD.Bounds.B9
public import QED.FourLoop.LoopD.NumD.Bounds.B10
public import QED.FourLoop.LoopD.NumD.Bounds.B11
public import QED.FourLoop.LoopD.NumD.Bounds.B12
public import QED.FourLoop.LoopD.NumD.Bounds.B13
public import QED.FourLoop.LoopD.NumD.Bounds.B14
public import QED.FourLoop.LoopD.NumD.Bounds.B15
public import QED.FourLoop.LoopD.NumD.Bounds.B16
public import QED.FourLoop.LoopD.NumD.Bounds.B17
public import QED.FourLoop.LoopD.NumD.Bounds.Two

/-!
# The bounds and the decay of all single labels of the row

* `funs`: the labels without or with one numerator, with their bounds and exponents;
* `funs_ok`: **their bounds and exponents are proved**; the labels with two numerators are in
  `two`.
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Bounds

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB

/-- The labels without or with one numerator, with their bounds and exponents. -/
def funs : List (ℕ × (ℕ × ℕ) × ℕ × ℕ) :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10
  ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17

/-- **The bounds and the exponents of the functions.** -/
theorem funs_ok : Funs funs :=
  part0_ok.append part1_ok |>.append part2_ok |>.append part3_ok |>.append part4_ok |>.append
  part5_ok |>.append part6_ok |>.append part7_ok |>.append part8_ok |>.append part9_ok |>.append
  part10_ok |>.append part11_ok |>.append part12_ok |>.append part13_ok |>.append part14_ok
  |>.append part15_ok |>.append part16_ok |>.append part17_ok

end QED.FourLoop.LoopD.NumD.Bounds

end
