/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Bounds.B0
public import QED.FourLoop.LoopC.NumC.Bounds.B1
public import QED.FourLoop.LoopC.NumC.Bounds.B2
public import QED.FourLoop.LoopC.NumC.Bounds.B3
public import QED.FourLoop.LoopC.NumC.Bounds.B4
public import QED.FourLoop.LoopC.NumC.Bounds.B5
public import QED.FourLoop.LoopC.NumC.Bounds.B6
public import QED.FourLoop.LoopC.NumC.Bounds.B7
public import QED.FourLoop.LoopC.NumC.Bounds.B8
public import QED.FourLoop.LoopC.NumC.Bounds.B9
public import QED.FourLoop.LoopC.NumC.Bounds.B10
public import QED.FourLoop.LoopC.NumC.Bounds.B11

/-!
# The bounds and the decay of all functions of the row

* `funs`: the labels of the functions in the order of the row, with their bounds and exponents;
* `funs_ok`: **all bounds and exponents are proved**.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Bounds

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB

/-- All labels with their bounds and exponents. -/
def funs : List (ℕ × (ℕ × ℕ) × ℕ × ℕ) :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10
  ++ part11

/-- **The bounds and the exponents of all functions.** -/
theorem funs_ok : Funs funs :=
  part0_ok.append part1_ok |>.append part2_ok |>.append part3_ok |>.append part4_ok |>.append
  part5_ok |>.append part6_ok |>.append part7_ok |>.append part8_ok |>.append part9_ok |>.append
  part10_ok |>.append part11_ok

end QED.FourLoop.LoopC.NumC.Bounds

end
