/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Bounds.B0
public import QED.FourLoop.LoopB.NumB.Bounds.B1
public import QED.FourLoop.LoopB.NumB.Bounds.B2
public import QED.FourLoop.LoopB.NumB.Bounds.B3
public import QED.FourLoop.LoopB.NumB.Bounds.B4
public import QED.FourLoop.LoopB.NumB.Bounds.B5
public import QED.FourLoop.LoopB.NumB.Bounds.B6
public import QED.FourLoop.LoopB.NumB.Bounds.B7
public import QED.FourLoop.LoopB.NumB.Bounds.B8
public import QED.FourLoop.LoopB.NumB.Bounds.B9
public import QED.FourLoop.LoopB.NumB.Bounds.B10
public import QED.FourLoop.LoopB.NumB.Bounds.B11

/-!
# The bounds of all functions of the row

* `table`: the labels of the functions in the order of the row, with their bounds and powers;
* `bound_by`: **the bound of each function**, `|F i x| ≤ B * x ^ (-pw)` for `x ≥ 1`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Bounds

open QED.FourLoop.LoopB.NumberB

/-- All labels with their bounds and powers. -/
def table : List (ℕ × ℕ × ℕ) :=
  table0 ++ table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9
  ++ table10 ++ table11

theorem known : Known table :=
  known0.append known1 |>.append known2 |>.append known3 |>.append known4 |>.append known5
  |>.append known6 |>.append known7 |>.append known8 |>.append known9 |>.append known10 |>.append
  known11

theorem length_table : table.length = 155 := by decide +kernel

/-- **The bound of each function of the row.** -/
theorem bound_by (i : Fin 155) :
    BoundBy (labelAt table i) (lookB table (labelAt table i)) (lookPw table (labelAt table i)) :=
  known.boundBy (i.2.trans_eq length_table.symm)

end QED.FourLoop.LoopB.NumB.Bounds

end
