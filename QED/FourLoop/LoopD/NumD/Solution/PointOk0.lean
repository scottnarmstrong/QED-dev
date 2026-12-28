/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Point

/-!
# The rows are the relations at `x = 9`, part 0
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem T.rows_ok0 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 0) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok1 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 100) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok2 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 200) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok3 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 300) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok4 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 400) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok5 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 500) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok6 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 600) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok7 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 700) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok8 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 800) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok9 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
