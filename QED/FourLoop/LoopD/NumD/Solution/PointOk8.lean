/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Point

/-!
# The rows are the relations at `x = 9`, part 8
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem T.rows_ok80 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8000) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok81 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8100) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok82 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8200) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok83 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8300) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok84 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8400) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok85 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8500) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok86 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8600) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok87 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8700) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok88 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8800) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok89 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 8900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
