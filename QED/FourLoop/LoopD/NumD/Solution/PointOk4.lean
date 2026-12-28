/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Point

/-!
# The rows are the relations at `x = 9`, part 4
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem T.rows_ok40 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4000) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok41 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4100) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok42 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4200) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok43 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4300) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok44 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4400) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok45 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4500) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok46 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4600) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok47 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4700) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok48 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4800) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok49 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 4900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
