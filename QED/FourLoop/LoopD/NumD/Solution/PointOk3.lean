/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Point

/-!
# The rows are the relations at `x = 9`, part 3
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem T.rows_ok30 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3000) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok31 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3100) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok32 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3200) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok33 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3300) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok34 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3400) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok35 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3500) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok36 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3600) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok37 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3700) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok38 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3800) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok39 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 3900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
