/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Point

/-!
# The rows are the relations at `x = 9`, part 6
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem T.rows_ok60 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6000) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok61 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6100) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok62 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6200) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok63 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6300) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok64 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6400) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok65 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6500) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok66 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6600) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok67 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6700) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok68 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6800) (nat_lit 100) = true := by
  decide +kernel

theorem T.rows_ok69 : GroupData.rangeAll
    (fun i => S.rowOk (nat_lit 9) (nat_lit 31) (nat_lit 30) T.col
      (T.rel i) (T.r i)) (nat_lit 6900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
