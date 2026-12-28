/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStoredEnds
public import QED.FourLoop.LoopA.NumA.Row.Data
public import QED.FourLoop.LoopA.NumA.Row.Joint00
public import QED.FourLoop.LoopA.NumA.Row.Joint02
public import QED.FourLoop.LoopA.NumA.Row.Joint04
public import QED.FourLoop.LoopA.NumA.Row.Joint05
public import QED.FourLoop.LoopA.NumA.Row.Joint07
public import QED.FourLoop.LoopA.NumA.Row.Joint08
public import QED.FourLoop.LoopA.NumA.Row.Sing01Head
public import QED.FourLoop.LoopA.NumA.Row.Sing03Head
public import QED.FourLoop.LoopA.NumA.Row.Sing06Head

/-!
# The small checks: points, errors and their sum
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem pts_ok : stored.endsTest badList = true := by
  decide +kernel

theorem leg0_ok : stored.legTest 0 = true := by
  decide +kernel

theorem leg1_ok : stored.legTest 1 = true := by
  decide +kernel

theorem leg2_ok : stored.legTest 2 = true := by
  decide +kernel

theorem leg3_ok : stored.legTest 3 = true := by
  decide +kernel

theorem leg4_ok : stored.legTest 4 = true := by
  decide +kernel

theorem leg5_ok : stored.legTest 5 = true := by
  decide +kernel

theorem leg6_ok : stored.legTest 6 = true := by
  decide +kernel

theorem leg7_ok : stored.legTest 7 = true := by
  decide +kernel

theorem leg8_ok : stored.legTest 8 = true := by
  decide +kernel

theorem far_ok : stored.farTests N = true := by
  decide +kernel

theorem joint0_err : stored.jointTests N 1 256 hs0 = true := by
  decide +kernel

theorem joint2_err : stored.jointTests N 3 256 hs2 = true := by
  decide +kernel

theorem joint4_err : stored.jointTests N 5 256 hs4 = true := by
  decide +kernel

theorem joint5_err : stored.jointTests N 6 256 hs5 = true := by
  decide +kernel

theorem joint7_err : stored.jointTests N 8 256 hs7 = true := by
  decide +kernel

theorem joint8_err : stored.jointTests N 9 256 hs8 = true := by
  decide +kernel

theorem sing1_err : stored.errTest N 2
    (fun i => |Stored.finQ (Packed.rows 275 3 rowsOfSing01) Sing01.data.n i|) = true := by
  decide +kernel

theorem sing3_err : stored.errTest N 4
    (fun i => |Stored.finQ (Packed.rows 449 11 rowsOfSing03) Sing03.data.n i|) = true := by
  decide +kernel

theorem sing6_err : stored.errTest N 7
    (fun i => |Stored.finQ (Packed.rows 273 4 rowsOfSing06) Sing06.data.n i|) = true := by
  decide +kernel

theorem total_ok : decide (stored.totalQ N ≤ radius) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
