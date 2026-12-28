/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.Data
public import QED.FourLoop.LoopD.NumD.Row.EndHead
public import QED.FourLoop.LoopD.NumD.Row.Joint00
public import QED.FourLoop.LoopD.NumD.Row.Joint01
public import QED.FourLoop.LoopD.NumD.Row.Joint03
public import QED.FourLoop.LoopD.NumD.Row.Joint04
public import QED.FourLoop.LoopD.NumD.Row.Sing02Head

/-!
# The small checks: points, errors and their sum
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage

noncomputable section

theorem pts_ok : stored.ptsTest badList = true := by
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

theorem far_ok : stored.farTests N = true := by
  decide +kernel

theorem joint0_err : stored.jointTests N 1 320 hs0 = true := by
  decide +kernel

theorem joint1_err : stored.jointTests N 2 320 hs1 = true := by
  decide +kernel

theorem joint3_err : stored.jointTests N 4 320 hs3 = true := by
  decide +kernel

theorem joint4_err : stored.jointTests N 5 320 hs4 = true := by
  decide +kernel

theorem sing2_err : stored.errTest N 3
    (fun i => |Stored.finQ (Packed.rows 348 7 rowsOfSing02) Sing02.data.n i|) = true := by
  decide +kernel

/-- The target at `x = 1`. -/
def tgtQ (i : ℕ) : ℚ := quotOne (tgt.getD i ([], [])) * tgtFactor

/-- The relations at `x = 1`. -/
def relQ (r i : ℕ) : ℚ := quotOne ((relList.getD r []).getD i ([], []))

theorem end_err : stored.errTest N 0
    (fun i => |tgtQ i - Stored.finQ (Packed.rows 1348 6 rowsOfEnd) End.data.n i|) = true := by
  decide +kernel

theorem rel_ok : Stored.relTest N (Packed.rows 1348 6 rowsOfEnd)
    6 relQ [] = true := by
  decide +kernel

theorem total_ok : decide (stored.totalQ N ≤ radius) = true := by
  decide +kernel

theorem startWeight_ok : decide (startWeight = startVal legFar 0 1) = true := by
  decide +kernel

end

end QED.FourLoop.LoopD.NumD.Row
