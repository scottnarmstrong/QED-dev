/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg02
public import QED.FourLoop.LoopA.NumA.Row.Leg03

/-!
# The joint of the legs 2 and 3
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The differences of the two rows. -/
def hs2 : List (ℕ × ℕ) :=
  [(0, 60195), (0, 24753), (0, 1073880), (0, 2171145), (0, 695628), (0, 1263906), (0, 1745647524),
   (0, 0), (0, 32028), (0, 77670738), (0, 23088), (0, 249624413928), (0, 617519267), (0, 83841),
   (0, 66255192), (0, 249436604088), (0, 250592240646), (0, 21706488), (0, 2447199),
   (0, 1155637044), (0, 68184018), (0, 0), (0, 34644132), (0, 611275545), (0, 221174604),
   (0, 1277269), (0, 6857582130), (0, 376337340), (0, 3460807062), (0, 1479470724),
   (0, 1417359897), (0, 756), (0, 0), (0, 6147), (0, 1130962569), (0, 1900375911), (0, 2860366716),
   (0, 617528084), (0, 68802615), (0, 0), (0, 38307507), (0, 93891654), (0, 1890), (0, 164866524),
   (0, 201884568864), (0, 0), (0, 0), (0, 3709428342), (0, 2548905), (0, 177317445240),
   (0, 46017835404), (0, 5979203037), (0, 13434527637), (0, 298828524336), (0, 510033365),
   (0, 600814596), (0, 114410), (0, 0)]

theorem joint2_test : jointTest 1 cs 7 256 3 1 0
    (finEnds leg2 leg3) hs2 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
