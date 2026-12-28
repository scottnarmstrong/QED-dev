/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg08
public import QED.FourLoop.LoopA.NumA.Row.Leg09

/-!
# The joint of the legs 8 and 9
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The differences of the two rows. -/
def hs8 : List (ℕ × ℕ) :=
  [(0, 1682163388), (0, 7230449), (0, 3161602316), (0, 1600039798), (0, 73485781), (0, 337788093),
   (0, 17529651245), (0, 1667703632), (0, 1667706874), (0, 482848531852), (0, 4352),
   (0, 5121775430), (0, 756711600), (0, 1667706266), (0, 20300289629), (0, 2225055208),
   (0, 617985023), (0, 4256003251), (0, 10688300), (0, 2451067904), (0, 227793256683), (0, 1437),
   (0, 2739045680), (0, 2501663176), (0, 1254318209), (0, 1055783171), (0, 4046298128),
   (0, 1107371850), (0, 123987308134), (0, 1547094874), (0, 2357732825), (0, 1237), (0, 86223367),
   (0, 48), (0, 5167335425), (0, 1800178105), (0, 56491062828), (0, 2192648314), (0, 7447929800),
   (0, 0), (0, 18124102057), (0, 4567138090), (0, 98581), (0, 21040882570), (0, 144577666),
   (0, 2024015856), (0, 0), (0, 4625828352), (0, 5939052470), (0, 478793464642), (0, 32193019975),
   (0, 5046365175), (0, 3469630021), (0, 65453072091), (0, 4239008488), (0, 3226838228),
   (0, 2169137426), (0, 13872542921)]

theorem joint8_test : jointTest 1 cs 7 256 32 1 10
    (farEnds leg8 (legFar.map Prod.fst)) hs8 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
