/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg00
public import QED.FourLoop.LoopA.NumA.Row.Leg01

/-!
# The joint of the legs 0 and 1
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The differences of the two rows. -/
def hs0 : List (ℕ × ℕ) :=
  [(0, 73245), (0, 18690), (0, 3342546), (0, 2191168), (0, 1895868), (0, 3485724), (0, 749473002),
   (0, 17103), (0, 37410), (0, 166650048), (0, 55554), (0, 167002774488), (0, 1235002246),
   (0, 61675), (0, 51382350), (0, 167304171636), (0, 166811291604), (0, 889062480), (0, 2543448),
   (0, 492880104), (0, 145932354), (0, 32541), (0, 1059793713), (0, 406467621), (0, 70402518),
   (0, 329378), (0, 730102131), (0, 135998136), (0, 1191125376), (0, 1589970816), (0, 932469291),
   (0, 0), (0, 0), (0, 0), (0, 2473998366), (0, 3724921035), (0, 5870003634), (0, 1235031070),
   (0, 200104209), (0, 0), (0, 104642313), (0, 61398300), (0, 0), (0, 296858184), (0, 19681582908),
   (0, 11653), (0, 0), (0, 7422871419), (0, 888411), (0, 202373182350), (0, 19686555807),
   (0, 3668457701), (0, 5591109712), (0, 141868363767), (0, 855788443), (0, 422957484),
   (0, 210100), (0, 0)]

theorem joint0_test : jointTest 1 cs 7 256 1 1 0
    (finEnds leg0 leg1) hs0 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
