/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Check0
public import QED.FourLoop.SetThree.Num.FinStep.Check1
public import QED.FourLoop.SetThree.Num.FinStep.Check2
public import QED.FourLoop.SetThree.Num.FinStep.Check3
public import QED.FourLoop.SetThree.Num.FinStep.Check4
public import QED.FourLoop.SetThree.Num.FinStep.Check5
public import QED.FourLoop.SetThree.Num.FinStep.Check6
public import QED.FourLoop.SetThree.Num.FinStep.Check7
public import QED.FourLoop.SetThree.Num.FinStep.Check8
public import QED.FourLoop.SetThree.Num.FinStep.Check9
public import QED.FourLoop.SetThree.Num.FinStep.Check10
public import QED.FourLoop.SetThree.Num.FinStep.Check11
public import QED.FourLoop.SetThree.Num.FinStep.Check12
public import QED.FourLoop.SetThree.Num.FinStep.Check13
public import QED.FourLoop.SetThree.Num.FinStep.Check14
public import QED.FourLoop.SetThree.Num.FinStep.Check15
public import QED.FourLoop.SetThree.Num.FinStep.Check16
public import QED.FourLoop.SetThree.Num.FinStep.Check17
public import QED.FourLoop.SetThree.Num.FinStep.Check18
public import QED.FourLoop.SetThree.Num.FinStep.CheckV
public import QED.FourLoop.SetThree.Num.FinStep.CtRow

/-!
# The derivatives of the masters and the vertex from the reductions

All 91 finite checks and the check of the vertex together: `slopeOrder_all` and `vertexOrder_all`. The
hypotheses are the reductions of the masters, of their derivatives and of the pairs to the integrals
`cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- **The derivatives of all masters** from the reductions. -/
theorem slopeOrder_all (hR : ∀ b, RedHolds b) (hS : ∀ a, SlopeHolds a) : ∀ a, SlopeOrder a := by
  intro a
  fin_cases a
  · exact slopeOrder_of check0 hR (hS _)
  · exact slopeOrder_of check1 hR (hS _)
  · exact slopeOrder_of check2 hR (hS _)
  · exact slopeOrder_of check3 hR (hS _)
  · exact slopeOrder_of check4 hR (hS _)
  · exact slopeOrder_of check5 hR (hS _)
  · exact slopeOrder_of check6 hR (hS _)
  · exact slopeOrder_of check7 hR (hS _)
  · exact slopeOrder_of check8 hR (hS _)
  · exact slopeOrder_of check9 hR (hS _)
  · exact slopeOrder_of check10 hR (hS _)
  · exact slopeOrder_of check11 hR (hS _)
  · exact slopeOrder_of check12 hR (hS _)
  · exact slopeOrder_of check13 hR (hS _)
  · exact slopeOrder_of check14 hR (hS _)
  · exact slopeOrder_of check15 hR (hS _)
  · exact slopeOrder_of check16 hR (hS _)
  · exact slopeOrder_of check17 hR (hS _)
  · exact slopeOrder_of check18 hR (hS _)
  · exact slopeOrder_of check19 hR (hS _)
  · exact slopeOrder_of check20 hR (hS _)
  · exact slopeOrder_of check21 hR (hS _)
  · exact slopeOrder_of check22 hR (hS _)
  · exact slopeOrder_of check23 hR (hS _)
  · exact slopeOrder_of check24 hR (hS _)
  · exact slopeOrder_of check25 hR (hS _)
  · exact slopeOrder_of check26 hR (hS _)
  · exact slopeOrder_of check27 hR (hS _)
  · exact slopeOrder_of check28 hR (hS _)
  · exact slopeOrder_of check29 hR (hS _)
  · exact slopeOrder_of check30 hR (hS _)
  · exact slopeOrder_of check31 hR (hS _)
  · exact slopeOrder_of check32 hR (hS _)
  · exact slopeOrder_of check33 hR (hS _)
  · exact slopeOrder_of check34 hR (hS _)
  · exact slopeOrder_of check35 hR (hS _)
  · exact slopeOrder_of check36 hR (hS _)
  · exact slopeOrder_of check37 hR (hS _)
  · exact slopeOrder_of check38 hR (hS _)
  · exact slopeOrder_of check39 hR (hS _)
  · exact slopeOrder_of check40 hR (hS _)
  · exact slopeOrder_of check41 hR (hS _)
  · exact slopeOrder_of check42 hR (hS _)
  · exact slopeOrder_of check43 hR (hS _)
  · exact slopeOrder_of check44 hR (hS _)
  · exact slopeOrder_of check45 hR (hS _)
  · exact slopeOrder_of check46 hR (hS _)
  · exact slopeOrder_of check47 hR (hS _)
  · exact slopeOrder_of check48 hR (hS _)
  · exact slopeOrder_of check49 hR (hS _)
  · exact slopeOrder_of check50 hR (hS _)
  · exact slopeOrder_of check51 hR (hS _)
  · exact slopeOrder_of check52 hR (hS _)
  · exact slopeOrder_of check53 hR (hS _)
  · exact slopeOrder_of check54 hR (hS _)
  · exact slopeOrder_of check55 hR (hS _)
  · exact slopeOrder_of check56 hR (hS _)
  · exact slopeOrder_of check57 hR (hS _)
  · exact slopeOrder_of check58 hR (hS _)
  · exact slopeOrder_of check59 hR (hS _)
  · exact slopeOrder_of check60 hR (hS _)
  · exact slopeOrder_of check61 hR (hS _)
  · exact slopeOrder_of check62 hR (hS _)
  · exact slopeOrder_of check63 hR (hS _)
  · exact slopeOrder_of check64 hR (hS _)
  · exact slopeOrder_of check65 hR (hS _)
  · exact slopeOrder_of check66 hR (hS _)
  · exact slopeOrder_of check67 hR (hS _)
  · exact slopeOrder_of check68 hR (hS _)
  · exact slopeOrder_of check69 hR (hS _)
  · exact slopeOrder_of check70 hR (hS _)
  · exact slopeOrder_of check71 hR (hS _)
  · exact slopeOrder_of check72 hR (hS _)
  · exact slopeOrder_of check73 hR (hS _)
  · exact slopeOrder_of check74 hR (hS _)
  · exact slopeOrder_of check75 hR (hS _)
  · exact slopeOrder_of check76 hR (hS _)
  · exact slopeOrder_of check77 hR (hS _)
  · exact slopeOrder_of check78 hR (hS _)
  · exact slopeOrder_of check79 hR (hS _)
  · exact slopeOrder_of check80 hR (hS _)
  · exact slopeOrder_of check81 hR (hS _)
  · exact slopeOrder_of check82 hR (hS _)
  · exact slopeOrder_of check83 hR (hS _)
  · exact slopeOrder_of check84 hR (hS _)
  · exact slopeOrder_of check85 hR (hS _)
  · exact slopeOrder_of check86 hR (hS _)
  · exact slopeOrder_of check87 hR (hS _)
  · exact slopeOrder_of check88 hR (hS _)
  · exact slopeOrder_of check89 hR (hS _)
  · exact slopeOrder_of check90 hR (hS _)

/-- **The vertex** from the reductions of the masters and of the pairs. -/
theorem vertexOrder_all (hR : ∀ b, RedHolds b) (hP : PairsHold) : VertexOrder :=
  vertexOrder_of checkV hR hP ctHolds

end QED.FourLoop.SetThree.Num.FinStep

end
