/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairCert0
public import QED.FourLoop.SetThree.Num.FinStep.PairCert1
public import QED.FourLoop.SetThree.Num.FinStep.PairCert2
public import QED.FourLoop.SetThree.Num.FinStep.PairCert3
public import QED.FourLoop.SetThree.Num.FinStep.PairCert4
public import QED.FourLoop.SetThree.Num.FinStep.PairCert5
public import QED.FourLoop.SetThree.Num.FinStep.PairCert6
public import QED.FourLoop.SetThree.Num.FinStep.PairCert7

/-!
# The reductions of all bare densities

`pairsHold_of`: the reductions `pairRed` of the bare densities of the 19 pairs hold, if the
reductions in `lev` hold.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- **The reductions of the 19 pairs hold.** -/
theorem pairsHold_of (hL : LevHolds) : PairsHold := by
  simp only [PairsHold, pairs, List.forall_mem_cons]
  exact ⟨pairHoldsA0 hL, pairHoldsA1 hL, pairHoldsB0 hL, pairHoldsB1 hL, pairHoldsB2 hL, pairHoldsC0
    hL, pairHoldsC1 hL, pairHoldsD0 hL, pairHoldsD1 hL, pairHoldsD2 hL, pairHoldsG0 hL,
    pairHoldsG2 hL, pairHoldsH0 hL, pairHoldsH1 hL, pairHoldsI0 hL, pairHoldsI1 hL, pairHoldsJ0
    hL, pairHoldsJ1 hL, pairHoldsJ2 hL, List.forall_mem_nil _⟩

end QED.FourLoop.SetThree.Num.FinStep

end
