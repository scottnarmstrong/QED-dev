/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterJoin
public import QED.FourLoop.SetThree.CounterVertexAssembly
public import QED.FourLoop.SetThree.ShareOne

/-!
# The metric rows of the counterterm graphs from the shares of level two

`counterFormula_of_levelTwo` is `CounterFormula X D`, the value of the metric rows of the 71 graphs
of group III with counterterms, from one hypothesis: `LevelTwoFormula X D`, the values of the shares
of level `2`. The values of the graphs for free counterterms (`counterVertexFormula`) and of the
share of level `1` (`levelOneFormula`) are proved. The hypothesis is proved as `levelTwo_of_long`
(MetricShare.lean) with `longHalf` (LevelLongRest.lean).
-/

@[expose] public section

open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree

variable {X : Params} {D : Ct}

/-- **The value of the metric rows of the 71 graphs with counterterms**, from the values of the
shares of level `2`. -/
theorem counterFormula_of_levelTwo (h : Physical X) (hd : lower X D) (h2 : LevelTwoFormula X D) :
    CounterFormula X D :=
  counterFormula h hd (counterVertexFormula h h.he hd) (levelOneFormula h h.he hd) h2

end QED.FourLoop.SetThree

end
