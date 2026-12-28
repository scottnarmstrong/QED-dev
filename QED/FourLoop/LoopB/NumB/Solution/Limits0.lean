/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Solution.Columns
public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText

/-!
# The relations tend to zero, part 0
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Solution

solved_limits F T System.value F.limits0 0 400

solved_limits F T System.value F.limits1 400 400

solved_limits F T System.value F.limits2 800 400

solved_limits F T System.value F.limits3 1200 400

end QED.FourLoop.LoopB.NumB.Solution
