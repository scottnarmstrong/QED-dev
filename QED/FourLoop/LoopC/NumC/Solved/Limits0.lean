/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.Relations
public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText

/-!
# The relations tend to zero
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC

solved_limits F T Solution.value F.limits0 0 400

solved_limits F T Solution.value F.limits1 400 400

solved_limits F T Solution.value F.limits2 800 400

solved_limits F T Solution.value F.limits3 1200 400

solved_limits F T Solution.value F.limits4 1600 263

solved_limits F T Solution.value F.limits5 1863 1

end QED.FourLoop.LoopC.NumC.Solved
