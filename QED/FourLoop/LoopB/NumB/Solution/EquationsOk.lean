/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Solution.Equations
public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText

/-!
# The test of the equations
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Solution

solved_part_ders D T S E H0 0 78

solved_part_ders D T S E H1 78 77

solved_limits D T System.value D.limits 0 155

end QED.FourLoop.LoopB.NumB.Solution
