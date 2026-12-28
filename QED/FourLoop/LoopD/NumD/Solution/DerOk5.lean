/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Derivs
public import QED.FourLoop.LoopD.NumD.Solution.Equations
public import QED.FourLoop.LoopB.SolvedSystemText
public meta import QED.FourLoop.LoopB.SolvedSystemText

/-!
# The test of the equations, part 5
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

solved_der_group D T S DG3 QED.FourLoop.LoopD.NumD.System3.tab 48 16

solved_der_group D T S DG8 QED.FourLoop.LoopD.NumD.System3.tab 128 16

solved_der_group D T S DG15 QED.FourLoop.LoopD.NumD.System3.tab 240 16

end QED.FourLoop.LoopD.NumD.Solution
