/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Relations
public import QED.FourLoop.LoopB.SolvedPointText
public meta import QED.FourLoop.LoopB.SolvedPointText

/-!
# The rows of the matrix of the solution at `x = 9` modulo `31`
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopD.NumD.System in
solved_matrix T tab 9 31

end QED.FourLoop.LoopD.NumD.Solution
