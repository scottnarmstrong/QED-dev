/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Relations
public import QED.FourLoop.LoopD.NumD.System3.All
public import QED.FourLoop.LoopB.SolvedSystemText
public meta import QED.FourLoop.LoopB.SolvedSystemText

/-!
# The relations tend to zero, part 12
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits120 12000 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits121 12100 1

end QED.FourLoop.LoopD.NumD.Solution
