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
# The relations tend to zero, part 0
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits0 0 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits1 100 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits2 200 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits3 300 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits4 400 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits5 500 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits6 600 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits7 700 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits8 800 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits9 900 100

end QED.FourLoop.LoopD.NumD.Solution
