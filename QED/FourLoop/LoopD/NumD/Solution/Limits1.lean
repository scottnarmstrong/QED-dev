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
# The relations tend to zero, part 1
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits10 1000 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits11 1100 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits12 1200 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits13 1300 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits14 1400 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits15 1500 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits16 1600 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits17 1700 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits18 1800 100

open QED.FourLoop.LoopD.NumD.System in
solved_vanish T tab QED.FourLoop.LoopD.NumD.System3.tab T.limits19 1900 100

end QED.FourLoop.LoopD.NumD.Solution
