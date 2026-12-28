/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Relations
public import QED.FourLoop.LoopD.NumD.System3.All
public import QED.FourLoop.LoopB.SolvedEquations

/-!
# The values of the columns of the solution
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

/-- **The values of the columns**: those of the labels in the table of the relations, and
after them the derivatives of the functions. -/
noncomputable def W (d x : ℝ) (c : ℕ) : ℝ :=
  GroupData.joinVal System.K System.value System3.value System3.K d x (T.back c)

end QED.FourLoop.LoopD.NumD.Solution
