/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolRows0
public import QED.FourLoop.LoopB.NumB.System.SolRows1
public import QED.FourLoop.LoopB.NumB.System.SolRows2
public import QED.FourLoop.LoopB.NumB.System.SolRows3
public import QED.FourLoop.LoopB.NumB.System.SolRows4

/-!
# The table of the rows
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

/-- The rows with their certificates. -/
noncomputable def rowTab (i : ℕ) : SRow :=
  (q0 ++ q1 ++ q2 ++ q3 ++ q4).getD i noRow

end QED.FourLoop.LoopB.NumB.System
