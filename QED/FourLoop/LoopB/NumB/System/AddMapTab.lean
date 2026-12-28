/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public import QED.FourLoop.LoopB.Relations
public meta import QED.FourLoop.LoopB.Relations

/-!
# The tables of the families, as lists of numbers

`add_mapTab_eq`: they are the tables of the families of the integrals.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

/-- The tables of the families. -/
def add_mapTab : ℕ → List (List ℤ)
  | 0 => rows% prob.tab 0
  | 1 => rows% prob.tab 1
  | 2 => rows% prob.tab 2
  | 3 => rows% prob.tab 3
  | 4 => rows% prob.tab 4
  | _ => []

theorem add_mapTab_eq : ∀ k ∈ [0, 1, 2, 3, 4], add_mapTab k = prob.tab k := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
