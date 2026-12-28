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

`huge_mapTab_eq`: they are the tables of the families of the integrals.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.System5

/-- The tables of the families. -/
def huge_mapTab : ℕ → List (List ℤ)
  | 0 => rows% prob.tab 0
  | 1 => rows% prob.tab 1
  | 5 => rows% prob.tab 5
  | 6 => rows% prob.tab 6
  | 7 => rows% prob.tab 7
  | _ => []

theorem huge_mapTab_eq : ∀ k ∈ [0, 1, 5, 6, 7], huge_mapTab k = prob.tab k := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
