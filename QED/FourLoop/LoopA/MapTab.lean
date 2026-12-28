/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public import QED.FourLoop.LoopA.Relations
public meta import QED.FourLoop.LoopA.Relations

/-!
# The tables of the two families, as lists of numbers

`mapTab_eq`: they are the tables of the families of the integrals.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LoopA.Families

namespace QED.FourLoop.LoopA

/-- The tables of the families. -/
def mapTab : ℕ → List (List ℤ)
  | 0 => rows% prob.tab 0
  | 1 => rows% prob.tab 1
  | _ => []

theorem mapTab_eq : ∀ k ∈ [0, 1], mapTab k = prob.tab k := by
  decide +kernel

end QED.FourLoop.LoopA

end
