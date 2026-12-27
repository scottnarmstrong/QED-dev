/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.System.Packed

/-!
# The rows of the matrix `D` as packed entries
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- **The row `a` of `D`** is the unpacked row `a` of `dNat`. -/
theorem dm_getD (a : ℕ) : data.dm.getD a [] = (dNat.getD a []).map PEnt.ent := by
  have h : data.dm = dNat.map (List.map PEnt.ent) := dm_eq
  rw [h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases dNat[a]? <;> rfl

end QED.FourLoop.SetThree.Num.System

end
