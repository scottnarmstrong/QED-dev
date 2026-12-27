/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartMastersRows
public import QED.FourLoop.SetOneD.Num.StartSystem

/-!
# The masters with three loops: checks

The tables satisfy the differential equations (`masterRow_ok`), the equations consist of blocks
(`masterShape`), and the matrices of the blocks are regular (`eventually_masterRegular`).
-/

@[expose] public section

open Filter Topology

namespace QED.FourLoop.QuenchedLoop.Num

theorem masterShape : shapeK masterRow 0 masterBlocks = true := by decide +kernel

theorem masterTotal : total masterBlocks = 36 := by decide +kernel

theorem eventually_masterRegular (y : ℝ) :
    ∀ᶠ ε in 𝓝[≠] y, Regular masterDen masterRow masterBlocks ε :=
  eventually_regular (x := 1000) (by decide +kernel) (by decide +kernel) y

/-- **The tables satisfy the differential equations**, each to the order of its block. -/
theorem masterRow_ok : ∀ a < 36, ∀ v : Fin 3,
    rowK 400 92 masterDen (masterTab v) (masterRow a) a = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num

end
