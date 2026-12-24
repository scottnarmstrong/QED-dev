/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetELetterVertex
public import QED.ThreeLoopE.SetEF3cDefs

/-!
# The letter `P` of f3c

The block `P` of f3c has the electron lines `4, 5, 6, 7` with the loop momenta
`k₂, k₂ + k₃, k₂ + k₃, k₃`. The lift of its trace `cPV` to the powers `2, 2, 2, 2` passes the check
of a letter certificate (`cPCert_check`), and it is `-4 d (d - 2) (d + 2) (d + 4)` times
`x₀ x₁ x₂ x₃` times the landed numerator `cGTable` (`cPV_lift`). The covariances of `cGTable` are
`Rᵢⱼ / 2`, and `d = 2 δ`.
-/

@[expose] public section

namespace QED.ThreeLoopE.Engine

open CPoly

/-- The loop momenta of the lines `4, 5, 6, 7`. -/
def cPq : List (ℤ × ℤ) := [(1, 0), (1, 1), (1, 1), (0, 1)]

/-- The trace of the block at zero momentum. -/
def cPV : CPoly := [
  ([1, 0, 1, 1], 64), ([1, 1, 0, 1], 128), ([1, 1, 1], 64), ([2, 0, 1, 1], -128), ([2, 0, 2], 160),
  ([2, 1, 0, 1], -416), ([2, 1, 1], -128), ([3, 0, 1, 1], -32), ([3, 0, 2], -448),
  ([3, 1, 0, 1], 384), ([3, 1, 1], -32), ([4, 0, 1, 1], 128), ([4, 0, 2], 352),
  ([4, 1, 0, 1], -96), ([4, 1, 1], 128), ([5, 0, 1, 1], -32), ([5, 0, 2], -64), ([5, 1, 1], -32)]

/-- Every line is raised once, from the power one. -/
def cPSteps : List (ℕ × ℕ) := [(3, 1), (2, 1), (1, 1), (0, 1)]

/-- The certificate of the letter `P` of f3c. -/
def cPCert : LetterCert := liftCert (vtxTable cPq) cPV cPSteps

/-- `64 x₀ x₁ x₂ x₃` times `cGTable`, in the variables `δ, R₀₀, R₀₁, R₁₁, x₀, …, x₃`. -/
def cPData : CPoly :=
  norm (SetEF3c.cGTable.flatMap fun r => r.2.2.2.zipIdx.map fun c =>
    ([c.2, r.1, r.2.1, r.2.2.1, 1, 1, 1, 1], c.1 * 2 ^ c.2))

/-- `d (d - 2) (d + 2) (d + 4)` in `δ = d / 2`. -/
def cPKappa : CPoly := [([1], -32), ([2], -16), ([3], 32), ([4], 16)]

/-- The certificate passes the check of the engine. -/
theorem cPCert_check : cPCert.check (vtxTable cPq) = true := by decide +kernel

/-- The lift is the landed numerator: `16 lift = -d (d - 2) (d + 2) (d + 4) (64 x₀ x₁ x₂ x₃ G)`. -/
theorem cPV_lift : liftEq cPq cPV cPSteps [([], 16)] (smul (-1) cPKappa) cPData = true := by
  decide +kernel

/-- Control: with twice the constant the identity is false. -/
theorem cPV_lift_control :
    liftEq cPq cPV cPSteps [([], 16)] (smul (-2) cPKappa) cPData = false := by
  decide +kernel

end QED.ThreeLoopE.Engine
