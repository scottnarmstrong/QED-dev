/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterV1a
public import QED.ChainProof.SetECtV1NA
public import QED.ThreeLoopE.SetEPackSplit
import Mathlib.Tactic.Ring

/-!
# The numerator of the counterterm function and that of the mass row of f2a

The numerator `v1aN` of `ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem)` is `-128 (d - 1) (d - 2)` times
the numerator `V1a.uN` of the mass insertions of f3b and f3g, as a polynomial in the atoms.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj.V1a

/-- `-128 (d - 1) (d - 2)` in the atom `d / 2`. -/
def fac : CPoly :=
  [([], -256), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 768),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], -512)]

/-- The parameters of the comparison. -/
def linkPar : Pack.Par :=
  ⟨[3, 3, 3, 1, 1, 6, 6, 11, 11, 7, 13], [2, 2, 2, 0, 0, 5, 5, 10, 10, 6, 10], 1001, 40⟩

/-- **The numerator of the counterterm function** is a multiple of `uN`. -/
theorem v1aN_uN : Pack.mulEq linkPar fac [(5, 6), (6, 6), (7, 11)] v1aN uN = true := by
  decide +kernel

/-- **Control**: with the constant part of the factor alone the comparison fails, already for the
highest power of `R₀₀`. -/
theorem v1aN_uN_control : Pack.mulEq linkPar [([], -256)] [(6, 6), (7, 11)] (Pack.part 5 5 v1aN)
    (Pack.part 5 5 uN) = false := by
  decide +kernel

/-- The value of the numerator of the counterterm function. -/
theorem massVal_v1aN {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal crossMom v1aN d a b = -128 * (d - 1) * (d - 2) * massVal crossMom uN d a b := by
  rw [massVal_comb (by decide) (N := v1aN) (P₁ := uN) (P₂ := []) (c₁ := fac) (c₂ := [])
    (fun v => by rw [Pack.eval_of_mulEq _ v1aN_uN]; simp [CPoly.eval_nil])
    (by decide) (by decide) hd ha hb]
  simp [fac, CPoly.eval, Mono.eval]
  ring

end QED.ChainProof.SetECrossMaj.V1a
