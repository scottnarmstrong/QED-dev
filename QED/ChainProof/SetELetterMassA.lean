/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterOk
public import QED.ChainProof.SetELetterV1aLink
public import QED.ChainProof.SetECtV1A
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mass row of f2a

The numerator `v1aN` of `ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem)` is `-128 (d - 1) (d - 2)` times
the numerator `V1a.uN` of the mass insertions of f3b and f3g, as a polynomial in the atoms. With
`V1a.massVal_uN` this is `RelMassA`.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetECert
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

namespace V1a

/-- **The part f2a of the form factor with one mass insertion**, for every pair of photon
parameters. -/
theorem ctTwoA_mass {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem) d x y = -16 * (d - 1) * (d - 2) *
      (massC crossMom F3b.AosG0 d x y + massC crossMom F3b.AosG0 d y x +
        massC crossMom F3g.AosG0 d x y) := by
  rw [ctTwoA_V1 d hx hy]
  change 1 / 32 * ((massVal crossMom v1aN d x y : ℝ) : ℂ) = -16 * (d - 1) * (d - 2) *
    (((massVal crossMom F3b.AosG0 d x y : ℝ) : ℂ) + (massVal crossMom F3b.AosG0 d y x : ℝ) +
      (massVal crossMom F3g.AosG0 d x y : ℝ))
  rw [massVal_v1aN hd hx hy, massVal_uN hd hx hy]
  push_cast
  ring

end V1a

/-- **The mass row of f2a.** -/
theorem relMassA : RelMassA := by
  intro d h4 _ x y hx hy
  have hd : 0 < d := by linarith
  have h1 := V1a.ctTwoA_mass hd hx hy
  have h2 := V1a.ctTwoA_mass hd hy hx
  simp only [closedRows]
  simp only [crossMom] at h1 h2
  linear_combination -h1 - h2

end QED.ChainProof.SetECrossMaj
