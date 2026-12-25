-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo
public import QED.Provider.ThreeLoop.IntervalIntegrableA2SixVacA3Six

@[expose] public section

open MeasureTheory

namespace QED.ThreeLoop

/-- (Mu₈) The integrands of the outer integrals in (Mu₄) and (Mu₅) are integrable, so that these
integrals are not Lean's default value `0`. The inner integrals and the series are not covered here.
-/
theorem intervalIntegrable_a2SixVac_a3Six (y z : ℝ) :
    IntervalIntegrable (fun x : ℝ => (1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x))) +
        kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) +
        (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) ^ 2) volume 0 1 ∧
      IntervalIntegrable (fun x : ℝ => (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) *
        piHatTwo (z ^ 2 * (x ^ 2 / (1 - x)))) volume 0 1 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.intervalIntegrable_a2SixVac_a3Six
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
