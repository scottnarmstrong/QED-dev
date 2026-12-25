/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo

import QED.TotalProof.LeptonInt

/-!
# Provider for `QED.ThreeLoop.intervalIntegrable_a2SixVac_a3Six`

Proves (Mu₈) (decision D-72), from `QED/TotalProof/LeptonInt.lean`.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

open MeasureTheory

namespace QED.Provider.ThreeLoop

open QED.ThreeLoop

/-- (Mu₈) The integrands of (Mu₄) and (Mu₅) are interval integrable. -/
theorem intervalIntegrable_a2SixVac_a3Six {y z : ℝ} :
    IntervalIntegrable (fun x : ℝ => (1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x))) +
        kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) +
        (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) ^ 2) volume 0 1 ∧
      IntervalIntegrable (fun x : ℝ => (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) *
        piHatTwo (z ^ 2 * (x ^ 2 / (1 - x)))) volume 0 1 :=
  TotalProof.LeptonInt.intervalIntegrable_a2SixVac_a3Six y z

end QED.Provider.ThreeLoop

end
