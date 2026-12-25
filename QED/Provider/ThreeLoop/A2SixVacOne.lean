/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.VPChain.A1SixSetB

import QED.TotalProof.LeptonInt

/-!
# Provider for `QED.ThreeLoop.a2SixVac_one`

Proves (Mu₇) (decision D-72), from `QED/TotalProof/LeptonInt.lean`.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

namespace QED.Provider.ThreeLoop

open QED.ThreeLoop

/-- (Mu₇) For a loop of the electron's own mass, (Mu₄) is the sum of the sealed constants. -/
theorem a2SixVac_one : a2SixVac 1 = a1SixSetA + a1SixSetC + 3 * VPChain.a1SixSetB :=
  TotalProof.LeptonInt.a2SixVac_one

end QED.Provider.ThreeLoop

end
