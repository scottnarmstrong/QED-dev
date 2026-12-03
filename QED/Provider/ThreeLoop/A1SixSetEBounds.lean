/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetE

import QED.Polylog.ConstBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Provider for `QED.ThreeLoop.a1SixSetE_bounds`

Proves (Se₄) from the certified enclosures in `QED/Polylog/ConstBounds.lean`.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

namespace QED.Provider.ThreeLoop

open Real QED.Polylog

/-- (Se₄) The set (e) coefficient lies between the approved adjacent decimal endpoints. -/
theorem a1SixSetE_bounds :
    0.90497926916749 < QED.ThreeLoop.a1SixSetE ∧ QED.ThreeLoop.a1SixSetE < 0.90497926916750 := by
  have hp := pi_sq_bounds
  have hl := log_two_bounds
  have hz : (1.202056903159594284 : ℝ) ≤ zeta3 ∧ zeta3 ≤ 1.202056903159594286 :=
    ⟨zeta3_gt_d18.le, zeta3_lt_d18.le⟩
  have hpl := mul_bounds (by norm_num) (by norm_num) hp hl
  have hpp := mul_bounds (by norm_num) (by norm_num) hp hp
  have hpz := mul_bounds (by norm_num) (by norm_num) hp hz
  have hll := mul_bounds (by norm_num) (by norm_num) hl hl
  have hpll := mul_bounds (by norm_num) (by norm_num) hp hll
  have hllll := mul_bounds (by norm_num) (by norm_num) hll hll
  have hform : QED.ThreeLoop.a1SixSetE =
      20 / 3 * Li 4 (1 / 2) + 5 / 18 * ((log 2 * log 2) * (log 2 * log 2)) -
        5 / 18 * (π ^ 2 * (log 2 * log 2)) - 22 / 3 * (π ^ 2 * log 2) -
        139 / 2160 * (π ^ 2 * π ^ 2) + 103 / 72 * (π ^ 2 * zeta3) +
        23 / 6 * π ^ 2 + 241 / 24 * zeta3 - 235 / 24 * zeta5 - 101 / 64 := by
    unfold QED.ThreeLoop.a1SixSetE Li zeta3 zeta5
    ring
  rw [hform]
  norm_num at hp hpl hpp hpz hpll hllll ⊢
  constructor
  · linarith only [Li_four_one_half_gt, hllll.1, hpll.2, hpl.2, hpp.2, hpz.1, hp.1, hz.1,
      zeta5_lt_d17]
  · linarith only [Li_four_one_half_lt, hllll.2, hpll.1, hpl.1, hpp.1, hpz.2, hp.2, hz.2,
      zeta5_gt_d17]

end QED.Provider.ThreeLoop

end
