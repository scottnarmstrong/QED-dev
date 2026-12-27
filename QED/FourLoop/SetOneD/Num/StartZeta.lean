/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
import QED.FourLoop.Quadrature.EtaCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Group I(d), start values: the number `ζ(3)`

`zeta3_enclosure`: `ζ(3)` with 147 decimals, by the check of `QED.FourLoop.Quadrature.EtaCheck`,
which the kernel evaluates. The start values contain no other constant.
-/

@[expose] public section

open QED.Polylog

namespace QED.FourLoop.QuenchedLoop.Num

/-- The first 147 decimals of `ζ(3)`. -/
def zetaDecimals : ℚ :=
  (120205690315959428539973816151144999076498629234049888179227155534183820578 * 10 ^ 73 +
    6313090186455873609335258146199157795260719418491995998673283213776396837) / 10 ^ 147

/-- **An enclosure of `ζ(3)`** of the length `10 ^ (-147)`. -/
theorem zeta3_enclosure : zetaDecimals ≤ zeta3 ∧ zeta3 ≤ zetaDecimals + 1 / 10 ^ 147 := by
  have h := QFT.MomentBounds.verify
    (QFT.MomentBounds.alt_eq (show QFT.MomentBounds.series 2 zeta3 from hasSum_zeta3)) 528 150
    (901542677369695714049803621133587493073739719255374161344203666506378654339 * 10 ^ 75 +
      734817639841905207001443609649368346445539563868996999004962410332297627905)
    (by decide +kernel)
  rw [zetaDecimals]
  norm_num at h ⊢
  constructor <;> linarith only [h.1, h.2]

end QED.FourLoop.QuenchedLoop.Num

end
