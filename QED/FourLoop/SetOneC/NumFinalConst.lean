/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
import QED.FourLoop.Quadrature.EtaCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Group I(c), decimals: the constants

Enclosures of `2 log 2`, `7 ζ(3)` and `π ^ 2` with one hundred decimals. They follow from the
certificates in `QED.FourLoop.Quadrature.EtaCert`, which the kernel evaluates.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.FourLoop.DressedLoop.Num.Final

noncomputable section

/-- One hundred decimals of `2 log 2`. -/
def logValue : ℚ :=
  (138629436111989061883446424291635313615100026872051 * 10 ^ 50 +
    5082413600189867872439393894312117266539928373750) / 10 ^ 100

/-- One hundred decimals of `7 ζ(3)`. -/
def zetaValue : ℚ :=
  (841439832211715999779816713058014993535490404638349 * 10 ^ 50 +
    21725459008873928674405041916313051911152653468070) / 10 ^ 100

/-- One hundred decimals of `π ^ 2`. -/
def piValue : ℚ :=
  (986960440108935861883449099987615113531369940724079 * 10 ^ 50 +
    6264133493762200448224192052430017734037185522318) / 10 ^ 100

theorem log_enclosure : |2 * log 2 - logValue| ≤ 1 / 10 ^ 100 := by
  have h := QFT.MomentBounds.logTwo
  rw [abs_le, logValue]
  push_cast
  constructor <;> linarith only [h.1, h.2]

theorem zeta_enclosure : |7 * zeta3 - zetaValue| ≤ 1 / 10 ^ 100 := by
  have h := QFT.MomentBounds.z3
  rw [abs_le, zetaValue]
  push_cast
  constructor <;> linarith only [h.1, h.2]

theorem pi_enclosure : |π ^ 2 - piValue| ≤ 1 / 10 ^ 100 := by
  have h := QFT.MomentBounds.piSq
  rw [abs_le, piValue]
  push_cast
  constructor <;> linarith only [h.1, h.2]

end

end QED.FourLoop.DressedLoop.Num.Final

end
