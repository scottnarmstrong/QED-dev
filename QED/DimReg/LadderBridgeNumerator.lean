/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitLGraphReduceChengWu
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The dimensionally regularized ladder numerator

The scheme of `QED/DimReg/TwoLoopBridgeTraceX.lean` applies to the nested photon
pairing. In the chain with slots (outer, inner, inner, outer), (W) and (X) are the
respective loop shifts at zero momentum transfer. The single-contraction terms use the
entries (c_{WW},c_{WX},c_{XX}) of the inverse loop matrix. The Pauli projector kills
the double-contraction term in every dimension.

The definitions record the coefficients of the zero- and one-pair terms, including
the loop measure and relative contraction factor. The four-dimensional check uses
`ladderDocF` from `QED/TwoLoop/UnitLGraphReduceChengWu.lean`.
-/

public section

namespace QED.DimReg.LadderBridge

open Complex

/-- The dimensional regulator `d = 4 - 2ε`. -/
@[expose] noncomputable def ladderEpsilon (d : ℂ) : ℂ := 2 - d / 2

/-- The D-60.3 projected coefficient with zero Gaussian contractions. -/
@[expose] noncomputable def ladderNumeratorNoPair (d : ℂ) (X W : ℝ) : ℂ :=
  let X : ℂ := X
  let W : ℂ := W
  let ε := ladderEpsilon d
  (3 * W ^ 2 * X - 4 * W ^ 2 - 3 * W * X ^ 2 + 4 * W * X + 2 * X ^ 2 - 2 * X) / 2 -
    ε * (6 * W ^ 2 * X - 8 * W ^ 2 - 3 * W * X ^ 2 + 2 * W * X + 2 * X ^ 2) / 2

/-- The D-60.3 projected coefficient with one Gaussian contraction, including its factor. -/
@[expose] noncomputable def ladderNumeratorOnePair (d : ℂ) (X W cWW cWX cXX : ℝ) : ℂ :=
  let X : ℂ := X
  let W : ℂ := W
  let ε := ladderEpsilon d
  let pWW := (1 - X) * (X + 6) / 2 + ε * (3 * (X - 1) * (X + 4)) / 2 -
    ε ^ 2 * (3 * X * (X - 1)) / 2 + ε ^ 3 * X ^ 2 / 2
  let pWX := W * X - 2 * W + 4 * X - 3 + ε * (-3 * W * X + 6 * W - 5 * X + 4) +
    ε ^ 2 * (6 * W * X - 9 * W + 2 * X) / 2 - ε ^ 3 * W * X
  let pXX := W * (1 - W) / 2 + ε * W * (3 * W - 2) / 2 -
    ε ^ 2 * W * (3 * W - 1) / 2 + ε ^ 3 * W ^ 2 / 2
  cWW * pWW + cWX * pWX + cXX * pXX

/-- The ladder graph in the hierarchical frame, with Jacobian for `z_a = b(1-x)/x`. -/
@[expose] noncomputable def ladderHierarchicalDensity (d : ℂ) (Y b x : ℝ) : ℂ :=
  let D : ℝ := Y ^ 2 + b * x
  let X : ℝ := Y + (1 - Y) * x
  let ε := ladderEpsilon d
  (↑(Y * (b - Y * (1 - Y)) / b) : ℂ) * (↑(b / x) : ℂ) ^ ε * (D : ℂ) ^ (-2 * ε) *
    (Gamma (2 + 2 * ε) * ladderNumeratorNoPair d X x / (D : ℂ) ^ 2 +
      Gamma (1 + 2 * ε) *
        ladderNumeratorOnePair d X x (x / b) ((1 - Y) * x / b) (1 + (1 - Y) ^ 2 * x / b) /
        D)

private theorem ladderGamma_two : Gamma (2 : ℂ) = 1 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one 1 one_ne_zero, Gamma_one, one_mul]

/-- At `d = 4` the hierarchical ladder density is the massless model density
with the same radial change of variable. -/
theorem ladderHierarchicalDensity_four {Y b x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0)
    (hD : Y ^ 2 + b * x ≠ 0) :
    ladderHierarchicalDensity 4 Y b x =
      (QED.TwoLoop.UnitLGraphReduce.ladderDocF Y b (b * (1 - x) / x) 0 0 *
        (b / x ^ 2) : ℝ) := by
  have hU : b + b * (1 - x) / x = b / x := by field_simp; ring
  have hE : b ^ 2 / (b / x) = b * x := by field_simp
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hD' : (Y : ℂ) ^ 2 + (b : ℂ) * x ≠ 0 := by exact_mod_cast hD
  simp only [ladderHierarchicalDensity, ladderNumeratorNoPair, ladderNumeratorOnePair,
    QED.TwoLoop.UnitLGraphReduce.ladderDocF, hU, hE, mul_zero, add_zero]
  have hε : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]
  simp only [hε, mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero, sub_zero, cpow_zero, mul_one, Gamma_one,
    ladderGamma_two, one_mul]
  push_cast
  field_simp
  ring

end QED.DimReg.LadderBridge
