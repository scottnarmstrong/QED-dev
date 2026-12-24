/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1J3Def

/-!
# The 29 terms of the `t` step

`i1J3_terms`: `J₃` is group `0` plus 29 terms, exactly: seven terms `T(P,Q;i)` with the pole `δ`,
seven terms `T(P,Q;i)` without it, and the fifteen weight-one terms. The single terms and group `0`
are not integrable at `t = 0`; finite parts are additive, so the identity turns the sum of the
finite parts into the integral.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- The seven terms with the pole `δ`, without the factor `y₂ / (2 δ β²)`. -/
noncomputable def i1J3PartD (y : Fin 8 → ℝ) : ℝ :=
  -i1J3T y 10 12 2 + i1J3T y 11 13 4 - i1J3T y 12 13 6 + i1J3T y 11 10 1 - i1J3T y 12 10 3 +
    i1J3T y 12 13 7 - i1J3T y 11 13 5

/-- The seven terms that are left, without the factor `y₂ (α + β) / (2 (α β)²)`. -/
noncomputable def i1J3PartR (y : Fin 8 → ℝ) : ℝ :=
  i1J3T y 8 12 2 + i1J3T y 8 11 4 - i1J3T y 8 12 6 - i1J3T y 11 9 1 + i1J3T y 12 9 3 +
    i1J3T y 11 9 5 - i1J3T y 12 9 7

/-- The fifteen weight-one terms. -/
noncomputable def i1J3PartN (y : Fin 8 → ℝ) : ℝ :=
  i1J3D y 0 * i1J3N y 8 6 - i1J3D y 0 * i1J3N y 8 2 - i1J3D y 0 * i1J3N y 8 4 +
    i1J3D y 1 * i1J3N y 9 1 + i1J3D y 1 * i1J3N y 9 7 - i1J3D y 1 * i1J3N y 9 3 -
    i1J3D y 1 * i1J3N y 9 5 + i1J3D y 2 * i1J3N y 12 2 + i1J3D y 2 * i1J3N y 12 7 -
    i1J3D y 2 * i1J3N y 12 3 - i1J3D y 2 * i1J3N y 12 6 + i1J3D y 3 * i1J3N y 13 4 +
    i1J3D y 3 * i1J3N y 13 7 - i1J3D y 3 * i1J3N y 13 5 - i1J3D y 3 * i1J3N y 13 6

/-- **The regrouping into 29 terms and group `0`.** -/
theorem i1J3_terms {y : Fin 8 → ℝ} (hα : i1J3Alpha y ≠ 0) (hβ : i1J3Beta y ≠ 0)
    (hδ : i1J3Alpha y - i1J3Beta y ≠ 0) (h8 : i1J3Ratio y 8 ≠ 0) (h9 : i1J3Ratio y 9 ≠ 0)
    (h10 : i1J3Ratio y 10 ≠ 0) (h11 : i1J3Ratio y 11 ≠ 0) (h12 : i1J3Ratio y 12 ≠ 0)
    (h13 : i1J3Ratio y 13 ≠ 0) :
    i1J3 y = i1J3GroupZero y +
      y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) * (i1J3PartD y / i1J3Beta y ^ 2) +
      y 2 * (i1J3Alpha y + i1J3Beta y) / (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3PartR y +
      i1J3PartN y := by
  have e : i1J3PartD y = (-i1J3T y 10 8 2 + i1J3T y 8 13 4 - i1J3T y 8 13 6 + i1J3T y 9 10 1 -
      i1J3T y 9 10 3 + i1J3T y 9 13 7 - i1J3T y 9 13 5) - i1J3PartR y := by
    simp only [i1J3PartD, i1J3PartR, i1J3T, log_div h12 h10, log_div h13 h11, log_div h13 h12,
      log_div h10 h11, log_div h10 h12, log_div h8 h10, log_div h13 h8, log_div h10 h9,
      log_div h13 h9, log_div h12 h8, log_div h11 h8, log_div h9 h11, log_div h9 h12]
    ring
  rw [i1J3_eq_groupZero_add_groupRest, e, i1J3GroupRest, i1J3PartN, i1J3PartR]
  field_simp
  ring

end QED.ThreeLoopE
