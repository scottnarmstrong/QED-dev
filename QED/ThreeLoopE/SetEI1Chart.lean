/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The coefficients of rows `1` and `2` in the chart

`chart_d1` and `chart_d2`: the coefficients `d` of the weight-one terms of the rows `1` (pole `9`)
and `2` (pole `12`) of `J₃`, times `t (1 + t)²`, as rational functions of `t` in the chart
`p = h / (D + k)`, `q = (h + D) / k`. Rows `0` and `3` are `chart_d0` and `chart_d3`.
-/

@[expose] public section

open Set Filter Real Topology

namespace QED.ThreeLoopE

variable {h D k u : ℝ}

/-- The coefficient of the weight-one terms of row `1` in the chart. -/
theorem chart_d1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) {t : ℝ}
    (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 1 =
      -((D + k) ^ 4 / (2 * (h + u * (D + k)) * (t * h + (h + D)) * (h + (D + k)) ^ 2)) := by
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  rw [show i1J3D y 1 = -((y 2 + y 3) * (y 2 + y 3 + y 4)) /
    (2 * (y 1 + y 2 + y 3) ^ 2 * i1J3Alpha y * i1J3Beta y) from rfl, chart_alpha hG,
    chart_beta hG hk]
  have e : y 1 + y 2 + y 3 = (t * (h + (D + k)) + (h + (D + k))) / (D + k) := by
    simp [y, i1UChart]; field_simp; ring
  rw [e]
  simp only [y, i1UChart, Matrix.cons_val]
  field_simp
  ring

/-- The coefficient of the weight-one terms of row `2` in the chart. -/
theorem chart_d2 (hh : 0 < h) (_hH : 0 < h + D) (hG : 0 < D + k) (_hk : 0 < k) (hu : 0 < u) {t : ℝ}
    (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 2 =
      h * (D + k) ^ 2 / (2 * t * u ^ 2 * (h + u * (D + k)) * (h + (D + k)) ^ 2) := by
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  rw [show i1J3D y 2 = y 1 * y 3 / (2 * y 0 ^ 2 * (y 1 + y 2 + y 3) ^ 2 * i1J3Alpha y) from rfl,
    chart_alpha hG]
  have e : y 1 + y 2 + y 3 = (t * (h + (D + k)) + (h + (D + k))) / (D + k) := by
    simp [y, i1UChart]; field_simp; ring
  rw [e]
  simp only [y, i1UChart, Matrix.cons_val]
  field_simp
  ring

end QED.ThreeLoopE
