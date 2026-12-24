/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1TabWB2Gt
public import QED.ThreeLoopE.SetEI1TabWB2Lt

/-!
# The table `WB2`, the output of the `u` step of side B

`i1TabWB2 p q` is the parameter `WB2` of `I1H8`, `I1H9` and `I1H10`. That it is the principal value
in `u` is not proved in this file. In the chart `gt` one has `p = (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1`
and `q = s`; in the chart `lt` one has `p = g ^ 2 * s / (1 + g) ^ 2` and
`q = (1 + g) ^ 2 / g ^ 2 - 1 + s`. The factor `p * q` comes from the `dlog` measures.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- Side B after `t` and `u` in the chart `gt`, without the factor `p * q`. -/
noncomputable def i1WB2Gt (s g : ℝ) : ℝ :=
  g ^ 4 / (4 * s * (g + 1) ^ 2 * (2 * g + 1) * (s + 1)) * i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt1 s
    g +
  g ^ 4 / (4 * (2 * g + 1) * (s + 1) * (g ^ 2 * s + 2 * g * s + 2 * g + s + 1)) * i1TabSum
    (i1WB2SGt g) i1WB2GGt i1WB2Gt2 s g +
  g ^ 6 / (4 * (g + 1) ^ 2 * (2 * g + 1) * (s + 1) ^ 2 * (g ^ 2 * s + 2 * g * s + 2 * g + s + 1)) *
    i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt3 s g +
  (g ^ 6 * s) / (4 * (2 * g + 1) ^ 2 * (s + 1) ^ 2 * (g ^ 2 * s + 2 * g * s + 2 * g + s + 1)) *
    i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt4 s g +
  g ^ 6 / (4 * s * (g + 1) ^ 2 * (2 * g + 1) * (s + 1) ^ 2 * (g ^ 2 * s + 2 * g * s + 2 * g + s +
    1)) * i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt5 s g +
  (g ^ 2 * (61 * g ^ 6 * s ^ 2 + 96 * g ^ 5 * s ^ 2 + 192 * g ^ 5 * s + 96 * g ^ 5 - 40 * g ^ 3 * s
    ^ 2 - 80 * g ^ 3 * s - 40 * g ^ 3 + 6 * g * s ^ 2 + 12 * g * s + 6 * g + s ^ 2 + 2 * s + 1)) /
    (4 * s * (g + 1) ^ 2 * (2 * g + 1) ^ 2 * (s + 1) ^ 2 * (g ^ 2 * s + 2 * g * s + 2 * g + s + 1))
    * i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt6 s g

/-- Side B after `t` and `u` in the chart `lt`, without the factor `p * q`. -/
noncomputable def i1WB2Lt (s g : ℝ) : ℝ :=
  (g ^ 2 * (g + 1) ^ 4) / (12 * (2 * g + 1) * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g
    + 1)) * i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt1 s g +
  (-(g + 1) ^ 4 * (g ^ 2 * s - 2 * g - 1)) / (12 * s * (2 * g + 1) * (g ^ 2 * s + 2 * g + 1) * (g ^
    2 * s + g ^ 2 + 2 * g + 1)) * i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt2 s g +
  (g ^ 4 * (g + 1) ^ 4) / (12 * (2 * g + 1) * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g
    + 1) ^ 2) * i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt3 s g +
  (g ^ 6 * s * (g + 1) ^ 4) / (12 * (2 * g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2
    + 2 * g + 1) ^ 2) * i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt4 s g +
  (g ^ 8 * s * (g + 1) ^ 2) / (12 * (2 * g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1) * (g ^ 2 * s + g ^ 2
    + 2 * g + 1) ^ 2) * i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt5 s g

/-- The parameter `g` of the charts for the ratio `r = (1 + g) ^ 2 / g ^ 2`. -/
noncomputable def i1WB2Par (r : ℝ) : ℝ := 1 / (√r - 1)

/-- **The table `WB2`.** -/
noncomputable def i1TabWB2 (p q : ℝ) : ℝ :=
  if q < p then p * q * i1WB2Gt q (i1WB2Par ((1 + p) / (1 + q)))
  else p * q * i1WB2Lt (p * ((1 + q) / (1 + p))) (i1WB2Par ((1 + q) / (1 + p)))

/-! ### The table in the charts -/

theorem i1WB2Par_eq {g : ℝ} (hg : 0 < g) : i1WB2Par ((1 + g) ^ 2 / g ^ 2) = g := by
  rw [i1WB2Par, ← div_pow, sqrt_sq (by positivity)]
  field_simp
  ring

theorem i1TabWB2_gt {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    i1TabWB2 ((1 + g) ^ 2 * (1 + s) / g ^ 2 - 1) s =
      ((1 + g) ^ 2 * (1 + s) / g ^ 2 - 1) * s * i1WB2Gt s g := by
  have h : s < (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hg hs]
  have e : (1 + ((1 + g) ^ 2 * (1 + s) / g ^ 2 - 1)) / (1 + s) = (1 + g) ^ 2 / g ^ 2 := by
    field_simp; ring
  rw [i1TabWB2, ite_eq_left h, e, i1WB2Par_eq hg]

theorem i1TabWB2_lt {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    i1TabWB2 (g ^ 2 * s / (1 + g) ^ 2) ((1 + g) ^ 2 / g ^ 2 - 1 + s) =
      g ^ 2 * s / (1 + g) ^ 2 * ((1 + g) ^ 2 / g ^ 2 - 1 + s) * i1WB2Lt s g := by
  have h1 : g ^ 2 * s / (1 + g) ^ 2 < s := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hg hs]
  have h2 : 1 < (1 + g) ^ 2 / g ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have e : (1 + ((1 + g) ^ 2 / g ^ 2 - 1 + s)) / (1 + g ^ 2 * s / (1 + g) ^ 2) =
      (1 + g) ^ 2 / g ^ 2 := by
    field_simp; ring
  rw [i1TabWB2, ite_eq_right (not_lt.2 (by linarith)), e, i1WB2Par_eq hg]
  congr 2
  field_simp

end QED.ThreeLoopE

end
