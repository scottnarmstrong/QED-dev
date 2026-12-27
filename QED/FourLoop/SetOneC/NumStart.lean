/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumBoundOuter
public import QED.FourLoop.SetOneC.NumConst

/-!
# Group I(c), decimals: the outer functions at small `K`

For `0 < K ≤ 1`, with explicit constants:

* `|e - log 2| ≤ 76 K` and `|u0 - 7 ζ(3) / 2| ≤ 76 K`;
* `n2`, `n1`, `nl`, `v0`, `v1`, `f`, `b0`, `sg` are bounded by a constant times `K`;
* `loopJ K`, `u0`, `u1`, `ql`, `xx`, `q0` are bounded.

`start_bounded` collects the bounds of the fifteen functions divided by the power of `K` that
belongs to them. `tendsto_outE`, `tendsto_outU0` and `tendsto_loopJ` are the limits as `K → 0+`,
and `tendsto_zero_of_le` gives the limit `0` of the functions with a factor `K`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.Polylog (zeta3)

namespace QED.FourLoop.DressedLoop.Num.Start

open QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K : ℝ}

/-! ### Constants at `κ = 1` -/

theorem ratio_one_sq : ratio 1 ^ 2 = 5 / 4 := by
  rw [ratio_sq zero_le_one]
  norm_num

theorem ratio_one_le : ratio 1 ≤ 9 / 8 := by
  nlinarith [ratio_one_sq, ratio_pos zero_le_one]

theorem ratio_one_cube : ratio 1 ^ 3 ≤ 45 / 32 := by
  have e : ratio 1 ^ 3 = 5 / 4 * ratio 1 := by rw [← ratio_one_sq]; ring
  rw [e]
  linarith [ratio_one_le]

theorem tailConst_one_le : tailConst 1 ≤ 93 / 20 := by
  unfold tailConst
  linarith [ratio_one_cube]

/-- From a bound of the integrand to a bound of the integral, with a larger constant. -/
theorem outer_le' {g : ℝ → ℝ} {C D : ℝ}
    (h : ∀ L, 0 < L → |g L| ≤ C * (1 + L) ^ (-(3 / 2) : ℝ)) (hD : 2 * C ≤ D) :
    |∫ L in Ioi (0 : ℝ), g L| ≤ D := (outer_le h).trans hD

/-! ### The two values -/

/-- The difference `E - J(L) / 2` for `K ≤ 1`. -/
theorem point_zero (hK : 0 < K) (h : K ≤ 1) {L : ℝ} (hL : 0 < L) :
    |funE K L - loopJ L / 2| ≤ 38 * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  refine (bound_zero hK.le h hL).trans ?_
  have := ratio_one_le
  have : 0 ≤ (1 + L) ^ (-(3 / 2) : ℝ) := rpow_nonneg (by linarith) _
  gcongr
  linarith

/-- **The value of `e` at `K = 0` is `log 2`.** -/
theorem outE_sub (hK : 0 < K) (h : K ≤ 1) : |outE K - log 2| ≤ 76 * K := by
  have e : outE K - log 2 = ∫ L in Ioi (0 : ℝ), (funE K L - loopJ L / 2) / (L + 4) := by
    have h1 : ∀ L, (funE K L - loopJ L / 2) / (L + 4) =
        funE K L / (L + 4) - 1 / 2 * (loopJ L / (L + 4)) := fun L => by ring
    simp only [h1]
    rw [integral_sub (integrable_e hK.le) (Const.integral_loopJ_div.1.const_mul _),
      integral_const_mul, Const.integral_loopJ_div.2, outE]
    ring
  rw [e]
  exact outer_le' (fun L hL => div_le_bound hL (point_zero hK h hL)) (by linarith)

/-- **The value of `u0` at `K = 0` is `7 ζ(3) / 2`.** -/
theorem outU0_sub (hK : 0 < K) (h : K ≤ 1) : |outU0 K - 7 * zeta3 / 2| ≤ 76 * K := by
  have e : outU0 K - 7 * zeta3 / 2 =
      ∫ L in Ioi (0 : ℝ), (funE K L - loopJ L / 2) * loopJ L := by
    have h1 : ∀ L, (funE K L - loopJ L / 2) * loopJ L =
        funE K L * loopJ L - 1 / 2 * loopJ L ^ 2 := fun L => by ring
    simp only [h1]
    rw [integral_sub (integrable_u0 hK.le) (Const.integral_loopJ_sq.1.const_mul _),
      integral_const_mul, Const.integral_loopJ_sq.2, outU0]
    ring
  rw [e]
  refine outer_le' (fun L hL => ?_) (by linarith : 2 * (38 * K) ≤ 76 * K)
  rw [abs_mul, abs_of_pos (loopJ_pos hL)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (loopJ_le_one hL)).trans (point_zero hK h hL)

/-! ### Functions with a factor `K` -/

theorem outN2_le (hK : 0 < K) (h : K ≤ 1) : |outN2 K| ≤ 135 * K :=
  outer_le' (fun _ hL => bound_n2 hK.le h hL) (by nlinarith [ratio_one_le])

theorem outN1_le (hK : 0 < K) (h : K ≤ 1) : |outN1 K| ≤ 135 * K :=
  outer_le' (fun _ hL => bound_n1 hK.le h hL) (by nlinarith [ratio_one_le])

theorem outNl_le (hK : 0 < K) (h : K ≤ 1) : |outNl K| ≤ 135 * K :=
  outer_le' (fun _ hL => bound_nl hK.le h hL) (by nlinarith [ratio_one_le])

theorem outV0_le (hK : 0 < K) (h : K ≤ 1) : |outV0 K| ≤ 4050 * K :=
  outer_le' (fun _ hL => bound_v0 hK.le h hL) (by nlinarith [ratio_one_le])

theorem outV1_le (hK : 0 < K) (h : K ≤ 1) : |outV1 K| ≤ 4050 * K :=
  outer_le' (fun _ hL => bound_v1 hK.le h hL) (by nlinarith [ratio_one_le])

/-- This bound holds for all `K > 0`. -/
theorem outF_le (hK : 0 < K) : |outF K| ≤ 3600 * K :=
  outer_le' (fun _ hL => bound_f hK.le hL) (by linarith)

theorem outB0_le (hK : 0 < K) (h : K ≤ 1) : |outB0 K| ≤ 3375 * K :=
  outer_le' (fun _ hL => bound_b0 hK.le h hL) (by rw [ratio_one_sq]; linarith)

theorem outSg_le (hK : 0 < K) (h : K ≤ 1) : |outSg K| ≤ 225 * K :=
  outer_le' (fun _ hL => bound_sg hK.le h hL) (by rw [ratio_one_sq]; linarith)

/-! ### Bounded functions -/

theorem outU0_le (hK : 0 < K) (h : K ≤ 1) : |outU0 K| ≤ 1013 :=
  outer_le' (fun _ hL => bound_u0 hK.le h hL) (by linarith [ratio_one_le])

theorem outU1_le (hK : 0 < K) (h : K ≤ 1) : |outU1 K| ≤ 1013 :=
  outer_le' (fun _ hL => bound_u1 hK.le h hL) (by linarith [ratio_one_le])

theorem outQl_le (hK : 0 < K) (h : K ≤ 1) : |outQl K| ≤ 211 :=
  outer_le' (fun _ hL => bound_ql hK.le h hL) (by linarith [ratio_one_cube])

theorem outQ0_le (hK : 0 < K) (h : K ≤ 1) : |outQ0 K| ≤ 211 :=
  outer_le' (fun _ hL => bound_q0 hK.le h hL) (by linarith [ratio_one_cube])

theorem outXx_le (hK : 0 < K) (h : K ≤ 1) : |outXx K| ≤ 8370 :=
  outer_le' (fun _ hL => bound_xx hK h hL) (by linarith [tailConst_one_le])

theorem loopJ_abs_le (hK : 0 < K) : |loopJ K| ≤ 1 := by
  rw [abs_of_pos (loopJ_pos hK)]
  exact loopJ_le_one hK

/-! ### The bounds together -/

/-- A bound with a factor `K`, divided by `K`. -/
theorem quot_le {x C : ℝ} (hK : 0 < K) (h : |x| ≤ C * K) : |x / K| ≤ C := by
  rwa [abs_div, abs_of_pos hK, div_le_iff₀ hK]

/-- **Bounds at the singular point `K = 0`**: the fifteen functions, divided by the power of `K`
that belongs to them, are bounded on `(0, 1]`. -/
theorem start_bounded (hK : 0 < K) (h : K ≤ 1) :
    |loopJ K| ≤ 1 ∧ |(outE K - log 2) / K| ≤ 76 ∧ |outN2 K / K| ≤ 135 ∧ |outN1 K / K| ≤ 135 ∧
      |outNl K / K| ≤ 135 ∧ |outU0 K| ≤ 1013 ∧ |outU1 K| ≤ 1013 ∧ |outV0 K / K| ≤ 4050 ∧
      |outV1 K / K| ≤ 4050 ∧ |outF K / K| ≤ 3600 ∧ |outQl K| ≤ 211 ∧ |outXx K| ≤ 8370 ∧
      |outQ0 K| ≤ 211 ∧ |outB0 K / K| ≤ 3375 ∧ |outSg K / K| ≤ 225 :=
  ⟨loopJ_abs_le hK, quot_le hK (outE_sub hK h), quot_le hK (outN2_le hK h),
    quot_le hK (outN1_le hK h), quot_le hK (outNl_le hK h), outU0_le hK h, outU1_le hK h,
    quot_le hK (outV0_le hK h), quot_le hK (outV1_le hK h), quot_le hK (outF_le hK),
    outQl_le hK h, outXx_le hK h, outQ0_le hK h, quot_le hK (outB0_le hK h),
    quot_le hK (outSg_le hK h)⟩

/-! ### Limits as `K → 0+` -/

/-- A function that differs from `a` by at most `C K` tends to `a`. -/
theorem tendsto_of_le {g : ℝ → ℝ} {a C : ℝ} (h : ∀ K, 0 < K → K ≤ 1 → |g K - a| ≤ C * K) :
    Tendsto g (𝓝[>] 0) (𝓝 a) := by
  have h0 : Tendsto (fun K : ℝ => C * K) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => C * K) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun K =>
    norm_nonneg _) ?_ h0)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with K hK
  exact h K hK.1 hK.2

/-- A function bounded by `C K` tends to `0`; it applies to `outN2_le`, ..., `outSg_le`. -/
theorem tendsto_zero_of_le {g : ℝ → ℝ} {C : ℝ} (h : ∀ K, 0 < K → K ≤ 1 → |g K| ≤ C * K) :
    Tendsto g (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_le fun K h0 h1 => by rw [sub_zero]; exact h K h0 h1

theorem tendsto_outE : Tendsto outE (𝓝[>] 0) (𝓝 (log 2)) :=
  tendsto_of_le fun _ h0 h1 => outE_sub h0 h1

theorem tendsto_outU0 : Tendsto outU0 (𝓝[>] 0) (𝓝 (7 * zeta3 / 2)) :=
  tendsto_of_le fun _ h0 h1 => outU0_sub h0 h1

/-- The limit of `loopJ` at `0` is `1`, although `loopJ 0 = 0` in Lean. -/
theorem tendsto_loopJ : Tendsto loopJ (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_le (C := 1) fun K h0 _ => ?_
  have h1 := loopJ_ge h0
  have h2 := loopJ_le_one h0
  have h3 : 1 - K ≤ 4 / (K + 4) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

end QED.FourLoop.DressedLoop.Num.Start

end
