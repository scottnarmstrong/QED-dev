/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityTrilog
public import QED.ThreeLoopE.SetEMastersI4P2ScaleValues
public import QED.ThreeLoopE.SetEMastersI4P2OuterScaleBasic
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteDilog
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues
import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog

/-!
# Set (e), master I₄: uniform values of the quadratic scale moments

A product of two scale logarithms is a combination of squares of the
logarithm of a fractional-linear function. The square over a simple pole
has one primitive in the real dilogarithm and the real trilogarithm,
whatever the relative position of the slopes.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial QED.Polylog

namespace QED.ThreeLoopE

/-- Primitive of `log V ^ 2` over the pole at `V = 1 / B`. -/
noncomputable def i4P2RatioPrim (B V : ℝ) : ℝ :=
  log V ^ 2 * log (1 - B * V) + 2 * log V * i4RealDilog (B * V) - 2 * i4RealTrilog (B * V)

theorem i4_p2_ratio_prim_zero (V : ℝ) : i4P2RatioPrim 0 V = 0 := by
  simp [i4P2RatioPrim, i4_outer_real_dilog_at_zero, i4_real_trilog_zero]

theorem i4_p2_ratio_prim_one (B : ℝ) : i4P2RatioPrim B 1 = -2 * i4RealTrilog B := by
  simp [i4P2RatioPrim]

private theorem ratio_prim_deriv {V : ℝ → ℝ} {V' B s : ℝ} (hV : HasDerivAt V V' s)
    (h0 : 0 < V s) (h1 : B * V s ≠ 1) :
    HasDerivAt (fun s => i4P2RatioPrim B (V s)) (log (V s) ^ 2 * (B * V' / (B * V s - 1))) s := by
  by_cases hB : B = 0
  · subst hB
    simp only [i4_p2_ratio_prim_zero, zero_mul, zero_div, mul_zero]
    exact hasDerivAt_const s 0
  · have hBV : B * V s ≠ 0 := mul_ne_zero hB h0.ne'
    have hc : 1 - B * V s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hc' : B * V s - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hx := hV.const_mul B
    have hL := hV.log h0.ne'
    have hD := (i4_hasDerivAt_real_dilog h1 hBV).comp s hx
    have hT := (i4_hasDerivAt_real_trilog h1 hBV).comp s hx
    have H := (((hL.pow 2).mul ((hx.const_sub 1).log hc)).add ((hL.const_mul 2).mul hD)).sub
      (hT.const_mul 2)
    refine H.congr_deriv ?_
    simp only [Function.comp_apply, Pi.pow_apply]
    have hV0 := h0.ne'
    rw [show 1 - B * V s = -(B * V s - 1) by ring, div_neg, neg_div, neg_neg]
    field_simp
    push_cast
    ring

private theorem ratio_deriv {b c s : ℝ} (hc : 1 - c * s ≠ 0) :
    HasDerivAt (fun s => (1 - b * s) / (1 - c * s)) ((c - b) / (1 - c * s) ^ 2) s := by
  have hN := ((hasDerivAt_id' s).const_mul b).const_sub 1
  have hD := ((hasDerivAt_id' s).const_mul c).const_sub 1
  refine (hN.div hD hc).congr_deriv ?_
  congr 1
  ring

private theorem pole_algebra {b c C : ℝ} (hb : b ≠ 0) (hC : C ≠ 0) (h : c - b ≠ 0) :
    c / b * ((c - b) / C ^ 2) / ((c - b) / (b * C)) = c / C := by
  field_simp

private theorem moving_pole_algebra {a b c A C : ℝ} (hA : A ≠ 0) (hC : C ≠ 0) (h : b - c ≠ 0)
    (hab : a - b ≠ 0) :
    (a - c) / (a - b) * ((c - b) / C ^ 2) / ((b - c) * A / ((a - b) * C)) =
      -(a - c) / (C * A) := by
  rw [show c - b = -(b - c) by ring]
  field_simp

/-- Moment of the squared logarithm of a ratio of affine factors, times its slope. -/
noncomputable def i4P2RatioMoment (a b c : ℝ) : ℝ :=
  a * ∫ s in Ioo (0 : ℝ) 1, (log (1 - b * s) - log (1 - c * s)) ^ 2 / (1 - a * s)

private theorem ratio_moment_data {a b c : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1)
    (hc : c < 1) :
    IntegrableOn (fun s => (log (1 - b * s) - log (1 - c * s)) ^ 2 / (1 - a * s)) (Ioo 0 1) ∧
      i4P2RatioMoment a b c = a * (i4ScaleSqAffineValue a b b - 2 * i4ScaleSqAffineValue a b c +
        i4ScaleSqAffineValue a c c) := by
  have H := i4_scale_lin_prod_value ha ha0 [(1, .affine b), (-1, .affine c)]
    [(1, .affine b), (-1, .affine c)] (by simp [i4ScaleLogLetterValid, hb, hc])
    (by simp [i4ScaleLogLetterValid, hb, hc])
  have hs : i4ScaleSqAffineValue a c b = i4ScaleSqAffineValue a b c := by
    rw [← i4_integral_scale_sq_affine_value ha ha0 hc hb,
      ← i4_integral_scale_sq_affine_value ha ha0 hb hc]
    simp only [mul_comm]
  have he : (fun s => i4ScaleLin [(1, .affine b), (-1, .affine c)] s *
      i4ScaleLin [(1, .affine b), (-1, .affine c)] s / (1 - a * s)) =
      fun s => (log (1 - b * s) - log (1 - c * s)) ^ 2 / (1 - a * s) := by
    funext s
    simp only [i4ScaleLin, i4ScaleLogLetterFun, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  dsimp only at H
  rw [he] at H
  refine ⟨H.1, ?_⟩
  rw [i4P2RatioMoment, H.2]
  simp only [i4ScaleLinProdValue, i4ScaleLogPairValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hs]
  ring

private theorem interval_ftc {F f : ℝ → ℝ} (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (f s) s)
    (hi : IntegrableOn f (Ioo 0 1)) : ∫ s in Ioo (0 : ℝ) 1, f s = F 1 - F 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by rwa [uIcc_of_le zero_le_one] at hs))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi)

theorem i4_p2_ratio_moment {a b c : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1) (hb0 : b ≠ 0)
    (hc : c < 1) (hab : a ≠ b) (hbc : b ≠ c) :
    i4P2RatioMoment a b c =
      i4P2RatioPrim (c / b) ((1 - b) / (1 - c)) + 2 * i4RealTrilog (c / b) -
        i4P2RatioPrim ((a - c) / (a - b)) ((1 - b) / (1 - c)) -
          2 * i4RealTrilog ((a - c) / (a - b)) := by
  have hi := (ratio_moment_data ha ha0 hb hc).1
  let V (s : ℝ) := (1 - b * s) / (1 - c * s)
  let F (s : ℝ) := i4P2RatioPrim (c / b) (V s) - i4P2RatioPrim ((a - c) / (a - b)) (V s)
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt F
      (a * ((log (1 - b * s) - log (1 - c * s)) ^ 2 / (1 - a * s))) s := by
    have pa := i4_scale_affine_pos ha hs
    have pb := i4_scale_affine_pos hb hs
    have pc := i4_scale_affine_pos hc hs
    have hV := ratio_deriv (b := b) pc.ne'
    have e1 : (a - c) / (a - b) * V s - 1 = (b - c) * (1 - a * s) / ((a - b) * (1 - c * s)) := by
      have := pc.ne'
      simp only [V]
      field_simp
      ring
    have e2 : c / b * V s - 1 = (c - b) / (b * (1 - c * s)) := by
      have := pc.ne'
      simp only [V]
      field_simp
      ring
    have n1 : (a - c) / (a - b) * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e1]
      exact div_ne_zero (mul_ne_zero h2 pa.ne') (mul_ne_zero h1 pc.ne')
    have n2 : c / b * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e2]
      exact div_ne_zero (sub_ne_zero.mpr hbc.symm) (mul_ne_zero hb0 pc.ne')
    have p := div_pos pb pc
    refine ((ratio_prim_deriv hV p n2).sub (ratio_prim_deriv hV p n1)).congr_deriv ?_
    change log (V s) ^ 2 * (c / b * ((c - b) / (1 - c * s) ^ 2) / (c / b * V s - 1)) -
      log (V s) ^ 2 * ((a - c) / (a - b) * ((c - b) / (1 - c * s) ^ 2) /
        ((a - c) / (a - b) * V s - 1)) = _
    rw [e1, e2, show log (V s) = _ from log_div pb.ne' pc.ne']
    rw [pole_algebra hb0 pc.ne' (sub_ne_zero.mpr hbc.symm),
      moving_pole_algebra pa.ne' pc.ne' h2 h1]
    have e : c / (1 - c * s) - -(a - c) / ((1 - c * s) * (1 - a * s)) = a / (1 - a * s) := by
      rw [div_sub_div _ _ pc.ne' (mul_ne_zero pc.ne' pa.ne'), div_eq_div_iff
        (mul_ne_zero pc.ne' (mul_ne_zero pc.ne' pa.ne')) pa.ne']
      ring
    linear_combination (log (1 - b * s) - log (1 - c * s)) ^ 2 * e
  have H := interval_ftc hd (hi.const_mul a)
  rw [integral_const_mul] at H
  rw [i4P2RatioMoment, H]
  simp only [F, V, mul_one, mul_zero, sub_zero, div_one, i4_p2_ratio_prim_one]
  ring

theorem i4_p2_ratio_moment_diag {a c : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hc : c < 1)
    (hac : a ≠ c) :
    i4P2RatioMoment a a c =
      i4P2RatioPrim (c / a) ((1 - a) / (1 - c)) + 2 * i4RealTrilog (c / a) -
        log ((1 - a) / (1 - c)) ^ 3 / 3 := by
  have hi := (ratio_moment_data ha ha0 ha hc).1
  let V (s : ℝ) := (1 - a * s) / (1 - c * s)
  let F (s : ℝ) := i4P2RatioPrim (c / a) (V s) - log (V s) ^ 3 / 3
  have h2 : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt F
      (a * ((log (1 - a * s) - log (1 - c * s)) ^ 2 / (1 - a * s))) s := by
    have pa := i4_scale_affine_pos ha hs
    have pc := i4_scale_affine_pos hc hs
    have hV := ratio_deriv (b := a) pc.ne'
    have e2 : c / a * V s - 1 = (c - a) / (a * (1 - c * s)) := by
      have := pc.ne'
      simp only [V]
      field_simp
      ring
    have n2 : c / a * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e2]
      exact div_ne_zero h2 (mul_ne_zero ha0 pc.ne')
    have p := div_pos pa pc
    refine ((ratio_prim_deriv hV p n2).sub (((hV.log p.ne').pow 3).div_const 3)).congr_deriv ?_
    change log (V s) ^ 2 * (c / a * ((c - a) / (1 - c * s) ^ 2) / (c / a * V s - 1)) -
      _ * log (V s) ^ 2 * ((c - a) / (1 - c * s) ^ 2 / ((1 - a * s) / (1 - c * s))) / 3 = _
    rw [e2, show log (V s) = _ from log_div pa.ne' pc.ne', pole_algebra ha0 pc.ne' h2]
    have e : c / (1 - c * s) - (c - a) / (1 - c * s) ^ 2 / ((1 - a * s) / (1 - c * s)) =
        a / (1 - a * s) := by
      rw [div_div_div_eq, div_sub_div _ _ pc.ne' (mul_ne_zero (pow_ne_zero 2 pc.ne') pa.ne'),
        div_eq_div_iff (mul_ne_zero pc.ne' (mul_ne_zero (pow_ne_zero 2 pc.ne') pa.ne')) pa.ne']
      ring
    push_cast
    linear_combination (log (1 - a * s) - log (1 - c * s)) ^ 2 * e
  have H := interval_ftc hd (hi.const_mul a)
  rw [integral_const_mul] at H
  rw [i4P2RatioMoment, H]
  simp only [F, V, mul_one, mul_zero, sub_zero, div_one, i4_p2_ratio_prim_one, log_one]
  ring

private theorem improper_ftc {F f : ℝ → ℝ} {L : ℝ}
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt F (f s) s) (h0 : Tendsto F (𝓝[>] 0) (𝓝 L))
    (hi : IntegrableOn f (Ioo 0 1)) : ∫ s in Ioo (0 : ℝ) 1, f s = F 1 - L := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun s hs => hd s (Ioo_subset_Ioc_self hs))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi) h0
    ((hd 1 (right_mem_Ioc.mpr zero_lt_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private theorem trilog_continuousAt_one : ContinuousAt i4RealTrilog 1 := by
  have hv : i4RealTrilog 1 = zeta3 := i4_real_trilog_one
  have hl : Tendsto i4RealTrilog (𝓝[<] 1) (𝓝 zeta3) := by
    refine i4_tendsto_trilog_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    rw [i4RealTrilog, ite_eq_left ht.le]
  have hr : Tendsto i4RealTrilog (𝓝[>] 1) (𝓝 zeta3) := by
    have hI : Tendsto (fun t : ℝ => 1 / t) (𝓝[>] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ => 1 / t) 1 :=
          continuousAt_const.div continuousAt_id one_ne_zero
        simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
        exact (div_lt_one (zero_lt_one.trans ht)).2 ht
    have hL : Tendsto log (𝓝[>] 1) (𝓝 0) := by
      have := (continuousAt_log one_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      rwa [log_one] at this
    have H := ((i4_tendsto_trilog_one.comp hI).sub ((hL.pow 3).div_const 6)).add
      (hL.const_mul (π ^ 2 / 3))
    norm_num at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    rw [i4RealTrilog, ite_eq_right (not_le.mpr ht)]
    simp
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨by rw [ContinuousWithinAt, hv]; exact hl, by rw [ContinuousWithinAt, hv]; exact hr⟩

private theorem trilog_continuousAt_zero : ContinuousAt i4RealTrilog 0 := by
  refine ((i4_hasDerivAt_trilog zero_lt_one).continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
  rw [i4RealTrilog, ite_eq_left (mem_Iio.mp ht).le]

/-- Moment of the squared logarithm of a ratio of affine factors at the scale pole. -/
noncomputable def i4P2RatioMomentZero (b c : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) 1, (log (1 - b * s) - log (1 - c * s)) ^ 2 / s

private theorem ratio_moment_zero_data {b c : ℝ} (hb : b < 1) (hc : c < 1) :
    IntegrableOn (fun s => (log (1 - b * s) - log (1 - c * s)) ^ 2 / s) (Ioo 0 1) ∧
      i4P2RatioMomentZero b c = i4ScaleLogProductZeroValue b b -
        2 * i4ScaleLogProductZeroValue b c + i4ScaleLogProductZeroValue c c := by
  have H := i4_scale_lin_prod_zero_value [(1, .affine b), (-1, .affine c)] [(1, b), (-1, c)]
    (by simp [i4ScaleLogLetterValid, hb, hc]) (by simp [hb, hc])
  have hs : i4ScaleLogProductZeroValue c b = i4ScaleLogProductZeroValue b c := by
    rw [← i4_scale_log_product_zero_value hc hb, ← i4_scale_log_product_zero_value hb hc]
    simp only [mul_comm]
  have he : (fun s => i4ScaleLin [(1, .affine b), (-1, .affine c)] s *
      i4ScaleAffineLin [(1, b), (-1, c)] s / s) =
      fun s => (log (1 - b * s) - log (1 - c * s)) ^ 2 / s := by
    funext s
    simp only [i4ScaleLin, i4ScaleAffineLin, i4ScaleLogLetterFun, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  dsimp only at H
  rw [he] at H
  refine ⟨H.1, ?_⟩
  rw [i4P2RatioMomentZero, H.2]
  simp only [i4ScaleLinProdZeroValue, i4ScaleLogPairZero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hs]
  ring

private theorem ratio_prim_start {b c : ℝ} (hbc : b ≠ c) :
    Tendsto (fun s => i4P2RatioPrim 1 ((1 - b * s) / (1 - c * s))) (𝓝[>] 0)
      (𝓝 (-2 * zeta3)) := by
  let V (s : ℝ) := (1 - b * s) / (1 - c * s)
  have hV0 : V 0 = 1 := by simp [V]
  have hVd : DifferentiableAt ℝ V 0 := (ratio_deriv (b := b) (c := c) (s := 0)
    (by norm_num)).differentiableAt
  let U (s : ℝ) := (b - c) / (1 - c * s)
  have hU0 : U 0 ≠ 0 := by simpa [U] using sub_ne_zero.mpr hbc
  have hUd : DifferentiableAt ℝ U 0 :=
    (differentiableAt_const _).div (by fun_prop) (by norm_num)
  have hl := i4_outer_log_expansion_of_differentiable (hVd.log (by rw [hV0]; norm_num))
  rw [hV0, log_one, map_zero] at hl
  have hcne : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 - c * s ≠ 0 := by
    have : ContinuousAt (fun s : ℝ => 1 - c * s) 0 := by fun_prop
    exact (this.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hc := i4_outer_log_expansion_congr (i4_p2_log_unit_expansion (n := 1) hU0 hUd)
    (G := fun s => log (1 - V s)) (by
      filter_upwards [hcne] with s hs
      congr 1
      simp only [U, V, zpow_one]
      rw [one_sub_div hs, mul_div_assoc']
      congr 1
      ring)
  have hD := i4_outer_dilog_expansion_one hVd hV0 hc
  have H := i4_outer_log_expansion_add
    (i4_outer_log_expansion_mul (i4_outer_log_expansion_pow hl 2) hc)
    (i4_outer_log_expansion_mul (i4_outer_log_expansion_mul_const hl 2) hD)
  have h0 : ((0 : Polynomial ℝ) ^ 2 * (C (log (U 0)) + C ((1 : ℤ) : ℝ) * X) +
      C 2 * 0 * C (π ^ 2 / 6)) = C 0 := by simp
  rw [h0] at H
  have hT := (trilog_continuousAt_one.tendsto.comp
    (hV0 ▸ hVd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))).const_mul 2
  have := (i4_outer_log_expansion_tendsto H).sub hT
  rw [i4_real_trilog_one, zero_sub, ← neg_mul] at this
  refine this.congr fun s => ?_
  simp only [i4P2RatioPrim, one_mul, Function.comp_apply, V]

theorem i4_p2_ratio_moment_zero {b c : ℝ} (hb : b < 1) (hb0 : b ≠ 0) (hc : c < 1)
    (hbc : b ≠ c) :
    i4P2RatioMomentZero b c =
      i4P2RatioPrim 1 ((1 - b) / (1 - c)) + 2 * zeta3 -
        i4P2RatioPrim (c / b) ((1 - b) / (1 - c)) - 2 * i4RealTrilog (c / b) := by
  have hi := (ratio_moment_zero_data hb hc).1
  let V (s : ℝ) := (1 - b * s) / (1 - c * s)
  let F (s : ℝ) := i4P2RatioPrim 1 (V s) - i4P2RatioPrim (c / b) (V s)
  have h2 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h3 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have e2 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      c / b * V s - 1 = (c - b) / (b * (1 - c * s)) := by
    have := (i4_scale_affine_pos hc hs).ne'
    simp only [V]
    field_simp
    ring
  have hd2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := by
    have pc := i4_scale_affine_pos hc hs
    have n2 : c / b * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e2 hs]
      exact div_ne_zero h3 (mul_ne_zero hb0 pc.ne')
    exact ratio_prim_deriv (ratio_deriv (b := b) pc.ne')
      (div_pos (i4_scale_affine_pos hb hs) pc) n2
  have hd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : HasDerivAt F
      ((log (1 - b * s) - log (1 - c * s)) ^ 2 / s) s := by
    have hs' := Ioc_subset_Icc_self hs
    have pb := i4_scale_affine_pos hb hs'
    have pc := i4_scale_affine_pos hc hs'
    have hs0 := hs.1.ne'
    have e1 : 1 * V s - 1 = (c - b) * s / (1 - c * s) := by
      simp only [V]
      rw [one_mul, div_sub_one pc.ne']
      congr 1
      ring
    have n1 : 1 * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e1]
      exact div_ne_zero (mul_ne_zero h3 hs0) pc.ne'
    refine ((ratio_prim_deriv (ratio_deriv (b := b) pc.ne') (div_pos pb pc) n1).sub
      (hd2 s hs')).congr_deriv ?_
    change log (V s) ^ 2 * (1 * ((c - b) / (1 - c * s) ^ 2) / (1 * V s - 1)) -
      log (V s) ^ 2 * (c / b * ((c - b) / (1 - c * s) ^ 2) / (c / b * V s - 1)) = _
    rw [e1, e2 hs', show log (V s) = _ from log_div pb.ne' pc.ne', pole_algebra hb0 pc.ne' h3]
    have e : 1 * ((c - b) / (1 - c * s) ^ 2) / ((c - b) * s / (1 - c * s)) - c / (1 - c * s) =
        1 / s := by
      have hC := pc.ne'
      rw [one_mul, div_div_div_eq, div_sub_div _ _ (mul_ne_zero (pow_ne_zero 2 hC)
        (mul_ne_zero h3 hs0)) hC, div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hC)
        (mul_ne_zero h3 hs0)) hC) hs0]
      ring
    linear_combination (log (1 - b * s) - log (1 - c * s)) ^ 2 * e
  have h0 := (ratio_prim_start hbc).sub
    ((hd2 0 (left_mem_Icc.mpr zero_le_one)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  rw [i4P2RatioMomentZero, improper_ftc hd h0 hi]
  simp only [F, V, mul_one, mul_zero, sub_zero, div_one, i4_p2_ratio_prim_one]
  ring

/-- Moment of the squared logarithm of `s / (1 - b s)`, times its slope. -/
noncomputable def i4P2ScaleRatioMoment (a b : ℝ) : ℝ :=
  a * ∫ s in Ioo (0 : ℝ) 1, (log s - log (1 - b * s)) ^ 2 / (1 - a * s)

private theorem scale_ratio_moment_data {a b : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1) :
    IntegrableOn (fun s => (log s - log (1 - b * s)) ^ 2 / (1 - a * s)) (Ioo 0 1) ∧
      i4P2ScaleRatioMoment a b = a * (i4ScaleSqValue a - 2 * i4ScaleSqMixedValue a b +
        i4ScaleSqAffineValue a b b) := by
  have H := i4_scale_lin_prod_value ha ha0 [(1, .scale), (-1, .affine b)]
    [(1, .scale), (-1, .affine b)] (by simp [i4ScaleLogLetterValid, hb])
    (by simp [i4ScaleLogLetterValid, hb])
  have he : (fun s => i4ScaleLin [(1, .scale), (-1, .affine b)] s *
      i4ScaleLin [(1, .scale), (-1, .affine b)] s / (1 - a * s)) =
      fun s => (log s - log (1 - b * s)) ^ 2 / (1 - a * s) := by
    funext s
    simp only [i4ScaleLin, i4ScaleLogLetterFun, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  dsimp only at H
  rw [he] at H
  refine ⟨H.1, ?_⟩
  rw [i4P2ScaleRatioMoment, H.2]
  simp only [i4ScaleLinProdValue, i4ScaleLogPairValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

private theorem scale_prim_start (B b : ℝ) :
    Tendsto (fun s => i4P2RatioPrim B (s / (1 - b * s))) (𝓝[>] 0) (𝓝 0) := by
  let U (s : ℝ) := 1 / (1 - b * s)
  have hU0 : U 0 ≠ 0 := by simp [U]
  have hUd : DifferentiableAt ℝ U 0 :=
    (differentiableAt_const _).div (by fun_prop) (by norm_num)
  let V (s : ℝ) := s / (1 - b * s)
  have hV0 : V 0 = 0 := by simp [V]
  have hVd : DifferentiableAt ℝ V 0 :=
    differentiableAt_id.div (by fun_prop) (by norm_num)
  have hl := i4_outer_log_expansion_congr (i4_p2_log_unit_expansion (n := 1) hU0 hUd)
    (G := fun s => log (V s)) (Eventually.of_forall fun s => by
      simp only [U, V, zpow_one]
      congr 1
      ring)
  have hBd : DifferentiableAt ℝ (fun s => B * V s) 0 := hVd.const_mul B
  have hB0 : B * V 0 = 0 := by rw [hV0, mul_zero]
  have hc := i4_outer_log_expansion_of_differentiable ((hBd.const_sub 1).log (by
    rw [hB0]; norm_num))
  rw [hB0, sub_zero, log_one, map_zero] at hc
  have hD := i4_outer_dilog_expansion_regular hBd (by rw [hB0]; norm_num)
  rw [hB0, i4_outer_real_dilog_at_zero, map_zero] at hD
  have H := i4_outer_log_expansion_add
    (i4_outer_log_expansion_mul (i4_outer_log_expansion_pow hl 2) hc)
    (i4_outer_log_expansion_mul (i4_outer_log_expansion_mul_const hl 2) hD)
  rw [mul_zero, mul_zero, add_zero, ← map_zero C] at H
  have hT := (trilog_continuousAt_zero.tendsto.comp
    (hB0 ▸ hBd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))).const_mul 2
  have := (i4_outer_log_expansion_tendsto H).sub hT
  rw [i4_real_trilog_zero, mul_zero, sub_zero] at this
  exact this

theorem i4_p2_scale_ratio_moment {a b : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1) :
    i4P2ScaleRatioMoment a b =
      i4P2RatioPrim (-b) (1 / (1 - b)) - i4P2RatioPrim (a - b) (1 / (1 - b)) := by
  have hi := (scale_ratio_moment_data ha ha0 hb).1
  let V (s : ℝ) := s / (1 - b * s)
  let F (s : ℝ) := i4P2RatioPrim (-b) (V s) - i4P2RatioPrim (a - b) (V s)
  have hd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : HasDerivAt F
      (a * ((log s - log (1 - b * s)) ^ 2 / (1 - a * s))) s := by
    have hs' := Ioc_subset_Icc_self hs
    have pa := i4_scale_affine_pos ha hs'
    have pb := i4_scale_affine_pos hb hs'
    have := pa.ne'
    have hb' := pb.ne'
    have hV : HasDerivAt V (1 / (1 - b * s) ^ 2) s := by
      refine ((hasDerivAt_id' s).div (((hasDerivAt_id' s).const_mul b).const_sub 1)
        hb').congr_deriv ?_
      congr 1
      ring
    have e1 : -b * V s - 1 = -1 / (1 - b * s) := by
      simp only [V]
      rw [mul_div_assoc', div_sub_one hb']
      congr 1
      ring
    have e2 : (a - b) * V s - 1 = -(1 - a * s) / (1 - b * s) := by
      simp only [V]
      rw [mul_div_assoc', div_sub_one hb']
      congr 1
      ring
    have n1 : -b * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e1]
      exact div_ne_zero (by norm_num) hb'
    have n2 : (a - b) * V s ≠ 1 := by
      refine sub_ne_zero.mp ?_
      rw [e2]
      exact div_ne_zero (neg_ne_zero.mpr pa.ne') hb'
    have p := div_pos hs.1 pb
    refine ((ratio_prim_deriv hV p n1).sub (ratio_prim_deriv hV p n2)).congr_deriv ?_
    rw [e1, e2, show log (V s) = _ from log_div hs.1.ne' hb']
    have e : -b * (1 / (1 - b * s) ^ 2) / (-1 / (1 - b * s)) -
        (a - b) * (1 / (1 - b * s) ^ 2) / (-(1 - a * s) / (1 - b * s)) = a / (1 - a * s) := by
      have hA := pa.ne'
      rw [mul_one_div, mul_one_div, div_div_div_eq, div_div_div_eq, div_sub_div _ _
        (mul_ne_zero (pow_ne_zero 2 hb') (by norm_num))
        (mul_ne_zero (pow_ne_zero 2 hb') (neg_ne_zero.mpr hA)), div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb') (by norm_num))
        (mul_ne_zero (pow_ne_zero 2 hb') (neg_ne_zero.mpr hA))) hA]
      ring
    linear_combination (log s - log (1 - b * s)) ^ 2 * e
  have h0 := (scale_prim_start (-b) b).sub (scale_prim_start (a - b) b)
  have H := improper_ftc hd h0 (hi.const_mul a)
  rw [integral_const_mul] at H
  rw [i4P2ScaleRatioMoment, H]
  simp only [F, V, mul_one, sub_zero]

theorem i4_p2_sq_value {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0) :
    a * i4ScaleSqValue a = 2 * i4RealTrilog a := by
  rw [i4_p2_outer_scale_log_sq_explicit ha ha0, i4RealTrilog, ite_eq_left ha.le]
  field_simp

private theorem affine_sq_moment {a b : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1) :
    a * i4ScaleSqAffineValue a b b = i4P2RatioMoment a b 0 := by
  rw [← i4_integral_scale_sq_affine_value ha ha0 hb hb, i4P2RatioMoment]
  simp [pow_two]

theorem i4_p2_sq_affine_value {a b c : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1)
    (hc : c < 1) :
    a * i4ScaleSqAffineValue a b c =
      (i4P2RatioMoment a b 0 + i4P2RatioMoment a c 0 - i4P2RatioMoment a b c) / 2 := by
  rw [← affine_sq_moment ha ha0 hb, ← affine_sq_moment ha ha0 hc,
    (ratio_moment_data ha ha0 hb hc).2]
  ring

theorem i4_p2_sq_mixed_value {a b : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1) :
    a * i4ScaleSqMixedValue a b =
      (2 * i4RealTrilog a + i4P2RatioMoment a b 0 - i4P2ScaleRatioMoment a b) / 2 := by
  rw [← affine_sq_moment ha ha0 hb, ← i4_p2_sq_value ha ha0, (scale_ratio_moment_data ha ha0 hb).2]
  ring

theorem i4_p2_log_product_zero_value {b c : ℝ} (hb : b < 1) (hc : c < 1) :
    i4ScaleLogProductZeroValue b c =
      (i4P2RatioMomentZero b 0 + i4P2RatioMomentZero c 0 - i4P2RatioMomentZero b c) / 2 := by
  have h {b : ℝ} (hb : b < 1) : i4ScaleLogProductZeroValue b b = i4P2RatioMomentZero b 0 := by
    rw [← i4_scale_log_product_zero_value hb hb, i4P2RatioMomentZero]
    simp [pow_two]
  rw [← h hb, ← h hc, (ratio_moment_zero_data hb hc).2]
  ring

theorem i4_p2_ratio_moment_self (a b : ℝ) : i4P2RatioMoment a b b = 0 := by
  simp [i4P2RatioMoment]

theorem i4_p2_ratio_moment_zero_self (b : ℝ) : i4P2RatioMomentZero b b = 0 := by
  simp [i4P2RatioMomentZero]

end QED.ThreeLoopE

end
