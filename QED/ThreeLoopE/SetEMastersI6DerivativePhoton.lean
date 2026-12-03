/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6PhotonLog
import QED.DimReg.BetaPrime
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals

/-!
# The derivative with the outer photon integrated first

Integrating the photon on line six gives a strictly positive square for the
determinant of the affine coefficients. The logarithmic fiber is evaluated
in terms of a dilogarithm in the unit interval.
-/

public section

open MeasureTheory Set Real QED.DimReg QED.Polylog Filter Topology

namespace QED.ThreeLoopE

private theorem i6_outer_affine_photon_subst_eq {A B C D y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hy : y ∈ Ioo (0 : ℝ) 1) :
    let m := betaPrimeSubst (B / A) y
    let H := (1 - y) * (B * C) + y * (A * D)
    |betaPrimeSubstDeriv (B / A) y| * ((A + B * m) * (C + D * m))⁻¹ = H⁻¹ ∧
      4 * log (A + B * m) - 3 * log (C + D * m) =
        4 * log A + 3 * log B - log (1 - y) - 3 * log H := by
  have hy0 := hy.1
  have hv : 0 < 1 - y := sub_pos.mpr hy.2
  dsimp only
  set H := (1 - y) * (B * C) + y * (A * D)
  have hH : 0 < H := by dsimp [H]; positivity
  have eU : A + B * betaPrimeSubst (B / A) y = A / (1 - y) := by
    unfold betaPrimeSubst
    field_simp
    ring
  have eF : C + D * betaPrimeSubst (B / A) y = H / (B * (1 - y)) := by
    unfold betaPrimeSubst H
    field_simp
  rw [eU, eF]
  constructor
  · rw [betaPrimeSubstDeriv, abs_of_pos (by positivity)]
    field_simp
  · rw [Real.log_div hA.ne' hv.ne', Real.log_div hH.ne' (mul_pos hB hv).ne',
      Real.log_mul hB.ne' hv.ne']
    ring

private noncomputable def i6OuterLogPrim (k x : ℝ) : ℝ :=
  (Li₂ (k * x / (1 + k * x)) + log (1 + k * x) ^ 2 / 2 -
    log x * log (1 + k * x)) / k

private theorem i6_outerLogPrim_hasDerivAt {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (i6OuterLogPrim k) (-log x / (1 + k * x)) x := by
  have hp : 0 < 1 + k * x := by positivity
  have hb : 0 < k * x / (1 + k * x) := by positivity
  have hb1 : k * x / (1 + k * x) < 1 := (div_lt_one hp).2 (by linarith)
  have he : 1 - k * x / (1 + k * x) = (1 + k * x)⁻¹ := by
    field_simp
    ring
  have hd := (hasDerivAt_id' x).const_mul k
  have h1 := hd.const_add 1
  have hlog := h1.log hp.ne'
  have hLi := (hasDerivAt_Li₂' ⟨hb, hb1⟩).comp x (hd.div h1 hp.ne')
  have h := ((hLi.add ((hlog.pow 2).div_const 2)).sub
    ((Real.hasDerivAt_log hx.ne').mul hlog)).div_const k
  refine h.congr_deriv ?_
  simp only [mul_one, he, Real.log_inv, neg_neg]
  field_simp
  ring

private theorem i6_outerLogPrim_tendsto_zero (k : ℝ) :
    Tendsto (i6OuterLogPrim k) (𝓝[>] 0) (𝓝 0) := by
  have hA := ((hasDerivAt_id' (0 : ℝ)).const_mul k).const_add 1
  have hpos : (1 : ℝ) + k * 0 ≠ 0 := by simp
  have hlog := hA.log hpos
  have hL : Tendsto (fun x : ℝ => log (1 + k * x) / x) (𝓝[>] 0) (𝓝 k) := by
    have hd : HasDerivAt (fun x : ℝ => log (1 + k * x)) k 0 := by simpa using hlog
    refine hd.tendsto_slope_zero_right.congr fun x => ?_
    simp only [zero_add, mul_zero, add_zero, log_one, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have hlog0 : Tendsto (fun x : ℝ => log (1 + k * x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero, log_one] using
      hlog.continuousAt.continuousWithinAt.tendsto
  have hmul : Tendsto (fun x : ℝ => log x * log (1 + k * x)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_mul_log_zero.mul hL
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    field_simp [hx.ne']
  have hb := (((hasDerivAt_id' (0 : ℝ)).const_mul k).div hA hpos).continuousAt
  have hLi : Tendsto (fun x : ℝ => Li₂ (k * x / (1 + k * x))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => k * x / (1 + k * x)) 0 := hb
    have h := (hc.continuousWithinAt (s := Ioi 0)).tendsto
    simp only [mul_zero, zero_div] at h
    simpa only [Function.comp_def, Li₂_zero] using hasDerivAt_Li₂_zero.continuousAt.tendsto.comp h
  change Tendsto (fun x =>
    (Li₂ (k * x / (1 + k * x)) + log (1 + k * x) ^ 2 / 2 -
      log x * log (1 + k * x)) / k) (𝓝[>] 0) (𝓝 0)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, sub_zero]
    using (((hLi.add ((hlog0.pow 2).div_const 2)).sub hmul).div_const k)

private theorem i6_outerLogPrim_tendsto_one {k : ℝ} (hk : 0 < k) :
    Tendsto (i6OuterLogPrim k) (𝓝[<] 1)
      (𝓝 ((Li₂ (k / (1 + k)) + log (1 + k) ^ 2 / 2) / k)) := by
  have hd := i6_outerLogPrim_hasDerivAt hk (by norm_num : (0 : ℝ) < 1)
  simpa only [i6OuterLogPrim, mul_one, log_one, zero_mul, sub_zero] using
    hd.continuousAt.continuousWithinAt.tendsto

private theorem i6_outer_integral_neg_log_linear {k : ℝ} (hk : 0 < k) :
    (∫ x in (0 : ℝ)..1, -log x / (1 + k * x)) =
      (Li₂ (k / (1 + k)) + log (1 + k) ^ 2 / 2) / k := by
  have h := intervalIntegrable_and_integral_eq_of_nonneg
    (fun _ hx => i6_outerLogPrim_hasDerivAt hk hx.1)
    (fun x hx => by
      have hx0 := hx.1
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2.le)) (by positivity))
    (i6_outerLogPrim_tendsto_zero k) (i6_outerLogPrim_tendsto_one hk)
  simpa only [sub_zero] using h.2

private theorem i6_outer_integral_neg_log_affine_segment {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    (∫ y in Ioo (0 : ℝ) 1, -log (1 - y) / ((1 - y) * q + y * p)) =
      (Li₂ ((q - p) / q) + log (q / p) ^ 2 / 2) / (q - p) := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hk : 0 < (q - p) / p := div_pos hqp hp
  have hscale : ∀ x : ℝ, -log x / (x * q + (1 - x) * p) =
      p⁻¹ * (-log x / (1 + ((q - p) / p) * x)) := by
    intro x
    have h : x * q + (1 - x) * p = p * (1 + (q - p) / p * x) := by
      field_simp
      ring
    rw [h, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ y in (0 : ℝ)..1, (fun x => -log x / (x * q + (1 - x) * p)) (1 - y) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [sub_sub_cancel]
    _ = ∫ x in (0 : ℝ)..1, -log x / (x * q + (1 - x) * p) := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left
          (a := 0) (b := 1) (fun x => -log x / (x * q + (1 - x) * p)) 1
    _ = _ := by
      simp_rw [hscale]
      rw [intervalIntegral.integral_const_mul, i6_outer_integral_neg_log_linear hk]
      have h : 1 + (q - p) / p = q / p := by
        field_simp
        ring
      rw [h]
      have hh : (q - p) / p / (q / p) = (q - p) / q := by field_simp
      rw [hh]
      field_simp

private theorem i6_outer_integral_log_affine_segment {p q K : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫ y in Ioo (0 : ℝ) 1, ((1 - y) * q + y * p)⁻¹ *
      (K - log (1 - y) - 3 * log ((1 - y) * q + y * p))) =
      (K * (log q - log p) - 3 / 2 * (log q ^ 2 - log p ^ 2) +
        Li₂ ((q - p) / q) + log (q / p) ^ 2 / 2) / (q - p) := by
  let H (y : ℝ) : ℝ := (1 - y) * q + y * p
  have he (y : ℝ) : H y = q + (p - q) * y := by unfold H; ring
  have hq : 0 < q := hp.trans hpq
  have hqp : p - q ≠ 0 := sub_ne_zero.mpr hpq.ne
  have hpos (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < H y := by
    have hg : 0 ≤ (1 - y) * q := mul_nonneg (sub_nonneg.mpr hy.2) hq.le
    have hh : 0 ≤ y * p := mul_nonneg hy.1 hp.le
    rcases eq_or_lt_of_le hy.1 with h | h
    · simp [H, ← h, hq]
    · exact add_pos_of_nonneg_of_pos hg (mul_pos h hp)
  have hc : ContinuousOn H (Icc 0 1) := by unfold H; fun_prop
  have hlogc : ContinuousOn (fun y => log (H y)) (Icc 0 1) :=
    hc.log fun y hy => (hpos y hy).ne'
  have hinvc : ContinuousOn (fun y => (H y)⁻¹) (Icc 0 1) :=
    hc.inv₀ fun y hy => (hpos y hy).ne'
  have hmaini : IntervalIntegrable (fun y => (K - 3 * log (H y)) / H y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub (continuousOn_const.mul hlogc)).div hc
      (fun y hy => (hpos y hy).ne')
  have hmain :
      (∫ y in (0 : ℝ)..1, (K - 3 * log (H y)) / H y) =
        (K * (log q - log p) - 3 / 2 * (log q ^ 2 - log p ^ 2)) / (q - p) := by
    have hder (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun y => (K * log (H y) - (3 / 2) * log (H y) ^ 2) / (p - q))
          ((K - 3 * log (H y)) / H y) y := by
      have hh : HasDerivAt H (p - q) y := by
        rw [show H = (fun x => q + (p - q) * x) from funext he]
        simpa only [mul_one] using (((hasDerivAt_id' y).const_mul (p - q)).const_add q)
      have hy' : y ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hy
      have hd := hh.log (hpos y hy').ne'
      refine (((hd.const_mul K).sub ((hd.pow 2).const_mul (3 / 2))).div_const
        (p - q)).congr_deriv ?_
      field_simp [(hpos y hy').ne', hqp]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hmaini]
    simp only [H, sub_self, zero_mul, sub_zero, one_mul, zero_add, add_zero]
    field_simp [hqp, sub_ne_zero.mpr hpq.ne']
    ring
  have hsingi : IntervalIntegrable (fun y => -log (1 - y) / H y) volume 0 1 := by
    have hlog : IntervalIntegrable (fun y : ℝ => log (1 - y)) volume 0 1 := by
      simpa only [sub_self, sub_zero] using
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1).symm
    rw [show (fun y => -log (1 - y) / H y) = fun y => (-log (1 - y)) * (H y)⁻¹ by
      funext y; exact div_eq_mul_inv _ _]
    apply IntervalIntegrable.mul_continuousOn hlog.neg
    rwa [uIcc_of_le zero_le_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ y in (0 : ℝ)..1, (K - 3 * log (H y)) / H y + -log (1 - y) / H y := by
      apply intervalIntegral.integral_congr
      intro y _
      change (H y)⁻¹ * (K - log (1 - y) - 3 * log (H y)) = _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hmaini hsingi, hmain,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      unfold H
      rw [i6_outer_integral_neg_log_affine_segment hp hpq, ← add_div]
      ring


/-- The constant coefficient of (U) as a polynomial in the line-six parameter. -/
@[expose] def i6OuterU0 (a c m n : ℝ) : ℝ := a * ((c + n + 1) * m + (c + n)) + (c + n) * m

/-- The linear coefficient of (U) as a polynomial in the line-six parameter. -/
@[expose] def i6OuterU1 (c m n : ℝ) : ℝ := (c + n + 1) * m + (c + n)

/-- The constant coefficient of (F) as a polynomial in the line-six parameter. -/
@[expose] def i6OuterF0 (a c m n : ℝ) : ℝ :=
  (a + 1) * ((a + 1) * (c + n) + a + c ^ 2) * m + a * ((a + 1) * (c + n) + c ^ 2)

/-- The linear coefficient of (F) as a polynomial in the line-six parameter. -/
@[expose] def i6OuterF1 (c m n : ℝ) : ℝ := (1 + c) ^ 2 * m + (c + n) + c ^ 2

/-- The positive square root of the line-six determinant. -/
@[expose] def i6OuterDelta (a c m n : ℝ) : ℝ := a * i6OuterU1 c m n + n * m

/-- The polynomials are both affine in the line-six parameter. -/
theorem i6_outer_affine (a c l m n : ℝ) :
    i6U a 1 c l m n = i6OuterU0 a c m n + i6OuterU1 c m n * l ∧
      i6F a 1 c l m n = i6OuterF0 a c m n + i6OuterF1 c m n * l := by
  constructor
  · unfold i6U i6OuterU0 i6OuterU1
    ring
  · unfold i6F i6OuterF0 i6OuterF1
    ring

/-- The line-six determinant is an exact square. -/
theorem i6_outer_det (a c m n : ℝ) :
    i6OuterU1 c m n * i6OuterF0 a c m n - i6OuterU0 a c m n * i6OuterF1 c m n =
      i6OuterDelta a c m n ^ 2 := by
  unfold i6OuterDelta i6OuterU0 i6OuterU1 i6OuterF0 i6OuterF1
  ring

/-- The moment numerator of the logarithmic affine fiber. -/
@[expose] noncomputable def i6OuterMoment (L P Z : ℝ) : ℝ := P * L + Li₂ Z

/-- The four-dimensional derivative kernel with the line-six photon integrated out. -/
@[expose] noncomputable def i6OuterLog (a c m n : ℝ) : ℝ :=
  let A := i6OuterU0 a c m n
  let B := i6OuterU1 c m n
  let C := i6OuterF0 a c m n
  let D := i6OuterF1 c m n
  let delta := i6OuterDelta a c m n
  i6OuterMoment (log (B * C / (A * D))) (log (A ^ 2 * B ^ 2 / (D ^ 2 * C)))
    (delta ^ 2 / (B * C)) / delta ^ 2

private theorem i6_integral_outer_affine_log {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (h : A * D < B * C) :
    (∫ l in Ioi (0 : ℝ), ((A + B * l) * (C + D * l))⁻¹ *
      (4 * log (A + B * l) - 3 * log (C + D * l))) =
      i6OuterMoment (log (B * C / (A * D))) (log (A ^ 2 * B ^ 2 / (D ^ 2 * C)))
        ((B * C - A * D) / (B * C)) / (B * C - A * D) := by
  let K := 4 * log A + 3 * log B
  have hr := div_pos hB hA
  calc
    _ = ∫ y in Ioo (0 : ℝ) 1, ((1 - y) * (B * C) + y * (A * D))⁻¹ *
        (K - log (1 - y) - 3 * log ((1 - y) * (B * C) + y * (A * D))) := by
      rw [← image_betaPrimeSubst hr, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun _ hy => hasDerivWithinAt_betaPrimeSubst hr hy) (injOn_betaPrimeSubst hr)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      obtain ⟨hw, hlog⟩ := i6_outer_affine_photon_subst_eq hA hB hC hD hy
      rw [smul_eq_mul, ← mul_assoc, hw, hlog]
    _ = _ := by
      rw [i6_outer_integral_log_affine_segment (mul_pos hA hD) h, i6OuterMoment]
      rw [log_div (mul_pos hB hC).ne' (mul_pos hA hD).ne',
        log_div (by positivity) (by positivity),
        log_mul (pow_pos hA 2).ne' (pow_pos hB 2).ne',
        log_mul (pow_pos hD 2).ne' hC.ne',
        log_mul hB.ne' hC.ne', log_mul hA.ne' hD.ne']
      simp only [log_pow, Nat.cast_ofNat, K]
      ring

/-- At fixed positive values of the other parameters, the line-six logarithmic fiber. -/
theorem i6_integral_outer_log_eq {a c m n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) :
    (∫ l in Ioi (0 : ℝ), (i6U a 1 c l m n * i6F a 1 c l m n)⁻¹ *
      (4 * log (i6U a 1 c l m n) - 3 * log (i6F a 1 c l m n))) =
      i6OuterLog a c m n := by
  have hA : 0 < i6OuterU0 a c m n := by unfold i6OuterU0; positivity
  have hB : 0 < i6OuterU1 c m n := by unfold i6OuterU1; positivity
  have hC : 0 < i6OuterF0 a c m n := by unfold i6OuterF0; positivity
  have hD : 0 < i6OuterF1 c m n := by unfold i6OuterF1; positivity
  have hd : 0 < i6OuterDelta a c m n := by unfold i6OuterDelta i6OuterU1; positivity
  have h : i6OuterU0 a c m n * i6OuterF1 c m n <
      i6OuterU1 c m n * i6OuterF0 a c m n := by
    apply sub_pos.mp
    rw [i6_outer_det]
    positivity
  simp_rw [fun l => (i6_outer_affine a c l m n).1, fun l => (i6_outer_affine a c l m n).2]
  rw [i6_integral_outer_affine_log hA hB hC hD h, i6_outer_det]
  rfl

end QED.ThreeLoopE
