/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeIterated
public import QED.ThreeLoopE.SetEMastersI6DerivativeQFiber
public import QED.ThreeLoopE.SetEMastersI6DerivativeZFiber

/-!
# A two-dimensional logarithmic period for the first derivative

The share and bounded logarithmic fibers have explicit primitives.
After these two integrations the remaining variables are w and h.
-/

public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The factor containing the outer scale in the logarithmic companion. -/
@[expose] noncomputable def i6DerivPH (w h : ℝ) : ℝ :=
  log (i6DerivW w * i6DerivH w h ^ 3 / h ^ 4)

/-- The density of the remaining two-dimensional period. -/
@[expose] noncomputable def i6DerivativeTwo (w h : ℝ) : ℝ :=
  (1 - 2 * w) / (i6DerivW w * i6DerivH w h) *
    ((i6DerivQClosed w h + i6DerivJ w * i6DerivPH w h) * i6ZLogMoment w h +
      i6DerivJ w * (i6ZProductMoment w h + i6ZDilogMoment w h))

private theorem i6_derivP_split {w q h z : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hq : q ∈ Ioo w (1 - w))
    (hz : z ∈ Ioo (0 : ℝ) h) :
    i6DerivP w q h z = i6DerivQ w h q + i6DerivPZ w z + i6DerivPH w h := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hq0 := hw0.trans hq.1
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hv1 := sub_pos.mpr hq.1
  have hv2 : 0 < 1 - q - w := by linarith [hq.2]
  have hz0 := hz.1
  have hh0 := hz0.trans hz.2
  have he : 0 < h + 1 - q := by linarith
  have hhw : 0 < h + 1 - w := by linarith
  have hHw : 0 < h + w := by positivity
  have hzw : 0 < z + 1 - w := by linarith
  have hZw : 0 < z + w := by positivity
  have hW : 0 < i6DerivW w := mul_pos hw0 hw1
  have hH : 0 < i6DerivH w h := mul_pos hHw hhw
  have hZ : 0 < i6DerivH w z := mul_pos hZw hzw
  have hV : 0 < i6DerivV w q := mul_pos hv1 hv2
  unfold i6DerivP i6DerivQ i6DerivPZ i6DerivPH i6DerivZ
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
  rw [log_mul (by positivity) (pow_pos hH 3).ne', log_mul (by positivity) hV.ne',
    log_mul (pow_pos hh0 4).ne' (pow_pos he 2).ne',
    log_mul (by positivity) (div_pos hW hZ).ne',
    log_mul (pow_pos (mul_pos hq0 hq1) 2).ne' (by positivity),
    log_div hW.ne' hZ.ne',
    log_mul hW.ne' (pow_pos hH 3).ne']
  have hb : log (i6DerivH w z) = log (z + w) + log (z + 1 - w) :=
    log_mul hZw.ne' hzw.ne'
  rw [hb]
  simp only [log_pow, Nat.cast_ofNat]
  ring

private theorem i6_integral_q_chart {w h z : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hz : z ∈ Ioo (0 : ℝ) h) :
    (∫ q in Ioo w (1 - w), i6DerivChartKernel w q h z) =
      (1 - 2 * w) / (i6DerivW w * i6DerivH w h) *
        ((i6DerivQClosed w h + i6DerivJ w * i6DerivPH w h) * i6DerivL w z +
          i6DerivJ w * (i6DerivL w z * i6DerivPZ w z + Li₂ (i6DerivZ w z))) := by
  let k := (1 - 2 * w) / (i6DerivW w * i6DerivH w h)
  let L := i6DerivL w z
  let R := (i6DerivPZ w z + i6DerivPH w h) * L + Li₂ (i6DerivZ w z)
  have he (q : ℝ) (hq : q ∈ Ioo w (1 - w)) : i6DerivChartKernel w q h z =
      k * (L * (i6DerivQ w h q / (q * (1 - q))) + R * (1 / (q * (1 - q)))) := by
    unfold i6DerivChartKernel i6DerivDensity i6OuterMoment
    rw [i6_derivP_split hw hq hz]
    unfold k L R
    simp only [div_eq_mul_inv, mul_inv]
    ring
  obtain ⟨hQ, eQ⟩ := i6_integral_share_log hw (hz.1.trans hz.2)
  obtain ⟨hJ, eJ⟩ := i6_integral_share_weight hw
  have e := integral_add (hQ.const_mul L) (hJ.const_mul R)
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]
  rw [e, integral_const_mul, integral_const_mul, eQ, eJ]
  unfold k L R
  ring

private theorem i6_chart_contract_eq_two {w h : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hh : h ∈ Ioi (0 : ℝ)) :
    i6ChartContract (fun p => i6DerivChartKernel (p 2) (p 0) (p 1) (p 3)) w h =
      i6DerivativeTwo w h := by
  change (∫ z in Ioo (0 : ℝ) h, ∫ q in Ioo w (1 - w),
    i6DerivChartKernel w q h z) = _
  let k := (1 - 2 * w) / (i6DerivW w * i6DerivH w h)
  let C := i6DerivQClosed w h + i6DerivJ w * i6DerivPH w h
  let J := i6DerivJ w
  have e (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) := i6_integral_q_chart hw hz
  change 0 < h at hh
  obtain ⟨hL, eL⟩ := i6_integral_zLog hw hh
  obtain ⟨hP, eP⟩ := i6_integral_zProduct hw hh
  obtain ⟨hS, eS⟩ := i6_integral_zDilog hw hh
  have h₁ := integral_add hP hS
  have h₂ := integral_add (hL.const_mul C) ((hP.add hS).const_mul J)
  simp only [Pi.add_apply] at h₁ h₂
  rw [setIntegral_congr_fun measurableSet_Ioo e]
  change ((∫ z in Ioo (0 : ℝ) h, k * (C * i6DerivL w z +
    J * (i6DerivL w z * i6DerivPZ w z + Li₂ (i6DerivZ w z)))) : ℝ) = _
  rw [integral_const_mul, h₂, integral_const_mul, integral_const_mul, h₁, eL, eP, eS]
  rfl

/-- The derivative is the remaining two-dimensional period after both exact fibers. -/
theorem deriv_setEI6F_zero_eq_twoDim :
    deriv setEI6F 0 =
      ((∫ w in Ioo (0 : ℝ) (1 / 2), ∫ h in Ioi (0 : ℝ), i6DerivativeTwo w h : ℝ) : ℂ) := by
  rw [deriv_setEI6F_zero_eq_chart_nested]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hh => i6_chart_contract_eq_two hw hh)

/-- The period is absolutely integrable in the share and in almost every scale fiber. -/
theorem i6_integrable_twoDim :
    IntegrableOn (fun w => ∫ h in Ioi (0 : ℝ), i6DerivativeTwo w h) (Ioo 0 (1 / 2)) ∧
      ∀ᵐ w ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
        IntegrableOn (i6DerivativeTwo w) (Ioi 0) := by
  obtain ⟨ho, hi⟩ := i6_integrable_chart_contract _ integrableOn_i6DerivativeChart
  have hm := ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) (1 / 2)) measurableSet_Ioo
  refine ⟨ho.congr ?_, ?_⟩
  · filter_upwards [hm] with w hw
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hh => i6_chart_contract_eq_two hw hh)
  · filter_upwards [hi, hm] with w hi hw
    exact hi.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ (fun _ hh => i6_chart_contract_eq_two hw hh)))

end QED.ThreeLoopE
