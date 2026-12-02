/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3FValE3
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithm-over-affine kernel for the second photon integral

Factoring the positive affine numerator inside the logarithm gives a real
dilogarithm primitive. The branches cover either sign of its intercept.
-/

public section

open Real Set Filter Topology MeasureTheory QED.TwoLoop.UnitXClose QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- Primitive of log(m q + n)/q for q > 0 and m q + n > 0. -/
@[expose] noncomputable def i3eLogAffinePrimitive (m n q : ℝ) : ℝ :=
  if 0 < n then log n * log q - dilogI (-m * q / n)
  else log m * log q + log q ^ 2 / 2 + dilogI (-n / (m * q))

private theorem hasDerivAt_i3eLogAffinePrimitive {m n q : ℝ}
    (hq : 0 < q) (hp : 0 < m * q + n) :
    HasDerivAt (i3eLogAffinePrimitive m n) (log (m * q + n) / q) q := by
  have hL := (hasDerivAt_id q).log hq.ne'
  unfold i3eLogAffinePrimitive
  by_cases hn : 0 < n
  · simp only [ite_eq_left hn]
    let z := -m * q / n
    have hz : 1 - z = (m * q + n) / n := by
      unfold z
      field_simp [hn.ne']
      ring
    have hz1 : z < 1 := sub_pos.mp (hz ▸ div_pos hp hn)
    have hZ : HasDerivAt (fun q => -m * q / n) (-m / n) q := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id q).const_mul (-m)).div_const n
    have hD := i3E_hasDerivAt_dilogI_comp hZ hz1
    refine ((hL.const_mul (log n)).sub hD).congr_deriv ?_
    have hrel : m * q + n = n * (1 - z) := by
      rw [hz, mul_div_cancel₀ _ hn.ne']
    by_cases hm : m = 0
    · simp [hm, div_eq_mul_inv]
    have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm) hq.ne') hn.ne'
    change log n * (1 / q) - (-dilogKer z * (-m / n)) = _
    rw [dilogKer, ite_eq_right hz0, hrel, log_mul hn.ne' (sub_pos.mpr hz1).ne']
    dsimp only [z]
    field_simp [hm, hn.ne', hq.ne']
    ring
  · simp only [ite_eq_right hn]
    have hm : 0 < m := pos_of_mul_pos_left (by linarith [le_of_not_gt hn]) hq.le
    let z := -n / (m * q)
    have hz : 1 - z = (m * q + n) / (m * q) := by
      unfold z
      field_simp [hm.ne', hq.ne']
      ring
    have hz1 : z < 1 := sub_pos.mp (hz ▸ div_pos hp (mul_pos hm hq))
    have hZ : HasDerivAt (fun q => -n / (m * q)) (-(z / q)) q := by
      have hh := (hasDerivAt_const q (-n)).div
        ((hasDerivAt_id q).const_mul m) (mul_pos hm hq).ne'
      refine hh.congr_deriv ?_
      unfold z
      simp only [id_eq, mul_one, zero_mul, zero_sub]
      field_simp [hm.ne', hq.ne']
    have hD := i3E_hasDerivAt_dilogI_comp hZ hz1
    refine (((hL.const_mul (log m)).add ((hL.pow 2).div_const 2)).add hD).congr_deriv ?_
    by_cases hn0 : n = 0
    · simp only [z, id_eq, hn0, neg_zero, zero_div, mul_zero, add_zero, pow_one, Nat.reduceSub,
        Nat.cast_ofNat, log_mul hm.ne' hq.ne']
      ring
    have hz0 : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn0) (mul_ne_zero hm.ne' hq.ne')
    have hrel : m * q + n = m * q * (1 - z) := by
      rw [hz, mul_div_cancel₀ _ (mul_pos hm hq).ne']
    change log m * (1 / q) + (2 * log q ^ (2 - 1 : ℕ) * (1 / q)) / 2 +
      (-dilogKer z * -(z / q)) = _
    rw [dilogKer, ite_eq_right hz0, hrel, log_mul (mul_pos hm hq).ne' (sub_pos.mpr hz1).ne',
      log_mul hm.ne' hq.ne']
    norm_num only [Nat.reduceSub, pow_one]
    field_simp [hz0, hq.ne']

/-- Endpoint evaluation of a logarithm divided by a positive nonconstant affine factor. -/
theorem integral_i3e_log_affine {a b c d : ℝ} (hd : d ≠ 0)
    (hp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < a + b * r)
    (hq : ∀ r ∈ Icc (0 : ℝ) 1, 0 < c + d * r) :
    ∫ r in Ioo (0 : ℝ) 1, log (a + b * r) / (c + d * r) =
      (i3eLogAffinePrimitive (b / d) (a - (b / d) * c) (c + d) -
        i3eLogAffinePrimitive (b / d) (a - (b / d) * c) c) / d := by
  let m := b / d
  let n := a - m * c
  let Q := fun r => c + d * r
  let H := fun r => i3eLogAffinePrimitive m n (Q r) / d
  have hQ (r : ℝ) : HasDerivAt Q d r := by
    simpa only [Q, id_eq, mul_one] using ((hasDerivAt_id r).const_mul d).const_add c
  have hP (r : ℝ) : m * Q r + n = a + b * r := by
    unfold n m Q
    field_simp [hd]
    ring
  have hH (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt H (log (a + b * r) / (c + d * r)) r := by
    have h := (hasDerivAt_i3eLogAffinePrimitive (hq r hr) (hP r ▸ hp r hr)).comp r (hQ r)
    refine (h.div_const d).congr_deriv ?_
    rw [hP, mul_div_cancel_right₀ _ hd]
  have hcon : ContinuousOn (fun r => log (a + b * r) / (c + d * r)) (Icc (0 : ℝ) 1) := by
    have cp : Continuous (fun r => a + b * r) := by fun_prop
    have cq : Continuous (fun r => c + d * r) := by fun_prop
    exact (cp.continuousOn.log (fun r hr => (hp r hr).ne')).div cq.continuousOn
      (fun r hr => (hq r hr).ne')
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun r hr => (hH r hr).continuousAt.continuousWithinAt)
    (fun r hr => hH r ⟨hr.1.le, hr.2.le⟩) (hcon.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hf
  simpa only [H, Q, mul_one, mul_zero, add_zero, sub_div] using hf

/-- The kernel with the logarithm singular at the lower endpoint. -/
theorem integral_i3e_log_div_affine {c d : ℝ} (hd : d ≠ 0)
    (hq : ∀ r ∈ Icc (0 : ℝ) 1, 0 < c + d * r) :
    ∫ r in Ioo (0 : ℝ) 1, log r / (c + d * r) = dilogI (-d / c) / d := by
  have hc : 0 < c := by simpa only [mul_zero, add_zero] using hq 0 (by norm_num)
  let k := d / c
  have hk : k ≠ 0 := div_ne_zero hd hc.ne'
  let Q := fun r => 1 + k * r
  let G := fun r => log (Q r) * log r + dilogI (-k * r)
  have he (r : ℝ) : c * Q r = c + d * r := by
    unfold Q k
    field_simp [hc.ne']
  have hp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < Q r := by
    exact pos_of_mul_pos_right (he r ▸ hq r hr) hc.le
  have hQ (r : ℝ) : HasDerivAt Q k r := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id r).const_mul k).const_add 1
  have hDer (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt G (d * (log r / (c + d * r))) r := by
    have pr := hp r ⟨hr.1.le, hr.2.le⟩
    have hz : -k * r < 1 := by unfold Q at pr; linarith
    have hz0 : -k * r ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hk) hr.1.ne'
    have hZ : HasDerivAt (fun r => -k * r) (-k) r := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul (-k)
    have hD := (hasDerivAt_dilogI_of_ne hz hz0).comp r hZ
    have hL := ((hQ r).log pr.ne').mul ((hasDerivAt_id r).log hr.1.ne')
    refine (hL.add hD).congr_deriv ?_
    have hLQ : 1 - -k * r = Q r := by unfold Q; ring
    simp only [id_eq, hLQ]
    rw [← he r]
    field_simp [pr.ne', hc.ne', hk, hr.1.ne']
    unfold k
    field_simp [hc.ne']
    ring
  have cPart : ContinuousOn (fun r => log (Q r) * log r) (Icc (0 : ℝ) 1) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst r
      have hdL := (hQ 0).log (by simp [Q])
      have hSlope : Tendsto (fun r => log (Q r) / r) (𝓝[≠] (0 : ℝ)) (𝓝 (k / Q 0)) := by
        simpa [slope_def_field, Q, div_eq_mul_inv, mul_comm] using hdL.tendsto_slope_zero
      have hML := continuous_mul_log.continuousAt (x := (0 : ℝ))
      have ht := (hSlope.mul (hML.tendsto.mono_left nhdsWithin_le_nhds))
      have hLim : Tendsto (fun r => log (Q r) * log r) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simp only [zero_mul, mul_zero] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr'
        have hne : r ≠ 0 := hr'
        field_simp [hne]
      apply ContinuousAt.continuousWithinAt
      rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
      exact ⟨by simpa only [log_zero, mul_zero] using hLim, tendsto_pure_nhds _ _⟩
    · exact (((hQ r).continuousAt.log (hp r hr).ne').mul
        (continuousAt_log h.ne')).continuousWithinAt
  have cG : ContinuousOn G (Icc (0 : ℝ) 1) := by
    refine cPart.add ?_
    intro r hr
    have pr := hp r hr
    have hz : -k * r < 1 := by unfold Q at pr; linarith
    have hcZ : Continuous (fun r => -k * r) := by fun_prop
    exact ((hasDerivAt_dilogI hz).continuousAt.comp hcZ.continuousAt).continuousWithinAt
  have hI : IntervalIntegrable (fun r => log r / (c + d * r)) volume 0 1 := by
    have hInv : ContinuousOn (fun r => (c + d * r)⁻¹) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      have hct : Continuous (fun r => c + d * r) := by fun_prop
      exact hct.continuousOn.inv₀ (fun r hr => (hq r hr).ne')
    simpa only [div_eq_mul_inv] using intervalIntegral.intervalIntegrable_log'.mul_continuousOn hInv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one cG hDer (hI.const_mul d)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hftc
  simp only [G, log_one, mul_zero, zero_add, log_zero, mul_one, dilogI_zero, add_zero,
    sub_zero] at hftc
  apply (eq_div_iff hd).mpr
  rw [mul_comm, hftc, neg_div]

end QED.ThreeLoopE
