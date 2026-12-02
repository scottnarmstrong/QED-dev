/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3LogDifferential

/-!
# Normalized affine endpoint differences for the electron integral

Scaling the two positive affine factors separates the log of the intercept
from the part whose differential is controlled by the normalized slopes.
-/

public section

open Real QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The endpoint form of the affine quotient, scaled to unit intercepts. -/
theorem i3ePhotonQuotient_mul_slope {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : d ≠ 0) (hq : 0 < c + d) :
    d * i3ePhotonQuotient a b c d =
      log a * log (1 + d / c) + i3eNormalizedEndpoint (d / c) (b / a) := by
  let m := (b / a) / (d / c)
  let n := 1 - m
  let q := 1 + d / c
  let M := b / d
  let N := a - M * c
  have hm : M * c = a * m := by
    unfold M m
    field_simp [ha.ne', hc.ne', hd]
  have hn : N = a * n := by
    unfold N n
    rw [hm]
    ring
  have hqeq : c + d = c * q := by
    unfold q
    field_simp [hc.ne']
  have hq₀ : 0 < q := pos_of_mul_pos_right (hqeq ▸ hq) hc.le
  unfold i3ePhotonQuotient
  rw [ite_eq_right ha.ne', mul_div_cancel₀ _ hd]
  change i3eLogAffinePrimitive M N (c + d) - i3eLogAffinePrimitive M N c =
    log a * log q + i3eEndpointCore m q
  rw [hqeq]
  have hv : log (c * q) = log c + log q := log_mul hc.ne' hq₀.ne'
  by_cases hn_pos : 0 < n
  · have hN_pos : 0 < N := hn.symm ▸ mul_pos ha hn_pos
    have hl : log N = log a + log n := by rw [hn, log_mul ha.ne' hn_pos.ne']
    have harg₀ : -M * c / N = -m / n := by
      rw [neg_mul, hm, hn]
      field_simp [ha.ne', hn_pos.ne']
    have harg₁ : -M * (c * q) / N = -m * q / n := by
      rw [← mul_assoc, neg_mul M c, hm, hn]
      field_simp [ha.ne', hn_pos.ne']
    simp only [i3eLogAffinePrimitive, ite_eq_left hN_pos, i3eEndpointCore,
      ite_eq_left (show 0 < 1 - m from hn_pos)]
    change log N * log (c * q) - dilogI (-M * (c * q) / N) -
      (log N * log c - dilogI (-M * c / N)) =
      log a * log q + (log n * log q - dilogI (-m * q / n) + dilogI (-m / n))
    rw [harg₀, harg₁, hl, hv]
    ring
  · have hN_nonpos : ¬ 0 < N := by
      rw [hn]
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hn_pos))
    have hm_pos : 0 < m := by unfold n at hn_pos; linarith [le_of_not_gt hn_pos]
    have hM_pos : 0 < M := pos_of_mul_pos_left (hm.symm ▸ mul_pos ha hm_pos) hc.le
    have hl : log M = log a + log m - log c := by
      have hh := congrArg log hm
      rw [log_mul hM_pos.ne' hc.ne', log_mul ha.ne' hm_pos.ne'] at hh
      linarith
    have harg₀ : -N / (M * c) = -n / m := by
      rw [hm, hn]
      field_simp [ha.ne', hm_pos.ne']
    have harg₁ : -N / (M * (c * q)) = -n / (m * q) := by
      rw [← mul_assoc, hm, hn]
      field_simp [ha.ne', hm_pos.ne', hq₀.ne']
    simp only [i3eLogAffinePrimitive, ite_eq_right hN_nonpos, i3eEndpointCore,
      ite_eq_right (show ¬ 0 < 1 - m from hn_pos)]
    change log M * log (c * q) + log (c * q) ^ 2 / 2 + dilogI (-N / (M * (c * q))) -
      (log M * log c + log c ^ 2 / 2 + dilogI (-N / (M * c))) =
      log a * log q + (log m * log q + log q ^ 2 / 2 + dilogI (-n / (m * q)) - dilogI (-n / m))
    rw [harg₀, harg₁, hl, hv]
    ring

/-- The endpoint with a zero intercept and unit slope. -/
theorem i3ePhotonQuotient_mul_slope_log_r {c d : ℝ} (hd : d ≠ 0) :
    d * i3ePhotonQuotient 0 1 c d = dilogI (-d / c) := by
  simp only [i3ePhotonQuotient, ite_true, log_one, zero_mul, zero_add, mul_div_cancel₀ _ hd]

/-- At equal normalized slopes the endpoint function is a log square. -/
theorem i3eNormalizedEndpoint_same {s : ℝ} (hs : s ≠ 0) :
    i3eNormalizedEndpoint s s = log (1 + s) ^ 2 / 2 := by
  simp only [i3eNormalizedEndpoint, div_self hs, i3eEndpointCore, sub_self, lt_irrefl,
    ite_false, log_one, zero_mul, zero_add, neg_zero, zero_div, dilogI_zero, sub_zero, add_zero]

/-- The normalized endpoint difference, including the intercept term. -/
@[expose] noncomputable def i3eNormalizedMoment (a s t : ℝ) : ℝ :=
  log a * log (1 + s) + i3eNormalizedEndpoint s t

/-- Derivative of the affine endpoint difference off the diagonal. -/
theorem hasDerivAt_i3eNormalizedMoment {a s t : ℝ → ℝ} {da ds dt x : ℝ}
    (ha : HasDerivAt a da x) (hs : HasDerivAt s ds x) (ht : HasDerivAt t dt x)
    (ha₀ : 0 < a x) (hs₀ : s x ≠ 0) (ht₀ : t x ≠ 0) (hst : t x ≠ s x)
    (hp : 0 < 1 + t x) (hq : 0 < 1 + s x) :
    HasDerivAt (fun y => i3eNormalizedMoment (a y) (s y) (t y))
      (log (1 + s x) * (da / a x + (dt - ds) / (t x - s x) - ds / s x) +
        log (1 + t x) * (ds / (1 + s x) + dt / t x - (dt - ds) / (t x - s x)) +
        log (a x) * (ds / (1 + s x))) x := by
  have hh := hasDerivAt_i3eNormalizedEndpoint hs ht hs₀ ht₀ hst hp hq
  refine (((ha.log ha₀.ne').mul ((hs.const_add 1).log hq.ne')).add hh).congr_deriv ?_
  ring

/-- Derivative of the diagonal normalized moments. -/
theorem hasDerivAt_i3eNormalizedMoment_same {a s : ℝ → ℝ} {da ds x : ℝ}
    (ha : HasDerivAt a da x) (hs : HasDerivAt s ds x) (ha₀ : 0 < a x)
    (hs₀ : s x ≠ 0) (hq : 0 < 1 + s x) :
    HasDerivAt (fun y => i3eNormalizedMoment (a y) (s y) (s y))
      ((da / a x) * log (1 + s x) +
        (log (a x) + log (1 + s x)) * (ds / (1 + s x))) x := by
  have hL := (hs.const_add 1).log hq.ne'
  have hh := ((ha.log ha₀.ne').mul hL).add ((hL.pow 2).div_const 2)
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hs.continuousAt.eventually_ne hs₀] with y hy
    simp only [i3eNormalizedMoment, i3eNormalizedEndpoint_same hy, Pi.mul_apply, Pi.add_apply,
      Pi.pow_apply]
  · simp only [Nat.reduceSub, pow_one]
    ring

/-- Derivative of the normalized moment with log r in the numerator. -/
theorem hasDerivAt_i3eNormalizedMoment_log_r {s : ℝ → ℝ} {ds x : ℝ}
    (hs : HasDerivAt s ds x) (hs₀ : s x ≠ 0) (hq : 0 < 1 + s x) :
    HasDerivAt (fun y => dilogI (-s y)) (-log (1 + s x) * (ds / s x)) x := by
  have hh := (hasDerivAt_dilogI_of_ne (show -s x < 1 by linarith)
    (neg_ne_zero.mpr hs₀)).comp x hs.neg
  refine hh.congr_deriv ?_
  simp only [sub_neg_eq_add]
  field_simp [hs₀]

end QED.ThreeLoopE
