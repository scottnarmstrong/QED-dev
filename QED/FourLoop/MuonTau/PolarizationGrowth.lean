module

public import QED.TotalProof.LeptonNumRho
public import QED.FourLoop.LoopA.Spectral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A sublinear bound for the two-loop polarization -/

@[expose] public section

open Real Set MeasureTheory QED.ThreeLoop QED.TotalProof.LeptonInt

namespace QED.FourLoop.MuonTau

private theorem density_bound {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    2 * v * ksRhoFour v ≤ 96 * (1 - v) ^ (-(1 / 8) : ℝ) := by
  have hv0 := hv.1
  have hv1 := hv.2
  have ht : 0 < 1 - v := by linarith
  have hρ := QED.Chain.abs_ksRho_le hv
  rw [← show ksRhoFour v = QED.Chain.ksRho v from rfl, abs_of_nonneg (ksRhoFour_nonneg hv0 hv1)] at hρ
  have hlog := Real.one_sub_inv_le_log_of_pos hv0
  have hlog' : -v * log v ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hlog hv0.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hv0.ne'] at h
    linarith
  have ht1 : 1 - v ≤ 1 := by linarith
  have hpow : 1 ≤ (1 - v) ^ (-(1 / 8) : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (show (-(1/8) : ℝ) ≤ 0 by norm_num)
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-(1/8)))
  rw [Real.log_rpow ht] at hl
  have hlogt : -log (1 - v) ≤ 8 * (1 - v) ^ (-(1 / 8) : ℝ) := by linarith
  have hlogt' : 0 ≤ -log (1 - v) := neg_nonneg.mpr (log_nonpos ht.le ht1)
  calc 2 * v * ksRhoFour v ≤ 2 * v * (22 - 2 * log v - 3 * log (1-v)) :=
        mul_le_mul_of_nonneg_left hρ (by positivity)
    _ ≤ 44 + 4 + 6 * (-log (1-v)) := by
      nlinarith [mul_le_mul_of_nonneg_right hv1.le hlogt']
    _ ≤ _ := by linarith

private theorem quarter_bound_point {u v : ℝ} (hu : 0 < u) (hv : v ∈ Ioo (0 : ℝ) 1) :
    2 * v / (1 - v ^ 2) * ksRhoFour v * (u / (u + 4 / (1 - v ^ 2))) ≤
      96 * u ^ (1 / 4 : ℝ) * (1 - v) ^ (-(7 / 8) : ℝ) := by
  have hv0 := hv.1
  have hv1 := hv.2
  have hq : 0 < 1-v^2 := by nlinarith
  have ht : 0 < 1-v := by linarith
  have hρ := ksRhoFour_nonneg hv0 hv1
  have hmass : 0 < 4/(1-v^2) := by positivity
  have h := QED.FourLoop.LoopA.massPhoton_le_rpow (T := 4/(1-v^2)) (s := u) (a := 1/4)
    hmass hu (by norm_num) (by norm_num)
  unfold QED.FourLoop.LoopA.massPhoton at h
  have hf : (4 / (1 - v ^ 2)) ^ (-(1 / 4) : ℝ) / (1 - v ^ 2) ≤ (1 - v) ^ (-(3 / 4) : ℝ) := by
    rw [Real.div_rpow (by norm_num) hq.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_neg hq.le, div_inv_eq_mul]
    have hfour : (4 : ℝ) ^ (1 / 4 : ℝ) ≥ 1 := Real.one_le_rpow (by norm_num) (by norm_num)
    have h1 : ((4 : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 hfour
    calc _ = ((4 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (1-v^2) ^ (-(3/4) : ℝ) := by
           rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one (1-v^2), ← Real.rpow_add hq]
           norm_num
      _ ≤ (1-v^2) ^ (-(3/4) : ℝ) := mul_le_of_le_one_left (by positivity) h1
      _ ≤ (1-v) ^ (-(3/4) : ℝ) := Real.rpow_le_rpow_of_nonpos ht (by nlinarith) (by norm_num)
  calc 2 * v / (1 - v^2) * ksRhoFour v * (u / (u + 4 / (1 - v^2)))
      = (2*v*ksRhoFour v) * (u / (u + 4/(1-v^2))) / (1-v^2) := by ring
    _ ≤ (2*v*ksRhoFour v) * ((4/(1-v^2)) ^ (-(1/4) : ℝ) * u ^ (1/4 : ℝ)) / (1-v^2) := by gcongr
    _ = (2*v*ksRhoFour v) * u ^ (1/4 : ℝ) * ((4/(1-v^2)) ^ (-(1/4) : ℝ) / (1-v^2)) := by ring
    _ ≤ (96 * (1-v) ^ (-(1/8) : ℝ)) * u ^ (1/4 : ℝ) * (1-v) ^ (-(3/4) : ℝ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (density_bound hv) (by positivity)) hf
        (by positivity) (by positivity)
    _ = _ := by
      rw [show -(7/8 : ℝ) = (-(1/8) : ℝ) + (-(3/4) : ℝ) by norm_num, Real.rpow_add ht]
      ring

/-- The exact two-loop polarization grows at most as the fourth root of its argument. -/
theorem piHatFour_le_quarter {u : ℝ} (hu : 0 ≤ u) : piHatFour u ≤ 768 * u ^ (1/4 : ℝ) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [piHatFour_zero, Real.zero_rpow (by norm_num)]
    norm_num
  have hi : IntervalIntegrable (fun v : ℝ => (1-v) ^ (-(7/8) : ℝ)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(7/8)) (by norm_num)).comp_sub_left 1
    simpa using h.symm
  have hv : ∫ v in (0 : ℝ)..1, (1-v) ^ (-(7/8) : ℝ) = 8 := by
    rw [intervalIntegral.integral_comp_sub_left (fun v => v ^ (-(7/8) : ℝ)) 1]
    norm_num [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(7/8)))]
  unfold piHatFour
  refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (QED.Chain.intervalIntegrable_piHat4_integrand hu.le) (hi.const_mul (96*u^(1/4:ℝ)))
    fun v hv => quarter_bound_point hu hv).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, hv]
  ring

/-- The first moment gives a convenient linear bound with a numerical constant. -/
theorem piHatFour_le_linear {u : ℝ} (hu : 0 ≤ u) : piHatFour u ≤ u := by
  obtain ⟨hi, hv⟩ := QED.TotalProof.VPNum.integral_rho_moment
  unfold piHatFour
  calc
    _ ≤ ∫ v in (0 : ℝ)..1, u * (v / 2 * QED.Chain.ksRho v) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (QED.Chain.intervalIntegrable_piHat4_integrand hu) (hi.const_mul u) fun v hv => ?_
      have hv' : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      have hρ := ksRhoFour_nonneg hv.1 hv.2
      have hD : 0 < u + 4 / (1 - v^2) := by positivity
      have e : 2 * v / (1-v^2) * ksRhoFour v * (u / (u+4/(1-v^2))) =
          (2*v*u)/(4+u*(1-v^2))*ksRhoFour v := by field_simp; ring
      rw [e, show QED.Chain.ksRho v = ksRhoFour v from rfl]
      rw [← mul_assoc u (v / 2)]
      refine mul_le_mul_of_nonneg_right ?_ hρ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hu hv'.le) (mul_nonneg hu hv.1.le)]
    _ = u * (41 / 162) := by rw [intervalIntegral.integral_const_mul, hv]
    _ ≤ _ := by linarith

end QED.FourLoop.MuonTau
end
