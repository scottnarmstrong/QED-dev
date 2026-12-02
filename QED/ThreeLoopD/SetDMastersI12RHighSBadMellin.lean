/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPt
public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Cov
import QED.ThreeLoopD.SetDMastersI12RHighSMel

/-!
# Set (d), master `I₁₂`: the half-line Mellin contribution

Rescaling the Mellin kernel in `QED/ThreeLoopD/SetDMastersI12RHighSMel.lean`
gives the half-line integral of the main `G₁` term. On the chart `t=x*s`, the
same term supplies the part of `R₁` that cancels on `t < 1`.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Linear rescaling of the Mellin integral and its absolute integral. -/
theorem i12HS_scale_mellin {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3)
    {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * s) 1) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * s) 1) =
      (k : ℂ) ^ (-2 * ε) * i12HSMphi ε ∧
    (∫ s in Ioi (0 : ℝ), ‖(s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * s) 1‖) =
      ‖(k : ℂ) ^ (-2 * ε)‖ *
        (∫ s in Ioi (0 : ℝ), ‖(s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε s 1‖) := by
  let g : ℝ → ℂ := fun s => (s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε s 1
  let f : ℝ → ℂ := fun s => (s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * s) 1
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  obtain ⟨hi, hv⟩ := i12HS_mellin h0 h1
  have hgg : IntegrableOn (fun s => g (s * k)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_right_iff g 0 hk).2 (by simpa only [zero_mul] using hi)
  have he : EqOn f (fun s => (k : ℂ) ^ (1 - 2 * ε) * g (s * k)) (Ioi 0) := by
    intro s hs
    have hs₀ : 0 < s := hs
    dsimp [f, g]
    rw [mul_comm s k, DimReg.cpow_ofReal_mul hk.le hs₀.le]
    have h := cpow_add (1 - 2 * ε) (2 * ε - 1) hk'
    rw [show 1 - 2 * ε + (2 * ε - 1) = 0 by ring, cpow_zero] at h
    linear_combination ((s : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * s) 1) * h
  have hK : (k⁻¹ : ℝ) • (k : ℂ) ^ (1 - 2 * ε) = (k : ℂ) ^ (-2 * ε) := by
    rw [Complex.real_smul, ofReal_inv, show 1 - 2 * ε = -2 * ε + 1 by ring,
      cpow_add _ _ hk', cpow_one]
    field_simp [hk']
  have hv' : (∫ s in Ioi (0 : ℝ), g s) = i12HSMphi ε := hv
  refine ⟨IntegrableOn.congr_fun (hgg.const_mul _) he.symm measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
      integral_comp_mul_right_Ioi g 0 hk, zero_mul, hv', Complex.real_smul]
    rw [Complex.real_smul] at hK
    rw [mul_left_comm, ← mul_assoc, hK]
  · have hen : EqOn (fun s => ‖f s‖)
        (fun s => ‖(k : ℂ) ^ (1 - 2 * ε)‖ * ‖g (s * k)‖) (Ioi 0) := by
      intro s hs
      dsimp only
      rw [show f s = _ from he hs, norm_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hen, integral_const_mul,
      integral_comp_mul_right_Ioi (fun s => ‖g s‖) 0 hk, zero_mul, smul_eq_mul, ← mul_assoc]
    have hKn := congrArg norm hK
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)] at hKn
    rw [mul_comm _ k⁻¹, hKn]

/-- The subtracted term without the weight `(1-t)^{-ε}`, defined also for `t ≥ 1`. -/
@[expose] noncomputable def i12HSR1FullNegative (ε : ℂ) (c t u : ℝ) : ℂ :=
  ((c * t : ℝ) : ℂ) ^ (2 * ε - 1) * ((u * (1 - u) : ℝ) : ℂ) ^ ε *
    i12Phi0 ε (u * t) ((1 - u) * c)

/-- Factoring out the truncation weight in the negative `R₁` term. -/
theorem i12HSR1Negative_eq_full (ε : ℂ) (c t u : ℝ) :
    i12HSR1Negative ε c t u =
      ((1 - t : ℝ) : ℂ) ^ (-ε) * i12HSR1FullNegative ε c t u := by
  unfold i12HSR1Negative i12HSR1FullNegative i12Wt
  ring

/-- The full `G₁` term under the change `t=x*s`, including its Jacobian. -/
theorem i12HS_main_chart (ε : ℂ) {x s u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12SecWt ε x s * i12HSG1 ε x s u =
      (x : ℂ) * i12HSR1FullNegative ε (x * i12H x) (x * s) u := by
  have hh : 0 < i12H x := i12HS_h_pos (hx.2.trans (by norm_num))
  have hY : 0 < (1 - u) * i12H x := mul_pos (sub_pos.mpr hu.2) hh
  have hU : 0 < u * s := mul_pos hu.1 hs
  have hPhi := i12Phi0_mul_mul ε hx.1 hU hY
  rw [show x * (u * s) = u * (x * s) by ring,
    show x * ((1 - u) * i12H x) = (1 - u) * (x * i12H x) by ring] at hPhi
  unfold i12HSR1FullNegative i12SecWt i12HSG1
  rw [hPhi]
  have e : (x : ℂ) * ((x * i12H x * (x * s) : ℝ) : ℂ) ^ (2 * ε - 1) * (x : ℂ) ^ (-3 * ε) =
      (x : ℂ) ^ (ε - 1) * (s : ℂ) ^ (2 * ε - 1) * (i12H x : ℂ) ^ (2 * ε - 1) := by
    have hxE : (x : ℂ) = exp (Real.log x : ℂ) := by rw [← ofReal_exp, Real.exp_log hx.1]
    rw [i12_cpow_lin (mul_pos (mul_pos hx.1 hh) (mul_pos hx.1 hs)), i12_cpow_lin hx.1,
      i12_cpow_lin hx.1, i12_cpow_lin hs, i12_cpow_lin hh, hxE,
      Real.log_mul (mul_ne_zero hx.1.ne' hh.ne') (mul_ne_zero hx.1.ne' hs.ne'),
      Real.log_mul hx.1.ne' hh.ne', Real.log_mul hx.1.ne' hs.ne', ← exp_add, ← exp_add,
      ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  linear_combination (-(((u * (1 - u) : ℝ) : ℂ) ^ ε *
    i12Phi0 ε (u * s) ((1 - u) * i12H x))) * e

/-- The unweighted `t` fibre of the negative contribution on the full half-line. -/
theorem i12HS_full_negative_fibre {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3)
    {c u : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t => i12HSR1FullNegative ε c t u) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), i12HSR1FullNegative ε c t u) =
      (c : ℂ) ^ (ε - 1) * (u : ℂ) ^ (-ε) * i12HSMphi ε ∧
    (∫ t in Ioi (0 : ℝ), ‖i12HSR1FullNegative ε c t u‖) =
      ‖(c : ℂ) ^ (ε - 1) * (u : ℂ) ^ (-ε)‖ *
        (∫ r in Ioi (0 : ℝ), ‖(r : ℂ) ^ (2 * ε - 1) * i12Phi0 ε r 1‖) := by
  let Y := (1 - u) * c
  let k := u / Y
  have hU := sub_pos.mpr hu.2
  have hY : 0 < Y := mul_pos hU hc
  have hk : 0 < k := div_pos hu.1 hY
  obtain ⟨hi, hv, hn⟩ := i12HS_scale_mellin h0 h1 hk
  let C := (c : ℂ) ^ (2 * ε - 1) * ((u * (1 - u) : ℝ) : ℂ) ^ ε * (Y : ℂ) ^ (-3 * ε)
  have he : ∀ t ∈ Ioi (0 : ℝ), i12HSR1FullNegative ε c t u =
      C * ((t : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * t) 1) := by
    intro t ht
    have ht₀ : 0 < t := ht
    have hPhi := i12Phi0_mul_mul ε hY (mul_pos hk ht₀) (by norm_num : (0 : ℝ) < 1)
    have hte : Y * (k * t) = u * t := by dsimp [k]; field_simp [hY.ne']
    rw [hte, mul_one] at hPhi
    unfold i12HSR1FullNegative
    change ((c * t : ℝ) : ℂ) ^ (2 * ε - 1) * ((u * (1 - u) : ℝ) : ℂ) ^ ε *
      i12Phi0 ε (u * t) Y = _
    rw [hPhi, DimReg.cpow_ofReal_mul hc.le ht₀.le]
    dsimp [C]
    ring
  have hC : C * (k : ℂ) ^ (-2 * ε) = (c : ℂ) ^ (ε - 1) * (u : ℂ) ^ (-ε) := by
    dsimp [C]
    rw [i12_cpow_lin hc, i12_cpow_lin (mul_pos hu.1 hU), i12_cpow_lin hY,
      i12_cpow_lin hk, i12_cpow_lin hc, i12_cpow_lin hu.1, ← exp_add, ← exp_add,
      ← exp_add, ← exp_add]
    congr 1
    dsimp [k, Y]
    rw [Real.log_div hu.1.ne' hY.ne', Real.log_mul hu.1.ne' hU.ne',
      Real.log_mul hU.ne' hc.ne']
    push_cast
    ring
  refine ⟨IntegrableOn.congr_fun (hi.const_mul C) (fun t ht => (he t ht).symm)
    measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, hv, ← mul_assoc, hC]
  · have hen : ∀ t ∈ Ioi (0 : ℝ), ‖i12HSR1FullNegative ε c t u‖ =
        ‖C‖ * ‖(t : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (k * t) 1‖ := by
      intro t ht
      rw [he t ht, norm_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hen, integral_const_mul, hn, ← mul_assoc,
      ← norm_mul, hC]

end QED.ThreeLoopD
