/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlBranches
import QED.Polylog.ParamHPLLog
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Absolute bounds before the high-branch rationalization

The electron logarithm is bounded by the square root of its scaled momentum.
The photon bound has a squared logarithm at the threshold and a power
strictly below minus one at infinity.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

theorem i2P2Ul_ell_le_sqrt {q z : ℝ} (hq : 0 < q) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i2P2Ul_ell q z ∧ i2P2Ul_ell q z ≤ 2*sqrt (q/z) := by
  let X := q/z
  have hX : 0 ≤ X := (div_pos hq hz.1).le
  have hn : 0 ≤ q*(1-z)^2/z := by exact div_nonneg (mul_nonneg hq.le (sq_nonneg _)) hz.1.le
  have hzr : (1-z)^2 ≤ 1 := by nlinarith [hz.1,hz.2]
  have hx : q*(1-z)^2/z ≤ X := by
    apply (div_le_div_iff_of_pos_right hz.1).2
    simpa using mul_le_mul_of_nonneg_left hzr hq.le
  unfold i2P2Ul_ell
  refine ⟨log_nonneg (by linarith),?_⟩
  have hr : 0 < 1+sqrt X := by positivity
  have he : 1+X ≤ (1+sqrt X)^2 := by nlinarith [sq_sqrt hX,sqrt_nonneg X]
  calc
    _ ≤ log (1+X) := log_le_log (by linarith) (by linarith)
    _ ≤ log ((1+sqrt X)^2) := log_le_log (by positivity) he
    _ = 2*log (1+sqrt X) := by rw [log_pow]; norm_num
    _ ≤ 2*sqrt X := by linarith [log_le_sub_one_of_pos hr]

theorem i2P2Ul_rhoG_nonneg {ρ : ℝ} (h : 1 < ρ) : 0 ≤ i2P2Ul_rhoG ρ := by
  have hp := one_pos.trans h
  have hi := div_pos one_pos hp
  have hj := (div_lt_one hp).2 h
  exact neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))

/-- Separated majorant in the scaled photon coordinate. -/
@[expose] noncomputable def i2P2Ul_rhoBound (ρ : ℝ) : ℝ :=
  ρ^(-(1/2):ℝ)*(1+log ρ)*(i2P2Ul_rhoG ρ+i2P2Ul_rhoG ρ^2)

theorem i2P2Ul_rhoBound_nonneg {ρ : ℝ} (h : 1 < ρ) : 0 ≤ i2P2Ul_rhoBound ρ := by
  have hG := i2P2Ul_rhoG_nonneg h
  have hl := log_nonneg h.le
  unfold i2P2Ul_rhoBound
  positivity

private theorem i2P2Ul_rho_small {ρ : ℝ} (h : ρ ∈ Ioo (1 : ℝ) 2) :
    i2P2Ul_rhoBound ρ ≤ 2*(2+|log (ρ-1)|)^2 := by
  have hρ := one_pos.trans h.1
  have hd := sub_pos.mpr h.1
  have hG := i2P2Ul_rhoG_nonneg h.1
  have hL : log ρ ≤ 1 := by linarith [log_le_sub_one_of_pos hρ,h.2]
  have hG' : i2P2Ul_rhoG ρ ≤ 1+|log (ρ-1)| := by
    unfold i2P2Ul_rhoG
    rw [show 1-1/ρ = (ρ-1)/ρ by rw [sub_div, div_self hρ.ne'], log_div hd.ne' hρ.ne']
    linarith [neg_abs_le (log (ρ-1))]
  have hP := pow_le_pow_left₀ hG hG' 2
  have hA := rpow_le_one_of_one_le_of_nonpos h.1.le (by norm_num : (-(1/2):ℝ) ≤ 0)
  have he : ρ^(-(1/2):ℝ)*(1+log ρ) ≤ 2 :=
    (mul_le_of_le_one_left (by linarith [log_nonneg h.1.le]) hA).trans (by linarith)
  unfold i2P2Ul_rhoBound
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  nlinarith [abs_nonneg (log (ρ-1))]

private theorem i2P2Ul_rho_large {ρ : ℝ} (h : ρ ∈ Ioi (2 : ℝ)) :
    i2P2Ul_rhoBound ρ ≤ 20 * ρ^(-(5/4):ℝ) := by
  have hρ : 0 < ρ := by linarith [h.out]
  have h₁ : 1 < ρ := by linarith [h.out]
  have hd := sub_pos.mpr h₁
  have hP : 0 < 1-1/ρ := by rw [sub_pos, div_lt_one hρ]; exact h₁
  have hG := i2P2Ul_rhoG_nonneg h₁
  have hG' : i2P2Ul_rhoG ρ ≤ 2/ρ := by
    have e : (1-1/ρ)⁻¹-1 = 1/(ρ-1) := by field_simp [hd.ne',hρ.ne']; ring
    have hlog := neg_le_neg (one_sub_inv_le_log_of_pos hP)
    rw [neg_sub, e] at hlog
    exact hlog.trans ((div_le_div_iff₀ hd hρ).2 (by linarith [h.out]))
  have hG1 := hG'.trans ((div_le_one hρ).2 h.out.le)
  have hGG : i2P2Ul_rhoG ρ+i2P2Ul_rhoG ρ^2 ≤ 4/ρ := by
    have hQ := mul_le_of_le_one_right hG hG1
    rw [pow_two, show 4/ρ = 2/ρ+2/ρ by ring]
    exact add_le_add hG' (hQ.trans hG')
  have hL := log_le_rpow_div hρ.le (show (0:ℝ) < 1/4 by norm_num)
  have hP' : 1 ≤ ρ^(1/4:ℝ) := one_le_rpow h₁.le (by norm_num)
  have hL' : 1+log ρ ≤ 5*ρ^(1/4:ℝ) := by linarith
  have hh : 0 ≤ 1+log ρ := by linarith [log_nonneg h₁.le]
  unfold i2P2Ul_rhoBound
  calc
    _ ≤ ρ^(-(1/2):ℝ)*(5*ρ^(1/4:ℝ))*(4/ρ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL' (by positivity)) hGG (by positivity)
        (by positivity)
    _ = _ := by
      rw [show ρ^(-(1/2):ℝ)*(5*ρ^(1/4:ℝ))*(4/ρ) =
        20*(ρ^(-(1/2):ℝ)*ρ^(1/4:ℝ)*ρ⁻¹) by ring]
      rw [← rpow_neg_one, ← rpow_add hρ, ← rpow_add hρ]
      norm_num

theorem integrableOn_i2P2Ul_rhoBound : IntegrableOn i2P2Ul_rhoBound (Ioi 1) := by
  have hm : Measurable i2P2Ul_rhoBound := by unfold i2P2Ul_rhoBound i2P2Ul_rhoG; fun_prop
  have hi : IntegrableOn (fun s : ℝ => i2P2Ul_rhoBound (s+1)) (Ioo 0 1) := by
    refine QED.Polylog.ParamHPL.integrableOn_Ioo_of_abs_le_logs
      (C := 2) (D := 2) (by norm_num) (by norm_num) 2
      (hm.comp (measurable_id.add_const 1)).aestronglyMeasurable ?_
    intro s hs
    have hz : s+1 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [abs_of_nonneg (i2P2Ul_rhoBound_nonneg hz.1)]
    have hb := i2P2Ul_rho_small hz
    rw [add_sub_cancel_right] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg _)) 2)
      (by norm_num))
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have hi'' := hi'.comp_sub_right 1
  have hA : IntegrableOn i2P2Ul_rhoBound (Ioo 1 2) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)).1
    simpa [sub_eq_add_neg, add_assoc, one_add_one_eq_two] using hi''
  have hB : IntegrableOn i2P2Ul_rhoBound (Ioi 2) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5/4):ℝ) < -1)
      (show (0:ℝ) < 2 by norm_num)).const_mul 20).mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun ρ hρ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (i2P2Ul_rhoBound_nonneg (by linarith [hρ.out]))]
    exact i2P2Ul_rho_large hρ
  have hC : IntegrableOn i2P2Ul_rhoBound (Ioc 1 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hA)
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  exact hC.union hB

end QED.ThreeLoopD
