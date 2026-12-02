/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2K
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (d), master `I₁₂`: differentiation of the logarithmic moments of `K₂`

In the variable `x = 1 / ξ`, the logarithm in
`QED/ThreeLoopD/SetDMastersI12RHighSParK2K.lean` is
`λ = log (1 - x²σ²) - log (1 - x²)`. Its derivative in `x` contains a factor
`1 - σ²`, canceling the denominator of the logarithmic moments before integration.
-/

public section

open Real Set MeasureTheory

namespace QED.ThreeLoopD

open QED.Polylog.ParamHPL

/-- The subtracted logarithm in reciprocal coordinates. -/
@[expose] noncomputable def i12HSQK2Log (x σ : ℝ) : ℝ :=
  log (1 - x ^ 2 * σ ^ 2) - log (1 - x ^ 2)

/-- The three logarithmic moments needed for the weight-three part of `K₂`. -/
@[expose] noncomputable def i12HSQK2Moment (x a b c : ℝ) : ℝ :=
  ∫ σ in Ioo (0 : ℝ) 1, i12HSQK2Log x σ *
    (a + b * log (1 - σ ^ 2) + c * i12HSQK2Log x σ) / (1 - σ ^ 2)

/-- Parameter derivative of the moment integrand after cancellation. -/
@[expose] noncomputable def i12HSQK2MomentD (x σ a b c : ℝ) : ℝ :=
  (2 * x / ((1 - x ^ 2) * (1 - x ^ 2 * σ ^ 2))) *
    (a + b * log (1 - σ ^ 2) + 2 * c * i12HSQK2Log x σ)

theorem i12HSQK2Log_inv {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    i12HSQK2Log ξ⁻¹ σ = i12HSQK2lam ξ σ := by
  have hn : ξ ≠ 0 := by linarith
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have e₁ : 1 - ξ⁻¹ ^ 2 * σ ^ 2 = (ξ ^ 2 - σ ^ 2) / ξ ^ 2 := by
    field_simp
  have e₂ : 1 - ξ⁻¹ ^ 2 = (ξ ^ 2 - 1) / ξ ^ 2 := by
    field_simp
  rw [i12HSQK2Log, i12HSQK2lam, e₁, e₂, log_div hu.ne' (pow_ne_zero _ hn),
    log_div hq.ne' (pow_ne_zero _ hn)]
  ring

private theorem i12HSQK2Log_bounds {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i12HSQK2Log x σ ∧ i12HSQK2Log x σ ≤ x ^ 2 * (1 - σ ^ 2) / (1 - x ^ 2) := by
  have hq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ht : 0 ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hu := i12HSQK_one_sub_sq_pos hx (Ioo_subset_Icc_self hσ)
  have he : (1 - x ^ 2 * σ ^ 2) / (1 - x ^ 2) =
      1 + x ^ 2 * (1 - σ ^ 2) / (1 - x ^ 2) := by
    field_simp
    ring
  have hz : 0 ≤ x ^ 2 * (1 - σ ^ 2) / (1 - x ^ 2) := by positivity
  rw [i12HSQK2Log, ← log_div hu.ne' hq.ne', he]
  exact ⟨log_nonneg (by linarith), (log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)⟩

private theorem i12HSQK2_log_bound {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    |log (1 - σ ^ 2)| ≤ |log (1 - σ)| := by
  have h₁ : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hle : 1 - σ ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have ht : 1 - σ ^ 2 ≤ 1 := by nlinarith
  rw [abs_of_nonpos (log_nonpos h₁.le (by linarith [hσ.1])),
    abs_of_nonpos (log_nonpos (h₁.le.trans hle) ht)]
  exact neg_le_neg (log_le_log h₁ hle)

private theorem abs_i12HSQK2_linear_le {L σ a b c : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) {M : ℝ} (hL : |L| ≤ M) :
    |a + b * log (1 - σ ^ 2) + c * L| ≤
      (|a| + |b| + |c| * M) * (1 + |log σ| + |log (1 - σ)|) := by
  have hM : 0 ≤ M := (abs_nonneg L).trans hL
  have h₀ : 0 ≤ |a| + |c| * M := by positivity
  have h₁ : 1 ≤ 1 + |log σ| + |log (1 - σ)| := by
    linarith [abs_nonneg (log σ), abs_nonneg (log (1 - σ))]
  have h₂ : |log (1 - σ ^ 2)| ≤ 1 + |log σ| + |log (1 - σ)| :=
    (i12HSQK2_log_bound hσ).trans (by linarith [abs_nonneg (log σ)])
  have h₃ := mul_le_mul_of_nonneg_left hL (abs_nonneg c)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)
  calc
    _ ≤ |a| + |b| * |log (1 - σ ^ 2)| + |c| * |L| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      apply add_le_add_left
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ _ := by
      have hh := le_mul_of_one_le_right h₀ h₁
      rw [add_mul] at hh
      linarith only [hh, h₃, h₄]

private theorem i12HSQK2Log_le_of_le {x σ d : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hxd : x ≤ d) (hd : d < 1) :
    i12HSQK2Log x σ / (1 - σ ^ 2) ≤ d ^ 2 / (1 - d ^ 2) ∧
      |i12HSQK2Log x σ| ≤ d ^ 2 / (1 - d ^ 2) := by
  have hq : 0 < 1 - d ^ 2 := by nlinarith [hx.1]
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have ht₁ : 1 - σ ^ 2 ≤ 1 := by nlinarith
  have ⟨hl, hlu⟩ := i12HSQK2Log_bounds hx hσ
  have hh : x ^ 2 / (1 - x ^ 2) ≤ d ^ 2 / (1 - d ^ 2) := by
    rw [div_le_div_iff₀ (by nlinarith [hx.1, hx.2]) hq]
    nlinarith [hx.1]
  have hdiv : i12HSQK2Log x σ / (1 - σ ^ 2) ≤ d ^ 2 / (1 - d ^ 2) := by
    rw [div_le_iff₀ ht, div_mul_eq_mul_div]
    refine hlu.trans ?_
    rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hh ht.le
  refine ⟨hdiv, ?_⟩
  rw [abs_of_nonneg hl]
  refine le_trans ((le_div_iff₀ ht).2 ?_) hdiv
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₁ hl

private theorem hasDerivAt_i12HSQK2Log {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => i12HSQK2Log y σ)
      (2 * x * (1 - σ ^ 2) / ((1 - x ^ 2) * (1 - x ^ 2 * σ ^ 2))) x := by
  have hq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hu := i12HSQK_one_sub_sq_pos hx (Ioo_subset_Icc_self hσ)
  have du := (((hasDerivAt_pow 2 x).mul_const (σ ^ 2)).const_sub 1).log hu.ne'
  have dq := ((hasDerivAt_pow 2 x).const_sub 1).log hq.ne'
  refine (du.sub dq).congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem hasDerivAt_i12HSQK2Moment_integrand {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun y => i12HSQK2Log y σ *
      (a + b * log (1 - σ ^ 2) + c * i12HSQK2Log y σ) / (1 - σ ^ 2))
      (i12HSQK2MomentD x σ a b c) x := by
  have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h := hasDerivAt_i12HSQK2Log hx hσ
  refine ((h.mul ((h.const_mul c).const_add (a + b * log (1 - σ ^ 2)))).div_const _).congr_deriv ?_
  unfold i12HSQK2MomentD
  field_simp
  ring

private theorem i12HSQK2_integrable_logMajorant (C : ℝ) (hC : 0 ≤ C) :
    IntegrableOn (fun σ : ℝ => C * (1 + |log σ| + |log (1 - σ)|)) (Ioo 0 1) := by
  refine integrableOn_Ioo_of_abs_le_logs zero_le_one hC 1
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun σ _ => by rw [pow_one, abs_of_nonneg (by positivity)])
  have hσ₀ : σ ≠ 0 := hσ.1.ne'
  have hσ₁ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ.2.ne'
  fun_prop (disch := assumption)

private theorem integrableOn_i12HSQK2Moment {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    IntegrableOn (fun σ => i12HSQK2Log x σ *
      (a + b * log (1 - σ ^ 2) + c * i12HSQK2Log x σ) / (1 - σ ^ 2)) (Ioo 0 1) := by
  have hq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  set M := x ^ 2 / (1 - x ^ 2)
  have hM : 0 ≤ M := by positivity
  refine integrableOn_Ioo_of_abs_le_logs zero_le_one
    (show 0 ≤ M * (|a| + |b| + |c| * M) by positivity) 1
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun σ hσ => ?_)
  · have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have hu := (i12HSQK_one_sub_sq_pos hx (Ioo_subset_Icc_self hσ)).ne'
    unfold i12HSQK2Log
    fun_prop (disch := assumption)
  · have ht : 0 ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    obtain ⟨hdiv, hl⟩ := i12HSQK2Log_le_of_le hx hσ le_rfl hx.2
    have hnon := (i12HSQK2Log_bounds hx hσ).1
    rw [mul_div_right_comm, abs_mul, abs_of_nonneg (div_nonneg hnon ht), pow_one, mul_assoc]
    exact mul_le_mul hdiv (abs_i12HSQK2_linear_le hσ hl) (abs_nonneg _) hM

/-- Differentiation under the integral sign for all three logarithmic moments. -/
theorem hasDerivAt_i12HSQK2Moment {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun y => i12HSQK2Moment y a b c)
      (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2MomentD x σ a b c) x := by
  set d := (x + 1) / 2
  have hd : d < 1 := by dsimp [d]; linarith [hx.2]
  have hxd : x < d := by dsimp [d]; linarith [hx.2]
  have hq : 0 < 1 - d ^ 2 := by nlinarith [hx.1]
  set M := d ^ 2 / (1 - d ^ 2)
  set C := 2 * d / (1 - d ^ 2) ^ 2 * (|a| + |b| + |2 * c| * M)
  have hM : 0 ≤ M := by positivity
  have hC : 0 ≤ C := by dsimp [C]; have := hx.1; positivity
  refine (hasDerivAt_setIntegral_param measurableSet_Ioo hx (g := fun σ y =>
    i12HSQK2Log y σ * (a + b * log (1 - σ ^ 2) + c * i12HSQK2Log y σ) / (1 - σ ^ 2))
    (g' := fun σ y => i12HSQK2MomentD y σ a b c)
    (fun y hy => (integrableOn_i12HSQK2Moment hy a b c).aestronglyMeasurable)
    (integrableOn_i12HSQK2Moment hx a b c) ?_ (sub_pos.mpr hxd)
    (i12HSQK2_integrable_logMajorant C hC) ?_
    (fun _ hσ _ hy => hasDerivAt_i12HSQK2Moment_integrand hy hσ a b c)).2
  · refine (continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo
    have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have hu := (i12HSQK_one_sub_sq_pos hx (Ioo_subset_Icc_self hσ)).ne'
    have hden : (1 - x ^ 2) * (1 - x ^ 2 * σ ^ 2) ≠ 0 :=
      mul_ne_zero (by nlinarith [hx.1, hx.2]) hu
    unfold i12HSQK2MomentD i12HSQK2Log
    fun_prop (disch := assumption)
  · intro σ hσ y hy hclose
    have hyd : y ≤ d := by linarith [(abs_lt.mp hclose).2]
    have hdpos : 0 < d := hy.1.trans_le hyd
    have hq' : 1 - d ^ 2 ≤ 1 - y ^ 2 := by nlinarith [hy.1]
    have hu := i12HSQK_one_sub_sq_ge hy.1.le hyd (Ioo_subset_Icc_self hσ)
    have hden := mul_le_mul hq' hu hq.le (hq.le.trans hq')
    have hK : 2 * y / ((1 - y ^ 2) * (1 - y ^ 2 * σ ^ 2)) ≤
        2 * d / (1 - d ^ 2) ^ 2 := by
      rw [sq (1 - d ^ 2)]
      exact div_le_div₀ (by linarith [hy.1]) (by linarith) (by positivity) hden
    have hK₀ : 0 ≤ 2 * y / ((1 - y ^ 2) * (1 - y ^ 2 * σ ^ 2)) := by
      exact div_nonneg (by linarith [hy.1]) (mul_nonneg (hq.le.trans hq') (hq.le.trans hu))
    unfold i12HSQK2MomentD C
    rw [abs_mul, abs_of_nonneg hK₀, mul_assoc (2 * d / (1 - d ^ 2) ^ 2)]
    exact mul_le_mul hK
      (abs_i12HSQK2_linear_le hσ (i12HSQK2Log_le_of_le hy hσ hyd hd).2)
      (abs_nonneg _) (by positivity)

end QED.ThreeLoopD
