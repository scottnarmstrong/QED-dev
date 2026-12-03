/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6AbelCoV
public import QED.ThreeLoopE.SetEMastersI6Moments
import Mathlib.MeasureTheory.Function.JacobianOneDim
import QED.Polylog.ExtraIntegrals

/-!
# The triangular integrals in the constant period

Use \(z=p(1-k)/(1-pk)\) at fixed \(p\). In the triangular chart
\(0<z<p<1\), the \(p\)-integrals of the positive and negative logarithmic
terms agree. The remaining dilogarithm term is a weight-four moment.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable def i6AbelK (p z : ℝ) : ℝ := (p - z) / (p * (1 - z))

/-- The diagonal factor in the triangular chart. -/
theorem i6_unitAbelZ_mem {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    i6UnitAbelZ p k ∈ Ioo 0 p := by
  have hp0 := hp.1
  have hk0 := hk.1
  have hb := sub_pos.mpr hk.2
  have hpk : 0 < 1 - p * k :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hk.2 hp0).trans_le (by simpa using hp.2.le))
  have h : p * (1 - k) < p * (1 - p * k) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_left (by nlinarith [mul_pos (sub_pos.mpr hp.2) hk0]) 1) hp0
  exact ⟨div_pos (mul_pos hp0 hb) hpk, (div_lt_iff₀ hpk).2 h⟩

private theorem i6_abelK_mem {p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo 0 p) :
    i6AbelK p z ∈ Ioo (0 : ℝ) 1 := by
  have hz1 := hz.2.trans hp.2
  have h1 := mul_pos hp.1 (sub_pos.mpr hz1)
  have he := mul_pos hz.1 (sub_pos.mpr hp.2)
  exact ⟨div_pos (sub_pos.mpr hz.2) h1, (div_lt_one h1).2 (by nlinarith only [he])⟩

private theorem i6_abelZ_abelK {p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo 0 p) :
    i6UnitAbelZ p (i6AbelK p z) = z := by
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  have hz1 := sub_pos.mpr (hz.2.trans hp.2)
  have he : 1 - p * i6AbelK p z = (1 - p) / (1 - z) := by
    unfold i6AbelK
    field_simp
    ring
  unfold i6UnitAbelZ
  rw [he]
  unfold i6AbelK
  field_simp
  ring

private theorem i6_abelK_abelZ {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    i6AbelK p (i6UnitAbelZ p k) = k := by
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  have hpk : 0 < 1 - p * k :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hk.2 hp0).trans_le (by simpa using hp.2.le))
  have he : 1 - i6UnitAbelZ p k = (1 - p) / (1 - p * k) := by
    unfold i6UnitAbelZ
    field_simp
    ring
  unfold i6AbelK
  rw [he]
  unfold i6UnitAbelZ
  field_simp
  ring

private theorem i6_abelK_image {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    i6AbelK p '' Ioo 0 p = Ioo (0 : ℝ) 1 := by
  ext k
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact i6_abelK_mem hp hz
  · intro hk
    exact ⟨i6UnitAbelZ p k, i6_unitAbelZ_mem hp hk, i6_abelK_abelZ hp hk⟩

private theorem i6_hasDerivAt_abelK {p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo 0 p) :
    HasDerivAt (i6AbelK p) (-(1 - p) / (p * (1 - z) ^ 2)) z := by
  have hp0 := hp.1
  have hz1 := sub_pos.mpr (hz.2.trans hp.2)
  unfold i6AbelK
  refine (((hasDerivAt_id' z).const_sub p).div
    (((hasDerivAt_id' z).const_sub 1).const_mul p) (by positivity)).congr_deriv ?_
  field_simp
  ring

private theorem i6_abelK_factor {p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo 0 p) :
    |(-(1 - p) / (p * (1 - z) ^ 2))| * (1 / (p * (1 - i6AbelK p z))) =
      1 / (p * (z * (1 - z))) := by
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  have hz0 := hz.1
  have hz1 := sub_pos.mpr (hz.2.trans hp.2)
  have he : 1 - i6AbelK p z = z * (1 - p) / (p * (1 - z)) := by
    unfold i6AbelK
    field_simp
    ring
  rw [he, neg_div, abs_neg, abs_of_pos (by positivity)]
  field_simp

private theorem i6_abel_z_cov (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun q : ℝ × ℝ => g q.1 q.2)) :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / (p * (1 - k))) * g p (i6UnitAbelZ p k)) =
      ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ p in Ioo z 1,
        ENNReal.ofReal (1 / (p * (z * (1 - z)))) * g p z := by
  let G (z p : ℝ) := ENNReal.ofReal (1 / (p * (z * (1 - z)))) * g p z
  have hG : Measurable (fun q : ℝ × ℝ => G q.1 q.2) := by
    unfold G
    exact (by fun_prop : Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (1 / (q.2 * (q.1 * (1 - q.1)))))).mul (hg.comp measurable_swap)
  rw [← i6_unit_triangle_swap G hG]
  refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  have hi : InjOn (i6AbelK p) (Ioo 0 p) := by
    intro z hz z' hz' h
    have := congrArg (i6UnitAbelZ p) h
    rwa [i6_abelZ_abelK hp hz, i6_abelZ_abelK hp hz'] at this
  rw [← i6_abelK_image hp, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun z hz => (i6_hasDerivAt_abelK hp hz).hasDerivWithinAt) hi]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  rw [i6_abelZ_abelK hp hz, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), i6_abelK_factor hp hz]

/-- The triangular chart factors a product of one function of \(z\) and one of \(p\). -/
theorem i6_abel_z_factor (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ a z) :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (a (i6UnitAbelZ p k) * b p / (p * (1 - k)))) =
      ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (a z / (z * (1 - z))) *
        ∫⁻ p in Ioo z 1, ENNReal.ofReal (b p / p) := by
  let g (p z : ℝ) := ENNReal.ofReal (a z * b p)
  have hg : Measurable (fun q : ℝ × ℝ => g q.1 q.2) :=
    ((ha.comp measurable_snd).mul (hb.comp measurable_fst)).ennreal_ofReal
  calc
    _ = ∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / (p * (1 - k))) * g p (i6UnitAbelZ p k) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun k hk => ?_
      have hp0 := hp.1
      have hk1 := sub_pos.mpr hk.2
      unfold g
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (p * (1 - k)))]
      congr 1
      ring
    _ = _ := by
      rw [i6_abel_z_cov g hg]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hm : Measurable (fun p : ℝ => ENNReal.ofReal (b p / p)) :=
        (hb.div measurable_id).ennreal_ofReal
      rw [← lintegral_const_mul _ hm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      have hp0 := hz.1.trans hp.1
      have hz0 := hz.1
      have hz1 := sub_pos.mpr hz.2
      have hA := ha0 z hz
      unfold g
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (p * (z * (1 - z)))),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ a z / (z * (1 - z)))]
      congr 1
      simp only [div_eq_mul_inv, mul_inv, one_mul]
      ring

private theorem i6_triangle_log_deriv {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ p in Ioo z 1, ENNReal.ofReal (1 / p)) = ENNReal.ofReal (-log z) := by
  let f (p : ℝ) := 1 / p
  have hp0 (p : ℝ) (hp : p ∈ uIcc z 1) : 0 < p := by
    rw [uIcc_of_le hz.2.le] at hp
    exact hz.1.trans_le hp.1
  have hi : IntervalIntegrable f volume z 1 := by
    refine ContinuousOn.intervalIntegrable
      ((by fun_prop : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (uIcc z 1)).div continuousOn_id ?_)
    exact fun p hp => (hp0 p hp).ne'
  change (∫⁻ p in Ioo z 1, ENNReal.ofReal (f p)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun p hp =>
      one_div_nonneg.mpr (hz.1.trans hp.1).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p hp => by
      simpa only [f, one_div] using hasDerivAt_log (hp0 p hp).ne') hi,
    log_one, zero_sub]

private theorem i6_triangle_logSq_deriv {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ p in Ioo z 1, ENNReal.ofReal (-2 * log p / p)) = ENNReal.ofReal (log z ^ 2) := by
  let f (p : ℝ) := -2 * log p / p
  have hp0 (p : ℝ) (hp : p ∈ uIcc z 1) : 0 < p := by
    rw [uIcc_of_le hz.2.le] at hp
    exact hz.1.trans_le hp.1
  have hd (p : ℝ) (hp : p ∈ uIcc z 1) : HasDerivAt (fun p => -log p ^ 2) (f p) p := by
    refine ((hasDerivAt_log (hp0 p hp).ne').pow 2).neg.congr_deriv ?_
    unfold f
    ring
  have hi : IntervalIntegrable f volume z 1 := by
    have hc : ContinuousOn log (uIcc z 1) := continuousOn_log.mono
      fun p hp => (by simpa using (hp0 p hp).ne')
    exact ((continuousOn_const.mul hc).div continuousOn_id
      (fun p hp => (hp0 p hp).ne')).intervalIntegrable
  change (∫⁻ p in Ioo z 1, ENNReal.ofReal (f p)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun p hp => by
      have h := (hz.1.trans hp.1).le
      exact div_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (log_nonpos h hp.2.le)) h),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  norm_num

private theorem i6_triangle_mixed_log_moment :
    (∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (-log (1 - z) * log z ^ 2 / (z * (1 - z)))) =
      ENNReal.ofReal (π ^ 4 / 36) := by
  obtain ⟨hi, hv⟩ := i6_logSq_compact_moment
  let f (x : ℝ) := log x * log (1 - x) ^ 2 / (x * (1 - x))
  have he (z : ℝ) :
      -log (1 - z) * log z ^ 2 / (z * (1 - z)) = -f (1 - z) := by
    unfold f
    rw [sub_sub_cancel, mul_comm (1 - z) z]
    ring
  have hI : IntervalIntegrable (fun z => -f (1 - z)) volume 0 1 := by
    have hf : IntervalIntegrable f volume 0 1 := hi
    have h := (hf.neg.comp_sub_left 1).symm
    simpa only [sub_self, sub_zero, Pi.neg_apply] using h
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun z => -f (1 - z)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
    change 0 ≤ -f (1 - z)
    rw [← he]
    have hz0 := hz.1
    have hz1 := sub_pos.mpr hz.2
    have hn := neg_nonneg.mpr (log_nonpos hz1.le (by linarith))
    positivity
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.1.mono_set Ioo_subset_Ioc_self) hn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left f 1,
    sub_self, sub_zero]
  change ENNReal.ofReal (-(∫ x in (0 : ℝ)..1, log x * log (1 - x) ^ 2 / (x * (1 - x)))) = _
  rw [hv]; ring

/-- The nonnegative dilogarithm term in the triangular chart. -/
theorem i6_unit_abel_dilog_moment :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * Li₂ (i6UnitAbelZ p k) / (p * (1 - k)))) =
        ENNReal.ofReal (7 * π ^ 4 / 180) := by
  have hLi : Measurable Li₂ := by
    unfold Li₂
    exact Measurable.tsum (fun _ => by fun_prop)
  have he := i6_abel_z_factor (fun z => 2 * Li₂ z) (fun _ => 1)
    (measurable_const.mul hLi) measurable_const
    (fun z hz => mul_nonneg (by norm_num) (Li₂_nonneg hz.1.le))
  simp only [mul_one] at he
  rw [he]
  have eg (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (2 * Li₂ z / (z * (1 - z))) * (∫⁻ p in Ioo z 1, ENNReal.ofReal (1 / p)) =
      ENNReal.ofReal (-(2 * (log z * Li₂ z / (z * (1 - z))))) := by
    rw [i6_triangle_log_deriv hz]
    have h2 := Li₂_nonneg hz.1.le
    have hz0 := hz.1
    have hz1 := sub_pos.mpr hz.2
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  obtain ⟨hi, hv⟩ := i6_dilog_compact_moment
  have hI : IntervalIntegrable (fun z => -(2 * (log z * Li₂ z / (z * (1 - z))))) volume 0 1 := by
    exact (hi.const_mul 2).neg
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun z => -(2 * (log z * Li₂ z / (z * (1 - z))))) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => neg_nonneg.mpr ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (log_nonpos hz.1.le hz.2.le) (Li₂_nonneg hz.1.le))
        (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)))
  rw [setLIntegral_congr_fun measurableSet_Ioo eg,
    ← ofReal_integral_eq_lintegral_ofReal (hI.1.mono_set Ioo_subset_Ioc_self) hn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hv]
  congr 1
  ring

/-- The positive summand of the logarithmic term. -/
@[expose] noncomputable def i6UnitAbelLogP (p k : ℝ) : ℝ :=
  -log (1 - i6UnitAbelZ p k) * (-log (i6UnitAbelZ p k))

/-- The subtracted nonnegative summand of the logarithmic term. -/
@[expose] noncomputable def i6UnitAbelLogN (p k : ℝ) : ℝ :=
  -log (1 - i6UnitAbelZ p k) * (-2 * log p)

/-- The logarithmic term is the difference of the two triangular summands. -/
theorem i6_unit_abelLog_split {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    i6UnitAbelLog p k = i6UnitAbelLogP p k - i6UnitAbelLogN p k := by
  have hp1 := sub_pos.mpr hp.2
  have hp0 := hp.1
  have hk0 := hk.1
  have hpk : 0 < 1 - p * k :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hk.2 hp0).trans_le (by simpa using hp.2.le))
  have h : 1 - i6UnitAbelZ p k = (1 - p) / (1 - p * k) := by
    unfold i6UnitAbelZ
    field_simp
    ring
  unfold i6UnitAbelLog i6UnitAbelLogP i6UnitAbelLogN
  rw [h, log_div hp1.ne' hpk.ne']
  ring

/-- The positive triangular logarithmic moment. -/
theorem i6_unit_abelLogP_moment :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (i6UnitAbelLogP p k / (p * (1 - k)))) = ENNReal.ofReal (π ^ 4 / 36) := by
  unfold i6UnitAbelLogP
  have hA (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : 0 ≤ -log (1 - z) := by
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hz.2.le) (by linarith [hz.1]))
  have h := i6_abel_z_factor (fun z => -log (1 - z) * (-log z)) (fun _ => 1)
    (by fun_prop) measurable_const (fun z hz =>
      mul_nonneg (hA z hz) (neg_nonneg.mpr (log_nonpos hz.1.le hz.2.le)))
  simp only [mul_one] at h
  rw [h, ← i6_triangle_mixed_log_moment]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hAz := hA z hz
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have hl := neg_nonneg.mpr (log_nonpos hz.1.le hz.2.le)
  rw [i6_triangle_log_deriv hz, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The subtracted triangular logarithmic moment. -/
theorem i6_unit_abelLogN_moment :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (i6UnitAbelLogN p k / (p * (1 - k)))) = ENNReal.ofReal (π ^ 4 / 36) := by
  unfold i6UnitAbelLogN
  have hA (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : 0 ≤ -log (1 - z) :=
    neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hz.2.le) (by linarith [hz.1]))
  rw [i6_abel_z_factor (fun z => -log (1 - z)) (fun p => -2 * log p)
    (by fun_prop) (by fun_prop) hA, ← i6_triangle_mixed_log_moment]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hAz := hA z hz
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  rw [i6_triangle_logSq_deriv hz, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end QED.ThreeLoopE
