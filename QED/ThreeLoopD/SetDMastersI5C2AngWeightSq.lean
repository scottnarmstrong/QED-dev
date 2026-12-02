/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngWeight
public import QED.Polylog.DilogPM
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals
import QED.Polylog.Reflection

/-!
# Dilogarithm value of the squared angular-weight moment

The real resolvent difference reduces to two evaluations of the same
dilogarithm primitive. The parameter value `1` is included by the endpoint
values of the dilogarithm.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopD

private noncomputable def i5C2WeightPair (p z : ℝ) : ℝ :=
  (log ((z + p) / z) - log (1 + p)) / (1 - z) +
    (log ((z + p) / z) + log (1 + p)) / (1 + z)

private noncomputable def i5C2WeightPairPrim (p z : ℝ) : ℝ :=
  Li₂ ((1 - z) / (1 + p)) - Li₂ (1 - z) + Li₂ ((1 - p) / (1 + z)) - Li₂ (-z) -
    log z * log (1 + z) + log (1 + z) ^ 2 / 2 + log (1 + p) * log (1 + z)

private theorem hasDerivAt_i5C2WeightPairPrim {p z : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) p) :
    HasDerivAt (i5C2WeightPairPrim p) (i5C2WeightPair p z) z := by
  have hp0 := hp.1
  have hz0 := hz.1
  have hz1 : z < 1 := hz.2.trans_le hp.2
  have hp' : 0 < 1 + p := by positivity
  have hz' : 0 < 1 + z := by positivity
  have hz'' : 0 < 1 - z := sub_pos.mpr hz1
  have hd1 := ((hasDerivAt_id' z).const_sub 1).div_const (1 + p)
  have h10 : 0 < (1 - z) / (1 + p) := by positivity
  have h11 : (1 - z) / (1 + p) < 1 := (div_lt_one hp').2 (by linarith)
  have hD1 := (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith, h11⟩) h10.ne').comp z hd1
  have hD2 := (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith, by linarith⟩) hz''.ne').comp z
    ((hasDerivAt_id' z).const_sub 1)
  have hD3 : HasDerivAt (fun z => Li₂ ((1 - p) / (1 + z)))
      (log (1 - (1 - p) / (1 + z)) / (1 + z)) z := by
    rcases hp.2.lt_or_eq with hp1 | rfl
    · have h30 : 0 < (1 - p) / (1 + z) := by positivity
      have h31 : (1 - p) / (1 + z) < 1 := (div_lt_one hz').2 (by linarith)
      have hd3 := (hasDerivAt_const z (1 - p)).div ((hasDerivAt_id' z).const_add 1) hz'.ne'
      refine ((hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith, h31⟩) h30.ne').comp z hd3).congr_deriv ?_
      field_simp [show 1 - p ≠ 0 from (sub_pos.mpr hp1).ne']
      ring
    · simp only [sub_self, zero_div, Li₂_zero, sub_zero, log_one]
      exact hasDerivAt_const z (0 : ℝ)
  have hD4 := hasDerivAt_Li₂_neg ⟨hz0, hz1⟩
  have hL0 := hasDerivAt_log hz0.ne'
  have hL1 := ((hasDerivAt_id' z).const_add 1).log hz'.ne'
  unfold i5C2WeightPairPrim
  refine (((((hD1.sub hD2).add hD3).sub hD4).sub (hL0.mul hL1)).add
    ((hL1.pow 2).div_const 2) |>.add (hL1.const_mul (log (1 + p)))).congr_deriv ?_
  unfold i5C2WeightPair
  dsimp
  have hL01 : 1 - (1 - z) / (1 + p) = (z + p) / (1 + p) := by field_simp; ring
  have hL03 : 1 - (1 - p) / (1 + z) = (z + p) / (1 + z) := by field_simp; ring
  rw [hL01, hL03]
  simp only [sub_sub_cancel, log_div (show z + p ≠ 0 by positivity) hp'.ne',
    log_div (show z + p ≠ 0 by positivity) hz'.ne', log_div (show z + p ≠ 0 by positivity) hz0.ne']
  field_simp
  ring

private theorem i5C2_contOn_log_mul_log_add {p : ℝ} :
    ContinuousOn (fun z : ℝ => log z * log (1 + z)) (Icc 0 p) := by
  intro z hz
  rcases hz.1.eq_or_lt with he | hne
  · subst z
    have h : ContinuousWithinAt (fun z : ℝ => log z * log (1 + z)) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt, log_zero, zero_mul] using
        QED.Polylog.tendsto_log_mul_log_one_add_zero
    have he : insert (0 : ℝ) (Ioi 0) = Ici 0 := by ext x; simp [le_iff_eq_or_lt, eq_comm]
    exact (he ▸ h.insert).mono Icc_subset_Ici_self
  · exact ((continuousAt_log hne.ne').mul
      ((continuousAt_id.const_add 1).log (by change 1 + z ≠ 0; linarith))).continuousWithinAt

private theorem continuousOn_i5C2WeightPairPrim {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (i5C2WeightPairPrim p) (Icc 0 p) := by
  have hp0 := hp.1
  have hp' : 0 < 1 + p := by positivity
  have h₁ : MapsTo (fun z : ℝ => (1 - z) / (1 + p)) (Icc 0 p) (Icc (-1 : ℝ) 1) := by
    intro z hz
    refine ⟨?_, (div_le_one hp').2 (by linarith [hz.1])⟩
    exact (le_div_iff₀ hp').2 (by linarith [hz.2, hp.2])
  have h₂ : MapsTo (fun z : ℝ => 1 - z) (Icc 0 p) (Icc (-1 : ℝ) 1) :=
    fun z hz => ⟨by linarith [hz.2, hp.2], by linarith [hz.1]⟩
  have h₃ : MapsTo (fun z : ℝ => (1 - p) / (1 + z)) (Icc 0 p) (Icc (-1 : ℝ) 1) := by
    intro z hz
    have hz' : 0 < 1 + z := by linarith [hz.1]
    refine ⟨(le_div_iff₀ hz').2 (by linarith [hz.1, hp.2]),
      (div_le_one hz').2 (by linarith [hz.1])⟩
  have h₄ : MapsTo (fun z : ℝ => -z) (Icc 0 p) (Icc (-1 : ℝ) 1) :=
    fun z hz => ⟨by linarith [hz.2, hp.2], by linarith [hz.1]⟩
  have hL : ContinuousOn (fun z : ℝ => log (1 + z)) (Icc 0 p) :=
    ContinuousOn.log (by fun_prop) fun z hz => by linarith [hz.1]
  unfold i5C2WeightPairPrim
  exact ((((((continuousOn_Li₂.comp (by fun_prop) h₁).sub
    (continuousOn_Li₂.comp (by fun_prop) h₂)).add
    (continuousOn_Li₂.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => by linarith [hz.1]) h₃)).sub
    (continuousOn_Li₂.comp (by fun_prop) h₄)).sub i5C2_contOn_log_mul_log_add).add
    ((hL.pow 2).div_const 2)).add (continuousOn_const.mul hL)

private theorem i5C2WeightPair_nonneg {p z : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) p) : 0 ≤ i5C2WeightPair p z := by
  have hp0 := hp.1
  have hz0 := hz.1
  have hz1 := hz.2.trans_le hp.2
  have h₁ : 1 + p ≤ (z + p) / z := (le_div_iff₀ hz0).2 (by nlinarith)
  have h₂ : 0 ≤ log ((z + p) / z) := log_nonneg (by linarith)
  have h₃ : 0 ≤ log (1 + p) := log_nonneg (by linarith)
  unfold i5C2WeightPair
  exact add_nonneg
    (div_nonneg (sub_nonneg.mpr (log_le_log (by positivity) h₁)) (by linarith))
    (div_nonneg (add_nonneg h₂ h₃) (by positivity))

private theorem intervalIntegrable_i5C2WeightPair {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (i5C2WeightPair p) volume 0 p := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := i5C2WeightPairPrim p)
  · rw [uIcc_of_le hp.1.le]
    exact continuousOn_i5C2WeightPairPrim hp
  · simpa only [min_eq_left hp.1.le, max_eq_right hp.1.le] using
      (fun z hz => hasDerivAt_i5C2WeightPairPrim hp (z := z) hz)
  · simpa only [min_eq_left hp.1.le, max_eq_right hp.1.le] using
      (fun z hz => i5C2WeightPair_nonneg hp (z := z) hz)

private theorem i5C2WeightPairPrim_sub {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    i5C2WeightPairPrim p p - i5C2WeightPairPrim p 0 =
      π ^ 2 / 6 + 2 * Li₂ (-((1 - p) / (1 + p))) + 2 * log (1 + p) ^ 2 := by
  rcases hp.2.lt_or_eq with hp1 | rfl
  · have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp1⟩
    have h₁ := Li_two_inv_one_add hp'
    have h₂ := Li_two_one_sub' hp'
    have h₃ := Li_two_ksT hp'
    have h₄ := Li_two_neg_ksT hp'
    simp only [Li_two] at h₁ h₂ h₃ h₄
    unfold i5C2WeightPairPrim
    simp only [sub_zero, add_zero, log_zero, log_one, mul_zero,
      div_one, neg_zero, Li₂_zero, Li₂_one]
    rw [h₁, h₂, h₃, h₄]
    ring
  · norm_num [i5C2WeightPairPrim, Li₂_one, Li₂_one_half, Li₂_neg_one]
    ring

private theorem i5C2_integral_WeightPair {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    (∫ z in Ioo 0 p, i5C2WeightPair p z) =
      π ^ 2 / 6 + 2 * Li₂ (-((1 - p) / (1 + p))) + 2 * log (1 + p) ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.le
      (continuousOn_i5C2WeightPairPrim hp) (fun _ hz => hasDerivAt_i5C2WeightPairPrim hp hz)
      (intervalIntegrable_i5C2WeightPair hp), i5C2WeightPairPrim_sub hp]

private noncomputable def i5C2WeightB (b u : ℝ) : ℝ :=
  (log ((1 + u) / u) - log ((1 + b) / b)) / (b - u) +
    (log ((1 + u) / u) + log ((1 + b) / b)) / (b + u)

private theorem i5C2_pair_div (b u : ℝ) (hb : 1 ≤ b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    i5C2WeightPair (1 / b) (u / b) / b = i5C2WeightB b u := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hu0 := hu.1
  have hminus : 0 < b - u := sub_pos.mpr (hu.2.trans_le hb)
  have hplus : 0 < b + u := by positivity
  unfold i5C2WeightPair i5C2WeightB
  have h₁ : (u / b + 1 / b) / (u / b) = (1 + u) / u := by field_simp; ring
  have h₂ : (1 + 1 / b) = (1 + b) / b := by field_simp; ring
  have h₃ : 1 - u / b = (b - u) / b := by field_simp
  have h₄ : 1 + u / b = (b + u) / b := by field_simp
  rw [h₁, h₂, h₃, h₄]
  field_simp

private theorem i5C2_WeightB_integrable {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (i5C2WeightB b) (Ioo (0 : ℝ) 1) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hp : 1 / b ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hb0).2 hb⟩
  have hc : ContinuousOn (fun u : ℝ => i5C2WeightPairPrim (1 / b) (u / b)) (Icc 0 1) :=
    (continuousOn_i5C2WeightPairPrim hp).comp (by fun_prop) fun u hu =>
      ⟨div_nonneg hu.1 hb0.le, div_le_div_of_nonneg_right hu.2 hb0.le⟩
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun v => i5C2WeightPairPrim (1 / b) (v / b)) (i5C2WeightB b u) u := by
    intro u hu
    have hu' : u / b ∈ Ioo (0 : ℝ) (1 / b) :=
      ⟨div_pos hu.1 hb0, div_lt_div_of_pos_right hu.2 hb0⟩
    have e := (hasDerivAt_i5C2WeightPairPrim hp hu').comp u ((hasDerivAt_id' u).div_const b)
    exact e.congr_deriv (by rw [← div_eq_mul_one_div, i5C2_pair_div b u hb hu])
  refine (intervalIntegral.integrableOn_deriv_of_nonneg hc hd ?_).mono_set Ioo_subset_Ioc_self
  intro u hu
  rw [← i5C2_pair_div b u hb hu]
  exact div_nonneg (i5C2WeightPair_nonneg hp
    ⟨div_pos hu.1 hb0, div_lt_div_of_pos_right hu.2 hb0⟩) hb0.le

private theorem i5C2_integral_WeightB {b : ℝ} (hb : 1 ≤ b) :
    (∫ u in Ioo (0 : ℝ) 1, i5C2WeightB b u) =
      π ^ 2 / 6 + 2 * Li₂ (-((b - 1) / (b + 1))) + 2 * log (1 + 1 / b) ^ 2 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have h : (∫ u in Ioo (0 : ℝ) 1, i5C2WeightB b u) =
      ∫ u in Ioo (0 : ℝ) 1, b⁻¹ * i5C2WeightPair (1 / b) (u / b) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    rw [← i5C2_pair_div b u hb hu]
    ring
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (i5C2WeightPair (1 / b)) hb0.ne', smul_eq_mul, zero_div,
    ← mul_assoc, inv_mul_cancel₀ hb0.ne', one_mul,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ 1 / b), integral_Ioc_eq_integral_Ioo,
    i5C2_integral_WeightPair ⟨by positivity, (div_le_one hb0).2 hb⟩]
  have hbp : b + 1 ≠ 0 := by positivity
  have hq : (1 - 1 / b) / (1 + 1 / b) = (b - 1) / (b + 1) := by
    field_simp
  rw [hq]

/-- The second logarithmic moment of the real resolvent for `b > 1`. -/
theorem i5C2_log_weight_two {b : ℝ} (hb : 1 < b) :
    i5C2LogWeight b 2 =
      2 * π / (b ^ 2 - 1) *
        (b * (π ^ 2 / 6 + 2 * Li₂ (-((b - 1) / (b + 1))) + 2 * log (1 + 1 / b) ^ 2) -
          (π ^ 2 / 6 + 2 * log 2 ^ 2)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have h := i5C2_log_weight_step hb0 1 le_rfl
  change i5C2LogWeight b 2 = _ at h
  rw [h, ← integral_neg]
  have H : (∫ u in Ioo (0 : ℝ) 1,
      -(2 * u / (b ^ 2 - u ^ 2) * (i5C2LogWeight u 1 - i5C2LogWeight b 1))) =
      ∫ u in Ioo (0 : ℝ) 1, 2 * π / (b ^ 2 - 1) * (b * i5C2WeightB b u - i5C2WeightB 1 u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hu0 := hu.1
    have hb2 : b ^ 2 - 1 ≠ 0 := by nlinarith
    have hu2 : u ^ 2 - 1 ≠ 0 := by nlinarith [hu.2]
    have hbu2 : b ^ 2 - u ^ 2 ≠ 0 := by
      rw [show b ^ 2 - u ^ 2 = (b - u) * (b + u) by ring]
      exact mul_ne_zero (sub_pos.mpr (hu.2.trans hb)).ne' (by positivity)
    have hbu : b - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hu.2.trans hb))
    have hbu' : b + u ≠ 0 := by positivity
    have hu' : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hup : 1 + u ≠ 0 := by positivity
    dsimp only
    rw [i5C2_log_weight_one hu0 hu.2.ne, i5C2_log_weight_one hb0 hb.ne']
    unfold i5C2WeightB
    norm_num
    field_simp
    ring
  rw [H, integral_const_mul,
    integral_sub ((i5C2_WeightB_integrable hb.le).const_mul _) (i5C2_WeightB_integrable le_rfl),
    integral_const_mul, i5C2_integral_WeightB hb.le, i5C2_integral_WeightB le_rfl]
  norm_num [Li₂_zero]

end QED.ThreeLoopD
