/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeChart
public import QED.TwoLoop.UnitXCloseDilog
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The share fiber of the logarithmic period

The odds-ratio substitution maps the share interval to a reciprocal
pair of endpoints. Inversion then combines the two logarithms whose
arguments tend to zero at opposite endpoints.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The odds ratio of the folded share. -/
@[expose] noncomputable def i6DerivOdds (w : ℝ) : ℝ := w / (1 - w)

/-- The integral of the share measure. -/
@[expose] noncomputable def i6DerivJ (w : ℝ) : ℝ := -2 * log (i6DerivOdds w)

/-- The logarithmic factors involving the share variable q. -/
@[expose] noncomputable def i6DerivQ (w h q : ℝ) : ℝ :=
  2 * log (q * (1 - q)) - log (i6DerivV w q) - 2 * log (h + 1 - q)

/-- The share logarithmic moment, expressed by its dilogarithm values. -/
@[expose] noncomputable def i6DerivQClosed (w h : ℝ) : ℝ :=
  let s := i6DerivOdds w
  let r := h / (h + 1)
  2 * (π ^ 2 / 6 - Li₂ (s ^ 2)) + 2 * i6DerivJ w * log ((1 + s) / (h + 1)) +
    2 * (dilogI (-r / s) - dilogI (-r * s))

private noncomputable def i6OddsInv (j : ℝ) : ℝ := j / (1 + j)

private theorem i6_odds_bounds {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    i6DerivOdds w ∈ Ioo (0 : ℝ) 1 := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  unfold i6DerivOdds
  exact ⟨by positivity, (div_lt_one hw1).2 (by linarith [hw.2])⟩

private theorem i6_oddsInv_image {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    i6OddsInv '' Ioo (i6DerivOdds w) (i6DerivOdds w)⁻¹ = Ioo w (1 - w) := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hs := i6_odds_bounds hw
  have hes : (i6DerivOdds w)⁻¹ = (1 - w) / w := by rw [i6DerivOdds, inv_div]
  ext q
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj0 := hs.1.trans hj.1
    have hp : 0 < 1 + j := by positivity
    obtain ⟨h₁, h₂⟩ := hj
    rw [i6DerivOdds, div_lt_iff₀ hw1] at h₁
    rw [hes, lt_div_iff₀ hw0] at h₂
    unfold i6OddsInv
    exact ⟨(lt_div_iff₀ hp).2 (by nlinarith only [h₁]),
      (div_lt_iff₀ hp).2 (by nlinarith only [h₂])⟩
  · intro hq
    have hq0 := hw0.trans hq.1
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    refine ⟨q / (1 - q), ⟨?_, ?_⟩, ?_⟩
    · rw [i6DerivOdds, div_lt_div_iff₀ hw1 hq1]
      nlinarith only [hq.1]
    · rw [hes, div_lt_div_iff₀ hq1 hw0]
      nlinarith only [hq.2]
    · unfold i6OddsInv
      field_simp
      ring

private theorem i6_oddsInv_hasDerivAt {j : ℝ} (hj : 0 < j) :
    HasDerivAt i6OddsInv ((1 + j) ^ 2)⁻¹ j := by
  unfold i6OddsInv
  have H : 0 < 1 + j := by positivity
  refine ((hasDerivAt_id' j).div ((hasDerivAt_id' j).const_add 1)
    (by simpa only [add_comm] using H.ne')).congr_deriv ?_
  simp only [mul_one, one_mul, add_sub_cancel_right]
  rw [one_div]

private theorem i6_oddsInv_jac {j : ℝ} (hj : 0 < j) :
    |((1 + j) ^ 2)⁻¹| / (i6OddsInv j * (1 - i6OddsInv j)) = 1 / j := by
  have H : 0 < 1 + j := by positivity
  rw [abs_of_pos (by positivity)]
  unfold i6OddsInv
  field_simp
  ring

private theorem i6_oddsInv_injOn {s : ℝ} (hs : 0 < s) :
    InjOn i6OddsInv (Ioo s s⁻¹) := by
  intro x hx y hy he
  have hx0 := hs.trans hx.1
  have hy0 := hs.trans hy.1
  have h₁ : 0 < 1 + x := by positivity
  have h₂ : 0 < 1 + y := by positivity
  unfold i6OddsInv at he
  field_simp at he
  linear_combination he

private theorem i6_derivQ_subst {w h j : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2))
    (hh : 0 < h) (hj : j ∈ Ioo (i6DerivOdds w) (i6DerivOdds w)⁻¹) :
    let s := i6DerivOdds w
    let r := h / (h + 1)
    i6DerivQ w h (i6OddsInv j) = log j - log (1 - s / j) - log (1 - s * j) +
      2 * log ((1 + s) / (h + 1)) - 2 * log (1 + r * j) := by
  dsimp only
  let s := i6DerivOdds w
  let r := h / (h + 1)
  let q := i6OddsInv j
  have hs := i6_odds_bounds hw
  have hj0 := hs.1.trans hj.1
  have h1j : 0 < 1 + j := by positivity
  have h1h : 0 < h + 1 := by positivity
  have h1s : 0 < 1 + s := by have := hs.1; positivity
  have hj_s : 0 < 1 - s / j := sub_pos.mpr ((div_lt_one hj0).2 hj.1)
  have hsj : 0 < 1 - s * j := by
    have h := mul_lt_mul_of_pos_left hj.2 hs.1
    rw [mul_inv_cancel₀ hs.1.ne'] at h
    exact sub_pos.mpr h
  have hr : 0 < r := by unfold r; positivity
  have hrj : 0 < 1 + r * j := by positivity
  have ew : w = s / (1 + s) := by
    have hw1 : 0 < 1 - w := by linarith [hw.2]
    unfold s i6DerivOdds
    field_simp
    ring
  have e_q : q * (1 - q) = j / (1 + j) ^ 2 := by unfold q i6OddsInv; field_simp; ring
  have e_L : q - w = j * (1 - s / j) / ((1 + s) * (1 + j)) := by
    rw [ew]
    unfold q i6OddsInv
    field_simp
    ring
  have e_R : 1 - q - w = (1 - s * j) / ((1 + s) * (1 + j)) := by
    rw [ew]
    unfold q i6OddsInv
    field_simp
    ring
  have e_H : h + 1 - q = (h + 1) * (1 + r * j) / (1 + j) := by
    unfold q i6OddsInv r
    field_simp
    ring
  change i6DerivQ w h q = _
  unfold i6DerivQ i6DerivV
  rw [e_q, e_L, e_R, e_H]
  simp only [log_div (by positivity : j ≠ 0) (by positivity : (1 + j) ^ 2 ≠ 0),
    log_pow, Nat.cast_ofNat]
  have hM : 0 < (1 + s) * (1 + j) := mul_pos h1s h1j
  rw [log_mul (by positivity) (by positivity),
    log_div (mul_pos hj0 hj_s).ne' hM.ne', log_div hsj.ne' hM.ne',
    log_div (mul_pos h1h hrj).ne' h1j.ne',
    log_mul hj0.ne' hj_s.ne', log_mul h1s.ne' h1j.ne', log_mul h1h.ne' hrj.ne',
    log_div h1s.ne' h1h.ne']
  ring

private theorem i6_odds_integral_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun j => (1 / j : ℝ)) (Ioo s s⁻¹) ∧
      (∫ j in Ioo s s⁻¹, 1 / j) = -2 * log s := by
  have hB : s < s⁻¹ := hs.2.trans ((one_lt_inv₀ hs.1).2 hs.2)
  have hB0 (j : ℝ) (hj : j ∈ uIcc s s⁻¹) : 0 < j := by
    rw [uIcc_of_le hB.le] at hj
    exact hs.1.trans_le hj.1
  have hi : IntervalIntegrable (fun j => (1 / j : ℝ)) volume s s⁻¹ := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id (fun j hj => (hB0 j hj).ne')
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun j hj => by
      simpa only [one_div] using hasDerivAt_log (hB0 j hj).ne') hi, log_inv]
  ring

private theorem i6_odds_integral_log {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun j => log j / j) (Ioo s s⁻¹) ∧
      (∫ j in Ioo s s⁻¹, log j / j) = 0 := by
  have hB : s < s⁻¹ := hs.2.trans ((one_lt_inv₀ hs.1).2 hs.2)
  have hB0 (j : ℝ) (hj : j ∈ uIcc s s⁻¹) : 0 < j := by
    rw [uIcc_of_le hB.le] at hj
    exact hs.1.trans_le hj.1
  have hi : IntervalIntegrable (fun j => log j / j) volume s s⁻¹ := by
    apply ContinuousOn.intervalIntegrable
    have hlog := continuousOn_log.mono
      (show uIcc s s⁻¹ ⊆ {0}ᶜ from fun j hj => by simpa using (hB0 j hj).ne')
    exact hlog.div continuousOn_id (fun j hj => (hB0 j hj).ne')
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  have hd (j : ℝ) (hj : j ∈ uIcc s s⁻¹) :
      HasDerivAt (fun j => log j ^ 2 / 2) (log j / j) j := by
    refine (((hasDerivAt_log (hB0 j hj).ne').pow 2).div_const 2).congr_deriv ?_
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, log_inv]
  ring

private theorem i6_share_positive_primitive {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hn : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    IntegrableOn f (Ioo a b) ∧ (∫ x in Ioo a b, f x) = F b - F a := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  have hiv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc hd hiv]

private theorem i6_odds_integral_log_mul {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun j => -log (1 - s * j) / j) (Ioo s s⁻¹) ∧
      (∫ j in Ioo s s⁻¹, -log (1 - s * j) / j) = π ^ 2 / 6 - Li₂ (s ^ 2) := by
  have hB : s < s⁻¹ := hs.2.trans ((one_lt_inv₀ hs.1).2 hs.2)
  have he : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.1.ne'
  have hc : ContinuousOn (fun j => Li₂ (s * j)) (Icc s s⁻¹) := by
    refine continuousOn_Li₂.comp (by fun_prop) ?_
    intro j hj
    have hj0 := hs.1.trans_le hj.1
    have hh := mul_le_mul_of_nonneg_left hj.2 hs.1.le
    rw [he] at hh
    exact ⟨by linarith [mul_pos hs.1 hj0], hh⟩
  have hx (j : ℝ) (hj : j ∈ Ioo s s⁻¹) : s * j ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hs.1 (hs.1.trans hj.1), ?_⟩
    rw [← he]
    exact mul_lt_mul_of_pos_left hj.2 hs.1
  have hd (j : ℝ) (hj : j ∈ Ioo s s⁻¹) :
      HasDerivAt (fun j => Li₂ (s * j)) (-log (1 - s * j) / j) j := by
    refine ((hasDerivAt_Li₂' (hx j hj)).comp j ((hasDerivAt_id' j).const_mul s)).congr_deriv ?_
    field_simp [hs.1.ne', (hs.1.trans hj.1).ne']
  have hn (j : ℝ) (hj : j ∈ Ioo s s⁻¹) : 0 ≤ -log (1 - s * j) / j := by
    exact div_nonneg
      (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (hx j hj).2.le) (by linarith [(hx j hj).1])))
      (hs.1.trans hj.1).le
  simpa only [he, Li₂_one, pow_two] using i6_share_positive_primitive hB hc hd hn

private theorem i6_odds_integral_log_div {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun j => -log (1 - s / j) / j) (Ioo s s⁻¹) ∧
      (∫ j in Ioo s s⁻¹, -log (1 - s / j) / j) = π ^ 2 / 6 - Li₂ (s ^ 2) := by
  have hB : s < s⁻¹ := hs.2.trans ((one_lt_inv₀ hs.1).2 hs.2)
  have hx0 (j : ℝ) (hj : j ∈ Icc s s⁻¹) : 0 < j := hs.1.trans_le hj.1
  have hc : ContinuousOn (fun j => -Li₂ (s / j)) (Icc s s⁻¹) := by
    apply ContinuousOn.neg
    refine continuousOn_Li₂.comp
      (continuousOn_const.div continuousOn_id (fun j hj => (hx0 j hj).ne')) ?_
    intro j hj
    exact ⟨by linarith [div_pos hs.1 (hx0 j hj)], (div_le_one (hx0 j hj)).2 hj.1⟩
  have hx (j : ℝ) (hj : j ∈ Ioo s s⁻¹) : s / j ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs.1 (hs.1.trans hj.1), (div_lt_one (hs.1.trans hj.1)).2 hj.1⟩
  have hd (j : ℝ) (hj : j ∈ Ioo s s⁻¹) :
      HasDerivAt (fun j => -Li₂ (s / j)) (-log (1 - s / j) / j) j := by
    have h := (hasDerivAt_const j s).div (hasDerivAt_id' j) (hs.1.trans hj.1).ne'
    refine (((hasDerivAt_Li₂' (hx j hj)).comp j h).neg).congr_deriv ?_
    field_simp [hs.1.ne', (hs.1.trans hj.1).ne']
    ring
  have hn (j : ℝ) (hj : j ∈ Ioo s s⁻¹) : 0 ≤ -log (1 - s / j) / j := by
    exact div_nonneg
      (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (hx j hj).2.le) (by linarith [(hx j hj).1])))
      (hs.1.trans hj.1).le
  obtain ⟨hi, hv⟩ := i6_share_positive_primitive hB hc hd hn
  refine ⟨hi, ?_⟩
  rw [hv, div_self hs.1.ne', div_inv_eq_mul, ← pow_two, Li₂_one]
  ring

private theorem i6_odds_integral_dilog {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IntegrableOn (fun j => -log (1 + r * j) / j) (Ioo s s⁻¹) ∧
      (∫ j in Ioo s s⁻¹, -log (1 + r * j) / j) = dilogI (-r / s) - dilogI (-r * s) := by
  have hB : s < s⁻¹ := hs.2.trans ((one_lt_inv₀ hs.1).2 hs.2)
  have hx0 (j : ℝ) (hj : j ∈ uIcc s s⁻¹) : 0 < j := by
    rw [uIcc_of_le hB.le] at hj
    exact hs.1.trans_le hj.1
  have hi : IntervalIntegrable (fun j => -log (1 + r * j) / j) volume s s⁻¹ := by
    apply ContinuousOn.intervalIntegrable
    have hc : ContinuousOn (fun j => 1 + r * j) (uIcc s s⁻¹) := by fun_prop
    have he (j : ℝ) (hj : j ∈ uIcc s s⁻¹) : 1 + r * j ≠ 0 := by
      have := hx0 j hj
      positivity
    exact (hc.log he).neg.div continuousOn_id (fun j hj => (hx0 j hj).ne')
  have hd (j : ℝ) (hj : j ∈ uIcc s s⁻¹) :
      HasDerivAt (fun j => dilogI (-r * j)) (-log (1 + r * j) / j) j := by
    have hj0 := hx0 j hj
    have h := mul_pos hr hj0
    have hh : -r * j < 1 := by linarith only [h, neg_mul r j]
    have hn : -r * j ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr.ne') hj0.ne'
    refine ((hasDerivAt_dilogI_of_ne hh hn).comp j
      ((hasDerivAt_id' j).const_mul (-r))).congr_deriv ?_
    simp only [neg_mul, sub_neg_eq_add, mul_one]
    field_simp
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, div_eq_mul_inv]

/-- At fixed folded share, integrating the share measure gives its elementary moment. -/
theorem i6_integral_share_weight {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    IntegrableOn (fun q => 1 / (q * (1 - q))) (Ioo w (1 - w)) ∧
      (∫ q in Ioo w (1 - w), 1 / (q * (1 - q))) = i6DerivJ w := by
  let s := i6DerivOdds w
  have hs := i6_odds_bounds hw
  have hd (j : ℝ) (hj : j ∈ Ioo s s⁻¹) :
      HasDerivWithinAt i6OddsInv ((1 + j) ^ 2)⁻¹ (Ioo s s⁻¹) j :=
    (i6_oddsInv_hasDerivAt (hs.1.trans hj.1)).hasDerivWithinAt
  have he (j : ℝ) (hj : j ∈ Ioo s s⁻¹) :
      |((1 + j) ^ 2)⁻¹| • (1 / (i6OddsInv j * (1 - i6OddsInv j))) = 1 / j := by
    rw [smul_eq_mul, mul_one_div, i6_oddsInv_jac (hs.1.trans hj.1)]
  obtain ⟨hi, hv⟩ := i6_odds_integral_one hs
  rw [← i6_oddsInv_image hw]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
     (i6_oddsInv_injOn hs.1) _).mpr (hi.congr_fun (fun j hj => (he j hj).symm) measurableSet_Ioo),
     ?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (i6_oddsInv_injOn hs.1),
    setIntegral_congr_fun measurableSet_Ioo he, hv]
  rfl

/-- The share logarithmic fiber is evaluated, with absolute integrability. -/
theorem i6_integral_share_log {w h : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hh : 0 < h) :
    IntegrableOn (fun q => i6DerivQ w h q / (q * (1 - q))) (Ioo w (1 - w)) ∧
      (∫ q in Ioo w (1 - w), i6DerivQ w h q / (q * (1 - q))) = i6DerivQClosed w h := by
  let s := i6DerivOdds w
  let r := h / (h + 1)
  have hs := i6_odds_bounds hw
  have hr : 0 < r := by unfold r; positivity
  let k := 2 * log ((1 + s) / (h + 1))
  let f (j : ℝ) := log j / j + -log (1 - s / j) / j +
    -log (1 - s * j) / j + k * (1 / j) + 2 * (-log (1 + r * j) / j)
  have hd (j : ℝ) (hj : j ∈ Ioo s s⁻¹) :
      HasDerivWithinAt i6OddsInv ((1 + j) ^ 2)⁻¹ (Ioo s s⁻¹) j :=
    (i6_oddsInv_hasDerivAt (hs.1.trans hj.1)).hasDerivWithinAt
  have he (j : ℝ) (hj : j ∈ Ioo s s⁻¹) :
      |((1 + j) ^ 2)⁻¹| • (i6DerivQ w h (i6OddsInv j) / (i6OddsInv j * (1 - i6OddsInv j))) =
        f j := by
    rw [smul_eq_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc,
      i6_oddsInv_jac (hs.1.trans hj.1), i6_derivQ_subst hw hh hj]
    unfold f k s r
    ring
  obtain ⟨hi0, hv0⟩ := i6_odds_integral_one hs
  obtain ⟨hi1, hv1⟩ := i6_odds_integral_log hs
  obtain ⟨hi2, hv2⟩ := i6_odds_integral_log_div hs
  obtain ⟨hi3, hv3⟩ := i6_odds_integral_log_mul hs
  obtain ⟨hi4, hv4⟩ := i6_odds_integral_dilog hs hr
  have hi : IntegrableOn f (Ioo s s⁻¹) :=
    (((hi1.add hi2).add hi3).add (hi0.const_mul k)).add (hi4.const_mul 2)
  rw [← i6_oddsInv_image hw]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
     (i6_oddsInv_injOn hs.1) _).mpr (hi.congr_fun (fun j hj => (he j hj).symm) measurableSet_Ioo),
     ?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (i6_oddsInv_injOn hs.1),
    setIntegral_congr_fun measurableSet_Ioo he]
  unfold f
  have h4 := integral_add (((hi1.add hi2).add hi3).add (hi0.const_mul k)) (hi4.const_mul 2)
  have h3 := integral_add ((hi1.add hi2).add hi3) (hi0.const_mul k)
  have h2 := integral_add (hi1.add hi2) hi3
  have h1 := integral_add hi1 hi2
  simp only [Pi.add_apply] at h4 h3 h2 h1
  dsimp only [s] at *
  rw [h4, h3, h2, h1, integral_const_mul, integral_const_mul, hv0, hv1, hv2, hv3, hv4]
  unfold i6DerivQClosed i6DerivJ k
  change _ = 2 * (π ^ 2 / 6 - Li₂ (s ^ 2)) + 2 * (-2 * log s) *
    log ((1 + s) / (h + 1)) + 2 * (dilogI (-r / s) - dilogI (-r * s))
  ring

end QED.ThreeLoopE
