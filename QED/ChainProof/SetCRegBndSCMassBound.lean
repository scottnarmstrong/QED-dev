/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSCMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The centered mass counterterm

A one-sided quadratic bound on the heavy logarithm gives a uniform estimate
on its difference from the light mass integral.
-/

public section

open Real Set MeasureTheory

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit

private theorem light_mass_log_bounds {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let l := ∫ x in (0 : ℝ)..1, (1 + x) * Real.log (ladderInnerMass 1 a x);
    -(5 / 2) ≤ l ∧ l ≤ 0 := by
  let f := fun x : ℝ => (1 + x) * Real.log (ladderInnerMass 1 a x)
  have hi : IntervalIntegrable f volume 0 1 := intervalIntegrable_mul_logMass ha (by fun_prop)
  have hm {x : ℝ} (hx : x ∈ Icc 0 1) :
      x ^ 2 ≤ ladderInnerMass 1 a x ∧ ladderInnerMass 1 a x ≤ 1 := by
    have hax : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
    have hdx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hx2 : x ^ 2 ≤ x := by
      rw [pow_two]
      exact mul_le_of_le_one_right hx.1 hx.2
    simp only [ladderInnerMass, one_pow, mul_one]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hdx (sq_nonneg _)),
      calc
        _ ≤ x + (1 - x) * 1 := add_le_add hx2 (mul_le_mul_of_nonneg_left hax hdx)
        _ = _ := by ring⟩
  have h₀ : IntervalIntegrable (fun x : ℝ => (1 + x) * Real.log (ladderInnerMass 1 0 x))
      volume 0 1 := by
    have e : (fun x : ℝ => (1 + x) * Real.log (ladderInnerMass 1 0 x)) =
        fun x => Real.log x * (2 * (1 + x)) := by
      funext x
      simp only [ladderInnerMass, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, add_zero,
        Real.log_pow, Nat.cast_ofNat]
      ring
    rw [e]
    exact intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by fun_prop)
  refine ⟨?_, ?_⟩
  · have hh := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one h₀ hi
      (fun x hx => ?_)
    · have h := integral_one_add_mul_log_sq
      simp only [one_mul] at h
      rw [h] at hh
      simpa only [neg_div] using hh
    · have hmass : ladderInnerMass 1 0 x = x ^ 2 := by simp [ladderInnerMass]
      rw [hmass]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (sq_pos_of_pos hx.1)
        (hm (Ioo_subset_Icc_self hx)).1) (by linarith only [hx.1])
  · have hh := intervalIntegral.integral_mono_on zero_le_one hi
      (intervalIntegrable_const (c := (0 : ℝ))) fun x hx =>
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hx.1])
          (Real.log_nonpos (ladderInnerMass_pos one_pos ha hx).le (hm hx).2)
    simpa only [intervalIntegral.integral_zero] using hh

private theorem heavy_mass_log_bounds {b : ℝ} (hb : 1 ≤ b) :
    let l := (∫ x in (0 : ℝ)..1, (1 + x) * Real.log (ladderInnerMass 1 b x)) - 3 * Real.log b;
    -2 ≤ l ∧ l ≤ -(1 / 4) := by
  have hb₀ := zero_lt_one.trans_le hb
  let g := fun x : ℝ => (1 + x) * (Real.log (ladderInnerMass 1 b x) - 2 * Real.log b)
  have hw : Continuous (fun x : ℝ => 1 + x) := by fun_prop
  have hc : IntervalIntegrable (fun x : ℝ => (1 + x) * (2 * Real.log b)) volume 0 1 :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have hg : IntervalIntegrable g volume 0 1 := by
    apply ((intervalIntegrable_mul_logMass hb₀ hw).sub hc).congr
    intro x _
    dsimp only [g]
    ring
  have he : (∫ x in (0 : ℝ)..1, g x) =
      (∫ x in (0 : ℝ)..1, (1 + x) * Real.log (ladderInnerMass 1 b x)) - 3 * Real.log b := by
    simp_rw [g, mul_sub]
    rw [intervalIntegral.integral_sub (intervalIntegrable_mul_logMass hb₀ hw) hc,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  rw [← he]
  have hi : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
    have h : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    simpa only [sub_self, sub_zero] using h.symm.comp_sub_left (1 : ℝ)
  constructor
  · have hl := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hi.const_mul 2) hg
      (fun x hx => ?_)
    · rwa [intervalIntegral.integral_const_mul, integral_log_one_sub_unit,
        mul_neg_one] at hl
    · have hd := sub_pos.mpr hx.2
      have hh := Real.log_le_log hd
        (le_add_of_nonneg_right (div_nonneg (sq_nonneg x) (sq_nonneg b)))
      have hlog := Real.log_nonpos hd.le (by linarith only [hx.1] : 1 - x ≤ 1)
      change 2 * Real.log (1 - x) ≤ g x
      dsimp only [g]
      rw [log_mass_eq hb₀ (Ioo_subset_Icc_self hx), add_sub_cancel_left]
      exact (mul_le_mul_of_nonpos_right (by linarith only [hx.2] : 1 + x ≤ 2) hlog).trans
        (mul_le_mul_of_nonneg_left hh (by linarith only [hx.1]))
  · have hp : IntervalIntegrable (fun x : ℝ => x ^ 3 - x) volume 0 1 :=
      (show Continuous (fun x : ℝ => x ^ 3 - x) by fun_prop).intervalIntegrable _ _
    have hl := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg hp
      (fun x hx => ?_)
    · rw [intervalIntegral.integral_sub (continuous_pow 3 |>.intervalIntegrable 0 1)
        intervalIntegral.intervalIntegrable_id, integral_pow, integral_id] at hl
      norm_num at hl ⊢
      exact hl
    · have hd := sub_pos.mpr hx.2
      have hsq : 1 ≤ b ^ 2 := one_le_pow₀ hb
      have hh := Real.log_le_sub_one_of_pos
        (add_pos_of_pos_of_nonneg hd (div_nonneg (sq_nonneg x) (sq_nonneg b)))
      have hx2 := div_le_self (sq_nonneg x) hsq
      have hbound : Real.log (1 - x + x ^ 2 / b ^ 2) ≤ x ^ 2 - x := by linarith only [hh, hx2]
      change g x ≤ x ^ 3 - x
      dsimp only [g]
      rw [log_mass_eq hb₀ (Ioo_subset_Icc_self hx), add_sub_cancel_left]
      exact (mul_le_mul_of_nonneg_left hbound (by linarith only [hx.1])).trans_eq (by ring)

/-- The centered on-shell mass subtraction is uniformly bounded in both regulators. -/
theorem abs_scMassCt_sub_log_le {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    |scMassCt a b - 3 * Real.log b| ≤ 9 / 4 := by
  obtain ⟨h₁, h₂⟩ := light_mass_log_bounds ha ha1
  obtain ⟨h₃, h₄⟩ := heavy_mass_log_bounds hb
  simp only [one_mul, scMassCt_eq ha (zero_lt_one.trans_le hb)]
  exact abs_le.2 ⟨by linarith only [h₂, h₃], by linarith only [h₁, h₄]⟩

/-- The centered bound decays in the spectral mass after multiplication by the mass derivative. -/
theorem abs_scMassCt_mul_vpInsertW_sub_le {a b T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : 4 ≤ T) :
    |scMassCt a b * vpInsertW T (a ^ 2) (b ^ 2) -
      3 * Real.log b * vpInsertW T (a ^ 2) (b ^ 2)| ≤ 9 / 2 / √T := by
  have ht : 0 < T := by linarith only [hT]
  have hs : 0 < √T := Real.sqrt_pos.2 ht
  have hs2 : 2 ≤ √T := by
    have := Real.sq_sqrt ht.le
    nlinarith only [hT, this, hs]
  rw [← sub_mul, abs_mul]
  calc
    _ ≤ (9 / 4) * (4 / T) := mul_le_mul (abs_scMassCt_sub_log_le ha ha1 hb)
      (abs_vpInsertW_le_four ha (ha1.trans hb) ht) (abs_nonneg _) (by norm_num)
    _ ≤ 9 / 2 / √T := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht hs]
      calc
        _ ≤ 9 / 2 * (√T) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hs2 hs.le]
        _ = _ := by rw [Real.sq_sqrt ht.le]

end QED.ChainProof.SetCRegDisp
