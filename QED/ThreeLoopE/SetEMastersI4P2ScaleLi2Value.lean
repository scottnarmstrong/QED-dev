/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleLi2ByParts
public import QED.ThreeLoopE.SetEMastersI4P2ScaleMixedValue
public import QED.ThreeLoopE.SetEMastersI4P2ScaleAtZeroPole
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic

/-!
# Set (e), master I₄: the closed dilogarithm scale value

The scale derivative of the photon ratio gives three simple poles.
Evaluating the products from integration by parts gives a definite
trilogarithmic expression, including the scale pole at zero.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The definite integral of the test logarithm times a normalized affine logarithm. -/
noncomputable def i4ScaleTestProductValue (e a q : ℝ) : ℝ :=
  if e = 0 then
    if q = 0 then i4Trilog a else i4ScaleMixedLogPoleValue a q
  else
    if q = 0 then i4ScaleLogProductZeroValue (1 / e) a
    else i4ScaleAffineProductValue (1 / e) a q

private theorem i4_scale_test_pole_param {e : ℝ} (he : e < 0 ∨ 1 < e) : 1 / e < 1 := by
  rcases he with h | h
  · exact (div_neg_of_pos_of_neg zero_lt_one h).trans zero_lt_one
  · exact (div_lt_one (zero_lt_one.trans h)).2 h

private theorem i4_scale_test_pole_ne {e s : ℝ} (he : e < 0 ∨ 1 < e) (hs : s ∈ Icc 0 1) :
    s - e ≠ 0 := by
  apply sub_ne_zero.mpr
  rcases he with h | h
  · exact (h.trans_le hs.1).ne'
  · exact (hs.2.trans_lt h).ne

/-- The test logarithm times an affine logarithm is integrable at all the indicated poles. -/
theorem i4_scale_test_product {e a q : ℝ} (ha : a < 1)
    (he : e = 0 ∨ e < 0 ∨ 1 < e) (hq : q = 0 ∨ q < 0 ∨ 1 < q) :
    let F (s : ℝ) := i4ScaleTestLog e s * log (1 - a * s) / (s - q)
    IntegrableOn F (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, F s) = i4ScaleTestProductValue e a q := by
  dsimp only
  have hC (a : ℝ) (ha : a < 1) : ContinuousOn (fun s => a * dilogKer (a * s)) (Icc 0 1) :=
    (continuousOn_dilogKer.comp (by fun_prop)
      (fun s hs => i4_scale_mul_lt_one ha hs)).const_mul a
  have hE (s : ℝ) (hs : s ∈ Ioo 0 1) :
      a * dilogKer (a * s) = log (1 - a * s) / s := by
    by_cases h : a = 0
    · simp [h]
    unfold dilogKer
    rw [ite_eq_right (mul_ne_zero h hs.1.ne')]
    field_simp
  have intLog {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
      IntegrableOn (fun s => log s * g s) (Ioo 0 1) := by
    have hh : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    have hi := intervalIntegral.intervalIntegrable_log'.continuousOn_mul hh
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
    simpa only [mul_comm] using hi
  rcases he with rfl | he
  · simp only [i4ScaleTestLog, i4ScaleTestProductValue, ite_true]
    rcases hq with rfl | hq
    · simp only [sub_zero, ite_true]
      refine ⟨(intLog (hC a ha)).congr_fun ?_ measurableSet_Ioo,
        i4_scale_log_log_div_value ha⟩
      intro s hs
      dsimp only
      rw [hE s hs, mul_div_assoc]
    · have hq0 : q ≠ 0 := by rcases hq with hq | hq <;> linarith
      rw [ite_eq_right hq0]
      have hc : ContinuousOn (fun s => log (1 - a * s) / (s - q)) (Icc 0 1) :=
        (i4_continuousOn_scale_log ha).div (by fun_prop) fun _ hs => i4_scale_test_pole_ne hq hs
      exact ⟨by simpa only [mul_div_assoc] using intLog hc, i4_scale_mixed_nonzero_pole_value ha hq⟩
  · have he0 : e ≠ 0 := by rcases he with he | he <;> linarith
    have hc := i4_continuousOn_scale_log (i4_scale_test_pole_param he)
    simp only [i4ScaleTestLog, i4ScaleTestProductValue, ite_eq_right he0]
    rcases hq with rfl | hq
    · simp only [sub_zero, ite_true]
      have hi := ((hc.mul (hC a ha)).integrableOn_compact
        (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
      refine ⟨hi.congr_fun ?_ measurableSet_Ioo, i4_scale_log_product_zero_value
        (i4_scale_test_pole_param he) ha⟩
      intro s hs
      simp only [Pi.mul_apply]
      rw [hE s hs, mul_div_assoc]
    · have hq0 : q ≠ 0 := by rcases hq with hq | hq <;> linarith
      rw [ite_eq_right hq0]
      have hh := (hc.mul (i4_continuousOn_scale_log ha)).div
        (by fun_prop : ContinuousOn (fun s : ℝ => s - q) (Icc 0 1))
        (fun _ hs => i4_scale_test_pole_ne hq hs)
      exact ⟨(hh.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self,
        i4_scale_affine_product_value (i4_scale_test_pole_param he) ha hq⟩

private theorem i4_scale_complement_value {z p e q : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (he : e = 0 ∨ e < 0 ∨ 1 < e) (hq : q = 0 ∨ q < 0 ∨ 1 < q) :
    let d := 1 - z * (1 - z) / p
    let F (s : ℝ) := i4ScaleTestLog e s * i4P2ScaleL z p s / (s - q)
    IntegrableOn F (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, F s) =
      i4ScaleTestProductValue e z q + i4ScaleTestProductValue e (1 - z) q -
        i4ScaleTestProductValue e d q := by
  dsimp only
  let d := 1 - z * (1 - z) / p
  let f (a s : ℝ) := i4ScaleTestLog e s * log (1 - a * s) / (s - q)
  have hc : 1 - z < 1 := sub_lt_self 1 hz.1
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  obtain ⟨h₁, e₁⟩ := i4_scale_test_product hz.2 he hq
  obtain ⟨h₂, e₂⟩ := i4_scale_test_product hc he hq
  obtain ⟨h₃, e₃⟩ := i4_scale_test_product hd he hq
  have eF : (fun s => i4ScaleTestLog e s * i4P2ScaleL z p s / (s - q)) =
      f z + f (1 - z) - f d := by
    funext s
    simp only [Pi.add_apply, Pi.sub_apply, f, i4P2ScaleL, d]
    ring
  rw [eF]
  refine ⟨(h₁.add h₂).sub h₃, ?_⟩
  calc
    _ = ((∫ s in Ioo (0 : ℝ) 1, f z s) + ∫ s in Ioo (0 : ℝ) 1, f (1 - z) s) -
          ∫ s in Ioo (0 : ℝ) 1, f d s :=
      (integral_sub (h₁.add h₂) h₃).trans
        (congrArg (· - (∫ s in Ioo (0 : ℝ) 1, f d s)) (integral_add h₁ h₂))
    _ = _ := by unfold f; rw [e₁, e₂, e₃]

/-- The integrated product of the test logarithm and the affine log complement. -/
noncomputable def i4ScaleComplementPoleValue (z p e q : ℝ) : ℝ :=
  let d := 1 - z * (1 - z) / p
  i4ScaleTestProductValue e z q + i4ScaleTestProductValue e (1 - z) q -
    i4ScaleTestProductValue e d q

/-- The definite dilogarithm integral at the chosen pole. -/
noncomputable def i4ScaleDilogPoleValue (z p e : ℝ) : ℝ :=
  let d := 1 - z * (1 - z) / p
  let V := i4ScaleComplementPoleValue z p e
  i4ScaleTestLog e 1 * Li₂ (i4P2ScaleRatio z p 1) + V 0 + V (1 / p) -
    (if d = 0 then 0 else V (1 / d))

private theorem i4_scale_recip_pole {a : ℝ} (ha : a < 1) (h0 : a ≠ 0) :
    1 / a < 0 ∨ 1 < 1 / a := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact Or.inl (div_neg_of_pos_of_neg zero_lt_one h)
  · exact Or.inr ((lt_div_iff₀ h).2 (by simpa using ha))

private theorem i4_scale_neg_div_affine {a s : ℝ} (ha : a ≠ 0) :
    -a / (1 - a * s) = 1 / (s - 1 / a) := by
  have e : 1 - a * s = -a * (s - 1 / a) := by field_simp; ring
  rw [e]
  simpa only [mul_one] using mul_div_mul_left 1 (s - 1 / a) (neg_ne_zero.mpr ha)

theorem i4_scale_dilog_pole_value {z p e : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (he : e = 0 ∨ e < 0 ∨ 1 < e) :
    (∫ s in Ioo (0 : ℝ) 1, Li₂ (i4P2ScaleRatio z p s) / (s - e)) =
      i4ScaleDilogPoleValue z p e := by
  let d := 1 - z * (1 - z) / p
  let f (q s : ℝ) := i4ScaleTestLog e s * i4P2ScaleL z p s / (s - q)
  let g (s : ℝ) := if d = 0 then 0 else f (1 / d) s
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  obtain ⟨h₁, v₁⟩ := i4_scale_complement_value hz hp he (q := 0) (Or.inl rfl)
  obtain ⟨h₂, v₂⟩ := i4_scale_complement_value hz hp he (Or.inr (i4_scale_recip_pole hp.2 hp.1.ne'))
  have hg : IntegrableOn g (Ioo 0 1) ∧
      (∫ s in Ioo (0 : ℝ) 1, g s) =
        if d = 0 then 0 else i4ScaleComplementPoleValue z p e (1 / d) := by
    by_cases hh : d = 0
    · simp [g, hh]
    · have h := i4_scale_complement_value hz hp he (Or.inr (i4_scale_recip_pole hd hh))
      simpa only [g, ite_eq_right hh, i4ScaleComplementPoleValue, f, d] using h
  rw [i4_scale_dilog_pole_by_parts hz hp he]
  have eF : (fun s => i4ScaleTestLog e s * i4P2ScaleL z p s *
          (1 / s - p / (1 - p * s) + d / (1 - d * s))) = f 0 + f (1 / p) - g := by
    funext s
    simp only [Pi.add_apply, Pi.sub_apply, f, sub_zero, g]
    have e₁ := i4_scale_neg_div_affine (s := s) hp.1.ne'
    by_cases hh : d = 0
    · rw [ite_eq_left hh, hh, zero_div]
      linear_combination (i4ScaleTestLog e s * i4P2ScaleL z p s) * e₁
    · rw [ite_eq_right hh]
      have e₂ := i4_scale_neg_div_affine (s := s) hh
      linear_combination (i4ScaleTestLog e s * i4P2ScaleL z p s) * (e₁ - e₂)
  rw [eF]
  have eI : (∫ s in Ioo (0 : ℝ) 1, (f 0 + f (1 / p) - g) s) =
      ((∫ s in Ioo (0 : ℝ) 1, f 0 s) + ∫ s in Ioo (0 : ℝ) 1, f (1 / p) s) -
        ∫ s in Ioo (0 : ℝ) 1, g s :=
    (integral_sub (h₁.add h₂) hg.1).trans
      (congrArg (· - (∫ s in Ioo (0 : ℝ) 1, g s)) (integral_add h₁ h₂))
  rw [eI, hg.2]
  unfold f
  rw [v₁, v₂, i4ScaleDilogPoleValue]
  unfold i4ScaleComplementPoleValue
  dsimp only
  ring

end QED.ThreeLoopE

end
