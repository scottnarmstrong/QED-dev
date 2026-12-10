/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleBasis
import QED.Polylog.ParamHPL

/-!
# Set (e), master I₄: integrating quadratic polynomials in scale logarithms

A scale logarithm is either constant, `log s`, or a normalized affine
logarithm. The integral of a product of two linear combinations is
obtained by distributing and using the simple-pole values.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- The factors occurring in the scale polynomials. -/
inductive I4ScaleLogLetter
  | one
  | scale
  | affine (a : ℝ)

/-- The function represented by a scale-logarithm factor. -/
noncomputable def i4ScaleLogLetterFun : I4ScaleLogLetter → ℝ → ℝ
  | .one => fun _ => 1
  | .scale => log
  | .affine a => fun s => log (1 - a * s)

/-- Affine factors with coefficient below one are positive on the unit interval. -/
def i4ScaleLogLetterValid : I4ScaleLogLetter → Prop
  | .affine a => a < 1
  | _ => True

/-- The integral of two factors against a single affine denominator. -/
noncomputable def i4ScaleLogPairValue (a : ℝ) : I4ScaleLogLetter → I4ScaleLogLetter → ℝ
  | .one, .one => i4ScaleInvValue a
  | .one, .scale | .scale, .one => i4ScaleLogValue a
  | .one, .affine b | .affine b, .one => i4ScaleMixedValue a b
  | .scale, .scale => i4ScaleSqValue a
  | .scale, .affine b | .affine b, .scale => i4ScaleSqMixedValue a b
  | .affine b, .affine c => i4ScaleSqAffineValue a b c

private theorem i4_scale_log_pair_integrable {a : ℝ} (ha : a < 1) {u v : I4ScaleLogLetter}
    (hu : i4ScaleLogLetterValid u) (hv : i4ScaleLogLetterValid v) :
    IntegrableOn (fun s => i4ScaleLogLetterFun u s * i4ScaleLogLetterFun v s / (1 - a * s))
      (Ioo 0 1) := by
  apply i4_scale_integrableOn_div ha
  have hL : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hi {b : ℝ} (hb : b < 1) : IntegrableOn (fun s => log (1 - b * s)) (Ioo 0 1) :=
    ((i4_continuousOn_scale_log hb).integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hm {b : ℝ} (hb : b < 1) :
      IntegrableOn (fun s => log s * log (1 - b * s)) (Ioo 0 1) := by
    have h : ContinuousOn (fun s => log (1 - b * s)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact i4_continuousOn_scale_log hb
    have hh := hL.continuousOn_mul h
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
    simpa only [mul_comm] using hh
  have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hL
  have hs : IntegrableOn (fun s : ℝ => log s * log s) (Ioo 0 1) := by
    simpa only [sq_abs, ← pow_two] using QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 2
  cases u <;> cases v
  · simpa only [i4ScaleLogLetterFun, one_mul] using hc
  · simpa only [i4ScaleLogLetterFun, one_mul] using hl
  · simpa only [i4ScaleLogLetterFun, one_mul] using hi hv
  · simpa only [i4ScaleLogLetterFun, mul_one] using hl
  · exact hs
  · exact hm hv
  · simpa only [i4ScaleLogLetterFun, mul_one] using hi hu
  · simpa only [i4ScaleLogLetterFun, mul_comm] using hm hu
  · have hh := (i4_continuousOn_scale_log hu).mul (i4_continuousOn_scale_log hv)
    exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem i4_scale_log_pair_value {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0)
    {u v : I4ScaleLogLetter} (hu : i4ScaleLogLetterValid u) (hv : i4ScaleLogLetterValid v) :
    (∫ s in Ioo (0 : ℝ) 1, i4ScaleLogLetterFun u s * i4ScaleLogLetterFun v s / (1 - a * s)) =
      i4ScaleLogPairValue a u v := by
  cases u <;> cases v
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, one_mul, one_div] using
      i4_scale_inv_value ha
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, one_mul] using i4_scale_log_value ha
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, one_mul] using i4_scale_mixed_value ha hv
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, mul_one] using i4_scale_log_value ha
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, ← pow_two] using
      i4_integral_scale_sq_value ha ha0
  · exact i4_integral_scale_sq_mixed_value ha ha0 hv
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, mul_one] using i4_scale_mixed_value ha hu
  · simpa only [i4ScaleLogLetterFun, i4ScaleLogPairValue, mul_comm] using
      i4_integral_scale_sq_mixed_value ha ha0 hu
  · exact i4_integral_scale_sq_affine_value ha ha0 hu hv

/-- A linear combination of scale logarithms. -/
noncomputable def i4ScaleLin (u : List (ℝ × I4ScaleLogLetter)) (s : ℝ) : ℝ :=
  (u.map fun t => t.1 * i4ScaleLogLetterFun t.2 s).sum

/-- The evaluated integral of the product of two linear combinations. -/
noncomputable def i4ScaleLinProdValue (a : ℝ) (u v : List (ℝ × I4ScaleLogLetter)) : ℝ :=
  (u.map fun t => (v.map fun w => (t.1 * w.1) * i4ScaleLogPairValue a t.2 w.2).sum).sum

private theorem i4_scale_lin_aux {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0)
    (t : ℝ × I4ScaleLogLetter) (v : List (ℝ × I4ScaleLogLetter))
    (ht : i4ScaleLogLetterValid t.2) (hv : ∀ w ∈ v, i4ScaleLogLetterValid w.2) :
    let f (s : ℝ) := t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleLin v s / (1 - a * s)
    IntegrableOn f (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdValue a [t] v := by
  induction v with
  | nil => simp [i4ScaleLin, i4ScaleLinProdValue]
  | cons w v ih =>
    dsimp only
    obtain ⟨hi, hI⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    let g (s : ℝ) := i4ScaleLogLetterFun t.2 s * i4ScaleLogLetterFun w.2 s / (1 - a * s)
    let f (s : ℝ) := t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleLin v s / (1 - a * s)
    have hw := hv w (by simp)
    have hg : IntegrableOn g (Ioo 0 1) := i4_scale_log_pair_integrable ha ht hw
    have he : (fun s => t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleLin (w :: v) s / (1 - a * s)) =
        fun s => (t.1 * w.1) * g s + f s := by
      funext s
      simp only [i4ScaleLin, List.map_cons, List.sum_cons, g, f]
      ring
    rw [he]
    refine ⟨(hg.const_mul _).add hi, ?_⟩
    rw [integral_add (hg.const_mul _) hi, integral_const_mul]
    change (t.1 * w.1) * (∫ s in Ioo (0 : ℝ) 1, g s) + (∫ s in Ioo (0 : ℝ) 1, f s) = _
    have ee : ∫ s in Ioo (0 : ℝ) 1, g s = i4ScaleLogPairValue a t.2 w.2 :=
      i4_scale_log_pair_value ha ha0 ht hw
    rw [ee, show (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdValue a [t] v from hI]
    simp [i4ScaleLinProdValue]

/-- Integrability and evaluation of the product of two linear combinations. -/
theorem i4_scale_lin_prod_value {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0)
    (u v : List (ℝ × I4ScaleLogLetter))
    (hu : ∀ t ∈ u, i4ScaleLogLetterValid t.2)
    (hv : ∀ t ∈ v, i4ScaleLogLetterValid t.2) :
    let f (s : ℝ) := i4ScaleLin u s * i4ScaleLin v s / (1 - a * s)
    IntegrableOn f (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdValue a u v := by
  induction u with
  | nil => simp [i4ScaleLin, i4ScaleLinProdValue]
  | cons t u ih =>
    dsimp only
    obtain ⟨hi, hI⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    obtain ⟨hj, hJ⟩ := i4_scale_lin_aux ha ha0 t v (hu t (by simp)) hv
    let f (s : ℝ) := i4ScaleLin u s * i4ScaleLin v s / (1 - a * s)
    let g (s : ℝ) := t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleLin v s / (1 - a * s)
    have he : (fun s => i4ScaleLin (t :: u) s * i4ScaleLin v s / (1 - a * s)) =
        (fun s => g s + f s) := by
      funext s
      simp only [i4ScaleLin, List.map_cons, List.sum_cons, g, f]
      ring
    rw [he]
    refine ⟨hj.add hi, ?_⟩
    rw [integral_add hj hi]
    change (∫ s in Ioo (0 : ℝ) 1, g s) + (∫ s in Ioo (0 : ℝ) 1, f s) = _
    rw [show (∫ s in Ioo (0 : ℝ) 1, g s) = i4ScaleLinProdValue a [t] v from hJ,
      show (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdValue a u v from hI]
    simp [i4ScaleLinProdValue]

end QED.ThreeLoopE

end
