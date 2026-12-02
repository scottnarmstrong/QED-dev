/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronSlopes

/-!
# Logarithmic derivatives of the four affine endpoints

At c = x(1-x), the quadratic endpoint of the third factor splits into
f+x and f+1-x. All intercepts have the same logarithmic derivative.
-/

public section

open Real Set Filter Topology QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The positive factor multiplying the common affine intercept. -/
@[expose] def i3eInterceptFactor (c e : ℝ) : I3eElectronFactor → ℝ
  | .a => 1
  | .b => c + e
  | .c => 1
  | .d => c + e + e ^ 2

/-- The intercept of the compact affine factor. -/
@[expose] noncomputable def i3eElectronIntercept (c e f : ℝ) (k : I3eElectronFactor) : ℝ :=
  (i3eInterceptFactor c e k) * (i3VDel c e f / e)

/-- The value of the affine factor at its second endpoint. -/
@[expose] def i3eElectronEnd (c e f : ℝ) : I3eElectronFactor → ℝ
  | .a => c + f
  | .b => i3VDel c e f
  | .c => c + f + f ^ 2
  | .d => (1 + e + f) * i3VDel c e f

/-- The logarithmic second-endpoint derivatives in the third electron variable. -/
@[expose] noncomputable def i3eElectronEndRate (x e f : ℝ) : I3eElectronFactor → ℝ
  | .a => (x * (1 - x) + f)⁻¹
  | .b => (f + (x * (1 - x)) * e / (x * (1 - x) + e))⁻¹
  | .c => (f + x)⁻¹ + (f + (1 - x))⁻¹
  | .d => (1 + e + f)⁻¹ + (f + (x * (1 - x)) * e / (x * (1 - x) + e))⁻¹

/-- The intercept is positive throughout the electron domain. -/
theorem i3eElectronIntercept_pos {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (k : I3eElectronFactor) : 0 < i3eElectronIntercept c e f k := by
  have h : 0 < i3VDel c e f := by unfold i3VDel; positivity
  unfold i3eElectronIntercept
  apply mul_pos _ (div_pos h he)
  cases k <;> simp only [i3eInterceptFactor] <;> positivity

/-- All four second-endpoint values are positive. -/
theorem i3eElectronEnd_pos {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (k : I3eElectronFactor) : 0 < i3eElectronEnd c e f k := by
  have h : 0 < i3VDel c e f := by unfold i3VDel; positivity
  cases k <;> simp only [i3eElectronEnd] <;> positivity

/-- The endpoint is the intercept times one plus the normalized slope. -/
theorem i3eElectronEnd_eq {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (k : I3eElectronFactor) :
    i3eElectronIntercept c e f k * (1 + i3eElectronSlope c e f k) =
      i3eElectronEnd c e f k := by
  have hδ : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have ha : 0 < c + e + e ^ 2 := by positivity
  cases k <;> simp only [i3eElectronIntercept, i3eInterceptFactor, i3eElectronEnd,
    i3eElectronSlope] <;> field_simp [he.ne', hδ.ne', ha.ne', (add_pos hc he).ne'] <;>
    (try unfold i3VDel) <;> ring

/-- Positivity of the normalized endpoint. -/
theorem i3eElectron_one_add_slope_pos {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (k : I3eElectronFactor) : 0 < 1 + i3eElectronSlope c e f k :=
  pos_of_mul_pos_right ((i3eElectronEnd_eq hc he hf k) ▸ i3eElectronEnd_pos hc he hf k)
    (i3eElectronIntercept_pos hc he hf k).le

/-- Logarithmic derivative of the positive determinant. -/
theorem hasDerivAt_i3e_delta_log {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    HasDerivAt (fun y => log (i3VDel c e y)) (f + c * e / (c + e))⁻¹ f := by
  have hd : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have h := (hasDerivAt_i3e_delta c e f).log hd.ne'
  refine h.congr_deriv ?_
  rw [i3e_delta_factor (add_pos hc he).ne', div_mul_eq_div_div,
    div_self (add_pos hc he).ne', one_div]

/-- Every intercept has the same logarithmic derivative. -/
theorem hasDerivAt_i3eElectronIntercept_log {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (k : I3eElectronFactor) :
    HasDerivAt (fun y => log (i3eElectronIntercept c e y k))
      (f + c * e / (c + e))⁻¹ f := by
  have hg := hasDerivAt_i3e_delta_log hc he hf
  let a := i3eInterceptFactor c e k
  have ha : 0 < a := by
    unfold a
    cases k <;> simp only [i3eInterceptFactor] <;> positivity
  have h := (hg.sub_const (log e)).const_add (log a)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hf] with y hy
  have hδ : 0 < i3VDel c e y := by unfold i3VDel; positivity
  change log (a * (i3VDel c e y / e)) = log a + (log (i3VDel c e y) - log e)
  rw [log_mul ha.ne' (div_pos hδ he).ne', log_div hδ.ne' he.ne']

/-- The split second endpoints have logarithmic derivatives over the electron alphabet. -/
theorem hasDerivAt_i3eElectronEnd_log {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (k : I3eElectronFactor) :
    HasDerivAt (fun y => log (i3eElectronEnd (x * (1 - x)) e y k))
      (i3eElectronEndRate x e f k) f := by
  let c := x * (1 - x)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hId := hasDerivAt_id f
  cases k
  · have h := (hId.const_add c).log (add_pos hc hf).ne'
    simpa only [i3eElectronEnd, i3eElectronEndRate, id_eq, one_div, c] using h
  · exact hasDerivAt_i3e_delta_log hc he hf
  · have hx₀ : 0 < x := hx.1
    have hy₀ : 0 < 1 - x := sub_pos.mpr hx.2
    have h₁ := (hId.add_const x).log (add_pos hf hx₀).ne'
    have h₂ := (hId.add_const (1 - x)).log (add_pos hf hy₀).ne'
    have h := h₁.add h₂
    change HasDerivAt (fun y => log (c + y + y ^ 2))
      ((f + x)⁻¹ + (f + (1 - x))⁻¹) f
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id_eq, one_div]
    · filter_upwards [lt_mem_nhds hf] with y hy
      change log (c + y + y ^ 2) = log (y + x) + log (y + (1 - x))
      rw [← log_mul (add_pos hy hx₀).ne' (add_pos hy hy₀).ne']
      congr 1
      unfold c
      ring
  · have h₁ := (hId.const_add (1 + e)).log (by change 1 + e + f ≠ 0; positivity)
    have h := h₁.add (hasDerivAt_i3e_delta_log hc he hf)
    change HasDerivAt (fun y => log ((1 + e + y) * i3VDel c e y))
      ((1 + e + f)⁻¹ + (f + c * e / (c + e))⁻¹) f
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id_eq, one_div]
    · filter_upwards [lt_mem_nhds hf] with y hy
      have hδ : 0 < i3VDel c e y := by unfold i3VDel; positivity
      change log ((1 + e + y) * i3VDel c e y) = log (1 + e + y) + log (i3VDel c e y)
      rw [log_mul (by positivity) hδ.ne']

/-- The derivative rate of the normalized second endpoint. -/
theorem i3eElectron_one_add_slope_rate {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (k : I3eElectronFactor) :
    let c := x * (1 - x)
    let t := i3eElectronSlope c e f k
    t * i3eElectronSlopeRate c e f k / (1 + t) =
      i3eElectronEndRate x e f k - (f + c * e / (c + e))⁻¹ := by
  let c := x * (1 - x)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hs := ((hasDerivAt_i3eElectronSlope hc he hf hne k).const_add 1).log
    (i3eElectron_one_add_slope_pos hc he hf k).ne'
  have hend := hasDerivAt_i3eElectronEnd_log hx he hf k
  have hint := hasDerivAt_i3eElectronIntercept_log hc he hf k
  have heq : (fun y => log (1 + i3eElectronSlope c e y k)) =ᶠ[𝓝 f]
      ((fun y => log (i3eElectronEnd c e y k)) -
        fun y => log (i3eElectronIntercept c e y k)) := by
    filter_upwards [lt_mem_nhds hf] with y hy
    simp only [Pi.sub_apply]
    rw [← i3eElectronEnd_eq hc he hy k,
      log_mul (i3eElectronIntercept_pos hc he hy k).ne'
        (i3eElectron_one_add_slope_pos hc he hy k).ne', add_sub_cancel_left]
  exact hs.unique ((hend.sub hint).congr_of_eventuallyEq heq)

end QED.ThreeLoopE
