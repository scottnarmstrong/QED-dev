/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3EndpointNormalize

/-!
# Factored slopes of the electron endpoint functions

The affine slopes in the two-photon formula and the four differences
used in its moment table have simple rational logarithmic derivatives.
-/

public section

open QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The four affine factors in the compact photon integral. -/
inductive I3eElectronFactor
  | a | b | c | d

/-- The slope divided by the intercept for each affine factor. -/
@[expose] noncomputable def i3eElectronSlope (c e f : ℝ) : I3eElectronFactor → ℝ
  | .a => -c * f / i3VDel c e f
  | .b => -c / (c + e)
  | .c => f * (e * f - c) / i3VDel c e f
  | .d => (e * f - c) / (c + e + e ^ 2)

/-- The logarithmic derivative of the normalized slope. -/
@[expose] noncomputable def i3eElectronSlopeRate (c e f : ℝ) : I3eElectronFactor → ℝ
  | .a => f⁻¹ - (f + c * e / (c + e))⁻¹
  | .b => 0
  | .c => f⁻¹ + (f - c / e)⁻¹ - (f + c * e / (c + e))⁻¹
  | .d => (f - c / e)⁻¹

/-- The common affine determinant as a multiple of f+q. -/
theorem i3e_delta_factor {c e f : ℝ} (h : c + e ≠ 0) :
    i3VDel c e f = (c + e) * (f + c * e / (c + e)) := by
  unfold i3VDel
  field_simp [h]
  ring

/-- The difference ef-c as a multiple of f-p. -/
theorem i3e_gap_factor {c e f : ℝ} (h : e ≠ 0) :
    e * f - c = e * (f - c / e) := by
  field_simp [h]

/-- The determinant is affine in the third electron parameter. -/
theorem hasDerivAt_i3e_delta (c e f : ℝ) :
    HasDerivAt (fun y => i3VDel c e y) (c + e) f := by
  have h := (hasDerivAt_id f).const_add e
  change HasDerivAt ((fun y => c * (e + y)) + fun y => e * y) (c + e) f
  simpa only [id_eq, mul_one] using
    (h.const_mul c).add ((hasDerivAt_id f).const_mul e)

private theorem i3e_gap_deriv (c e f : ℝ) :
    HasDerivAt (fun y => e * y - c) e f := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id f).const_mul e).sub_const c

/-- Each normalized slope is nonzero off the coincidence. -/
theorem i3eElectronSlope_ne_zero {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) (k : I3eElectronFactor) :
    i3eElectronSlope c e f k ≠ 0 := by
  have hδ : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have hg := sub_ne_zero.mpr hne.symm
  cases k
  · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') hf.ne') hδ.ne'
  · exact div_ne_zero (neg_ne_zero.mpr hc.ne') (add_pos hc he).ne'
  · exact div_ne_zero (mul_ne_zero hf.ne' hg) hδ.ne'
  · exact div_ne_zero hg (by positivity)

/-- The normalized slope derivative in the electron coordinate. -/
theorem hasDerivAt_i3eElectronSlope {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) (k : I3eElectronFactor) :
    HasDerivAt (fun y => i3eElectronSlope c e y k)
      (i3eElectronSlope c e f k * i3eElectronSlopeRate c e f k) f := by
  let δ := i3VDel c e f
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hp : (f - c / e) ≠ 0 := by
    intro h
    exact hne.symm (sub_eq_zero.mp (by rw [i3e_gap_factor he.ne', h, mul_zero]))
  have hq : (f + c * e / (c + e)) ≠ 0 := by positivity
  have heq : δ = (c + e) * (f + c * e / (c + e)) := i3e_delta_factor (add_pos hc he).ne'
  have hg := i3e_gap_factor (c := c) (f := f) he.ne'
  cases k
  · have h := (((hasDerivAt_id f).const_mul (-c)).div
      (hasDerivAt_i3e_delta c e f) hδ.ne')
    refine h.congr_deriv ?_
    change (-c * 1 * δ - -c * f * (c + e)) / δ ^ 2 =
      (-c * f / δ) * (f⁻¹ - (f + c * e / (c + e))⁻¹)
    rw [heq]
    field_simp [hf.ne', hq, (add_pos hc he).ne']
    ring
  · simpa only [i3eElectronSlope, i3eElectronSlopeRate, mul_zero] using
      hasDerivAt_const f (-c / (c + e))
  · have h := ((hasDerivAt_id f).mul (i3e_gap_deriv c e f)).div
      (hasDerivAt_i3e_delta c e f) hδ.ne'
    refine h.congr_deriv ?_
    change ((1 * (e * f - c) + f * e) * δ - f * (e * f - c) * (c + e)) / δ ^ 2 =
      f * (e * f - c) / δ * (f⁻¹ + (f - c / e)⁻¹ - (f + c * e / (c + e))⁻¹)
    rw [heq, hg]
    field_simp [hf.ne', hp, hq, (add_pos hc he).ne']
  · refine ((i3e_gap_deriv c e f).div_const (c + e + e ^ 2)).congr_deriv ?_
    change e / (c + e + e ^ 2) = (e * f - c) / (c + e + e ^ 2) * (f - c / e)⁻¹
    rw [hg]
    field_simp [hp]

/-- These are exactly the off-diagonal pairs in the moment table. -/
inductive I3eElectronPair
  | ab | ac | bd | cd

/-- The two factors of each active pair, in alphabet order. -/
@[expose] def I3eElectronPair.factors : I3eElectronPair → I3eElectronFactor × I3eElectronFactor
  | .ab => (.a, .b)
  | .ac => (.a, .c)
  | .bd => (.b, .d)
  | .cd => (.c, .d)

/-- Factorization of each active difference of normalized slopes. -/
theorem i3eElectronSlope_sub_eq {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (k : I3eElectronPair) :
    let δ := i3VDel c e f
    let a := c + e + e ^ 2
    i3eElectronSlope c e f k.factors.1 - i3eElectronSlope c e f k.factors.2 =
      match k with
      | .ab => c ^ 2 * e / ((c + e) * δ)
      | .ac => -(e * f ^ 2) / δ
      | .bd => -(e * δ) / (a * (c + e))
      | .cd => e * (e * f - c) ^ 2 / (a * δ) := by
  dsimp only
  have hδ : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have ha : 0 < c + e + e ^ 2 := by positivity
  have hce := add_pos hc he
  cases k <;> simp only [I3eElectronPair.factors, i3eElectronSlope] <;>
    field_simp [hδ.ne', ha.ne', hce.ne'] <;> (try unfold i3VDel) <;> ring

/-- Logarithmic derivative of the active difference of slopes. -/
@[expose] noncomputable def i3eElectronPairRate (c e f : ℝ) : I3eElectronPair → ℝ
  | .ab => -(f + c * e / (c + e))⁻¹
  | .ac => 2 / f - (f + c * e / (c + e))⁻¹
  | .bd => (f + c * e / (c + e))⁻¹
  | .cd => 2 / (f - c / e) - (f + c * e / (c + e))⁻¹

/-- The active differences of slopes are nonzero off the coincidence. -/
theorem i3eElectronSlope_sub_ne_zero {c e f : ℝ}
    (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (hne : c ≠ e * f) (k : I3eElectronPair) :
    i3eElectronSlope c e f k.factors.1 - i3eElectronSlope c e f k.factors.2 ≠ 0 := by
  rw [i3eElectronSlope_sub_eq hc he hf k]
  have hδ : 0 < i3VDel c e f := by unfold i3VDel; positivity
  have hg := sub_ne_zero.mpr hne.symm
  cases k
  · positivity
  · exact div_ne_zero (neg_ne_zero.mpr (mul_pos he (sq_pos_of_pos hf)).ne') (ne_of_gt hδ)
  · exact div_ne_zero (neg_ne_zero.mpr (mul_pos he hδ).ne') (by positivity)
  · exact div_ne_zero (mul_ne_zero he.ne' (pow_ne_zero _ hg)) (by positivity)

/-- The normalized rational coefficient from differentiating an active slope gap. -/
theorem i3eElectronSlope_sub_rate {c e f : ℝ}
    (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (hne : c ≠ e * f) (k : I3eElectronPair) :
    let i := k.factors.1
    let j := k.factors.2
    let s := i3eElectronSlope c e f i
    let t := i3eElectronSlope c e f j
    (s * i3eElectronSlopeRate c e f i - t * i3eElectronSlopeRate c e f j) / (s - t) =
      i3eElectronPairRate c e f k := by
  let δ := i3VDel c e f
  let a := c + e + e ^ 2
  let p := c / e
  let q := c * e / (c + e)
  have hcₑ : 0 < c + e := add_pos hc he
  have ha : 0 < a := by unfold a; positivity
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hp : f - p ≠ 0 := fun h =>
    hne.symm (sub_eq_zero.mp (by rw [i3e_gap_factor he.ne', show f - c / e = 0 from h, mul_zero]))
  have hq : 0 < f + q := by unfold q; positivity
  have hδeq : δ = (c + e) * (f + q) := i3e_delta_factor hcₑ.ne'
  have hg : e * f - c = e * (f - p) := i3e_gap_factor he.ne'
  have h₀ := i3eElectronSlope_sub_eq hc he hf k
  dsimp only at h₀ ⊢
  rw [h₀]
  cases k
  · change ((-c * f / δ) * (f⁻¹ - (f + q)⁻¹) - (-c / (c + e)) * 0) /
      (c ^ 2 * e / ((c + e) * δ)) = -(f + q)⁻¹
    field_simp [hc.ne', he.ne', hf.ne', hq.ne', hcₑ.ne', hδ.ne']
    rw [hδeq]
    unfold q
    field_simp [hcₑ.ne']
    ring
  · change ((-c * f / δ) * (f⁻¹ - (f + q)⁻¹) -
        (f * (e * f - c) / δ) * (f⁻¹ + (f - p)⁻¹ - (f + q)⁻¹)) /
      (-(e * f ^ 2) / δ) = 2 / f - (f + q)⁻¹
    rw [hg]
    field_simp [he.ne', hf.ne', hδ.ne', hp, hq.ne']
    unfold p
    field_simp [he.ne']
    ring
  · change ((-c / (c + e)) * 0 - (e * f - c) / a * (f - p)⁻¹) /
      (-(e * δ) / (a * (c + e))) = (f + q)⁻¹
    rw [hg, hδeq]
    field_simp [he.ne', hcₑ.ne', ha.ne', hp, hq.ne']
    ring
  · change ((f * (e * f - c) / δ) * (f⁻¹ + (f - p)⁻¹ - (f + q)⁻¹) -
        (e * f - c) / a * (f - p)⁻¹) /
      (e * (e * f - c) ^ 2 / (a * δ)) = 2 / (f - p) - (f + q)⁻¹
    rw [hg]
    field_simp [he.ne', hf.ne', hδ.ne', ha.ne', hp, hq.ne']
    dsimp [δ, p, q, a, i3VDel]
    field_simp [he.ne', hcₑ.ne']
    ring

end QED.ThreeLoopE
