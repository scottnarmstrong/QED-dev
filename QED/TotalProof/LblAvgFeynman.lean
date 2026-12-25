/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblMaster
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Feynman parameter integral of the direction average of two electron denominators

* `integral_feynman`: `1/(z w)` as an integral over one Feynman parameter;
* `feynA`, `feynR`: the linear form `A = l Q₁² + (1-l) Q₂²` and the square `A² + 4 m² |K|²` with
  `K = l Q₁ - (1-l) Q₂`;
* `integral_feynR`: the integral over the parameter of `1/(S (A + S))`, `S = √(feynR)`, is
  `angleTerm / (2 m²)`. The primitive is one arctangent.
-/

@[expose] public section

open MeasureTheory Set Complex

namespace QED.TotalProof.Lbl

theorem feynman_ne_zero {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (l : ℂ) * z + (1 - l) * w ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  simp only [add_re, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, zero_re,
    zero_mul, sub_zero, sub_self] at h1
  nlinarith [mul_nonneg hl.1 hz.le, mul_nonneg (sub_nonneg.2 hl.2) hw.le, hl.1, hl.2,
    mul_pos hz hw]

/-- Feynman's formula for two factors with positive real part. -/
theorem integral_feynman {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    ∫ l in (0 : ℝ)..1, 1 / ((l : ℂ) * z + (1 - l) * w) ^ 2 = 1 / (z * w) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hd (l : ℝ) (hl : l ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun l : ℝ => (l : ℂ) / (w * ((l : ℂ) * z + (1 - l) * w)))
        (1 / ((l : ℂ) * z + (1 - l) * w) ^ 2) l := by
    have hn := feynman_ne_zero hz hw (hu ▸ hl)
    have h1 : HasDerivAt (fun l : ℝ => (l : ℂ)) 1 l := (hasDerivAt_id (l : ℂ)).comp_ofReal
    have h2 := ((h1.mul_const z).add ((h1.const_sub 1).mul_const w)).const_mul w
    refine (h1.div h2 (mul_ne_zero hw0 hn)).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  have hc : ContinuousOn (fun l : ℝ => 1 / ((l : ℂ) * z + (1 - l) * w) ^ 2) (uIcc 0 1) :=
    continuousOn_const.div (by fun_prop) fun l hl =>
      pow_ne_zero 2 (feynman_ne_zero hz hw (hu ▸ hl))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [mul_comm]

/-- The linear form `l Q₁² + (1-l) Q₂²`. -/
def feynA (Q₁ Q₂ l : ℝ) : ℝ := l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2

/-- The square `A² + 4 m² |l Q₁ - (1-l) Q₂|²`. -/
def feynR (Q₁ Q₂ t m l : ℝ) : ℝ := feynA Q₁ Q₂ l ^ 2 +
  4 * m ^ 2 * (l ^ 2 * Q₁ ^ 2 - 2 * l * (1 - l) * (Q₁ * Q₂ * t) + (1 - l) ^ 2 * Q₂ ^ 2)

theorem feynA_pos {Q₁ Q₂ l : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 < feynA Q₁ Q₂ l := by
  have a := pow_pos h1 2
  have b := pow_pos h2 2
  unfold feynA
  rcases hl.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_pos h a, mul_nonneg (sub_nonneg.2 hl.2) b.le]

private theorem feynR_eq (Q₁ Q₂ t m l : ℝ) : feynR Q₁ Q₂ t m l = feynA Q₁ Q₂ l ^ 2 +
    4 * m ^ 2 * ((l * Q₁ * t - (1 - l) * Q₂) ^ 2 + (l * Q₁) ^ 2 * (1 - t ^ 2)) := by
  unfold feynR; ring

theorem feynR_pos {Q₁ Q₂ t l : ℝ} (m : ℝ) (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : 0 < 1 - t ^ 2)
    (hl : l ∈ Icc (0 : ℝ) 1) : 0 < feynR Q₁ Q₂ t m l := by
  have := feynA_pos h1 h2 hl
  rw [feynR_eq]
  positivity

theorem sq_root {Q m : ℝ} (hQ : 0 < Q) : (Q * root Q m) ^ 2 = Q ^ 2 + 4 * m ^ 2 := by
  rw [mul_pow, root, Real.sq_sqrt (by positivity)]
  field_simp

theorem one_lt_root {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m) : 1 < root Q m := by
  rw [root, Real.lt_sqrt zero_le_one]
  have : 0 < 4 * m ^ 2 / Q ^ 2 := by positivity
  linarith

/-- The parameter integral, with the angle term as value. -/
theorem integral_feynR {Q₁ Q₂ t m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hm : 0 < m) :
    ∫ l in (0 : ℝ)..1, 1 / (√(feynR Q₁ Q₂ t m l) * (feynA Q₁ Q₂ l + √(feynR Q₁ Q₂ t m l))) =
      angleTerm Q₁ Q₂ t m / (2 * m ^ 2) := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have ht' : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 ht'
  have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht'.le
  -- the number `w = √(Q₂² + 4 m²) - Q₂`
  obtain ⟨w, hw⟩ : ∃ w, w = Q₂ * (root Q₂ m - 1) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ mul_pos h2 (sub_pos.2 (one_lt_root h2 hm))
  have hw2 : w ^ 2 + 2 * Q₂ * w = 4 * m ^ 2 := by rw [hw]; linear_combination sq_root (m := m) h2
  -- the denominator of the tangent
  have hT (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      0 < √(feynR Q₁ Q₂ t m l) + feynA Q₁ Q₂ l - w * (l * Q₁ * t - (1 - l) * Q₂) := by
    have hle : w * (l * Q₁ * t - (1 - l) * Q₂) ≤ √(feynR Q₁ Q₂ t m l) := by
      refine Real.le_sqrt_of_sq_le ?_
      have a : 0 ≤ (4 * m ^ 2 - w ^ 2) * (l * Q₁ * t - (1 - l) * Q₂) ^ 2 :=
        mul_nonneg (by rw [← hw2]; nlinarith [mul_pos h2 hw0]) (sq_nonneg _)
      have b : 0 ≤ 4 * m ^ 2 * ((l * Q₁) ^ 2 * (1 - t ^ 2)) := by positivity
      rw [feynR_eq]
      nlinarith [sq_nonneg (feynA Q₁ Q₂ l)]
    linarith [feynA_pos h1 h2 hl]
  have hd (l : ℝ) (hl : l ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun l => Real.arctan (w * l * Q₁ * √(1 - t ^ 2) /
          (√(feynR Q₁ Q₂ t m l) + feynA Q₁ Q₂ l - w * (l * Q₁ * t - (1 - l) * Q₂))) /
            (2 * m ^ 2 * (Q₁ * Q₂ * √(1 - t ^ 2))))
        (1 / (√(feynR Q₁ Q₂ t m l) * (feynA Q₁ Q₂ l + √(feynR Q₁ Q₂ t m l)))) l := by
    rw [hu] at hl
    have hA0 := feynA_pos h1 h2 hl
    have hR0 := feynR_pos m h1 h2 ht' hl
    have hS0 : 0 < √(feynR Q₁ Q₂ t m l) := Real.sqrt_pos.2 hR0
    have hS2 : √(feynR Q₁ Q₂ t m l) ^ 2 = feynR Q₁ Q₂ t m l := Real.sq_sqrt hR0.le
    have hT0 := hT l hl
    have dl := hasDerivAt_id l
    have dl' := dl.const_sub 1
    have dA : HasDerivAt (feynA Q₁ Q₂) (Q₁ ^ 2 - Q₂ ^ 2) l :=
      ((dl.mul_const (Q₁ ^ 2)).add (dl'.mul_const (Q₂ ^ 2))).congr_deriv (by ring)
    have dR : HasDerivAt (feynR Q₁ Q₂ t m) (2 * (feynA Q₁ Q₂ l * (Q₁ ^ 2 - Q₂ ^ 2) +
        4 * m ^ 2 * (l * Q₁ ^ 2 - (1 - 2 * l) * (Q₁ * Q₂ * t) - (1 - l) * Q₂ ^ 2))) l := by
      have := (dA.pow 2).add ((((dl.pow 2).mul_const (Q₁ ^ 2)).sub
        (((dl.const_mul 2).mul dl').mul_const (Q₁ * Q₂ * t))).add
          ((dl'.pow 2).mul_const (Q₂ ^ 2)) |>.const_mul (4 * m ^ 2))
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have dT := ((HasDerivAt.sqrt dR hR0.ne').add dA).sub
      ((((dl.mul_const Q₁).mul_const t).sub (dl'.mul_const Q₂)).const_mul w)
    have dU := ((dl.const_mul w).mul_const Q₁).mul_const √(1 - t ^ 2)
    refine ((HasDerivAt.arctan (dU.div dT hT0.ne')).div_const _).congr_deriv ?_
    simp only [id, Pi.div_apply, Pi.add_apply, Pi.sub_apply]
    have hAd : feynA Q₁ Q₂ l = l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2 := rfl
    have hS2' : √(feynR Q₁ Q₂ t m l) ^ 2 = (l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2) ^ 2 + 4 * m ^ 2 *
        (l ^ 2 * Q₁ ^ 2 - 2 * l * (1 - l) * (Q₁ * Q₂ * t) + (1 - l) ^ 2 * Q₂ ^ 2) := hS2
    rw [hAd] at hT0 hA0 ⊢
    set S := √(feynR Q₁ Q₂ t m l)
    set s := √(1 - t ^ 2)
    obtain ⟨T, hTd⟩ : ∃ T, T = S + (l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2) -
      w * (l * Q₁ * t - (1 - l) * Q₂) := ⟨_, rfl⟩
    rw [← hTd] at hT0 ⊢
    have hTU : 0 < T ^ 2 + (w * l * Q₁ * s) ^ 2 := by positivity
    have hAS : 0 < l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2 + S := by positivity
    have e1 : 1 + (w * l * Q₁ * s / T) ^ 2 = (T ^ 2 + (w * l * Q₁ * s) ^ 2) / T ^ 2 := by
      field_simp
    rw [e1]
    have key : w * (T * S - l * ((l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2) * (Q₁ ^ 2 - Q₂ ^ 2) +
        4 * m ^ 2 * (l * Q₁ ^ 2 - (1 - 2 * l) * (Q₁ * Q₂ * t) - (1 - l) * Q₂ ^ 2) +
          (Q₁ ^ 2 - Q₂ ^ 2) * S - w * S * (Q₁ * t + Q₂))) *
            (l * Q₁ ^ 2 + (1 - l) * Q₂ ^ 2 + S) =
        2 * m ^ 2 * Q₂ * (T ^ 2 + (w * l * Q₁ * s) ^ 2) := by
      rw [hTd]
      linear_combination (Q₁^2*l*w - Q₂^2*l*w + 2*Q₂^2*w - 2*Q₂*m^2 + Q₂*w^2 + S*w) * hS2' +
        (Q₁^4*Q₂*l^2 - 2*Q₁^2*Q₂^3*l^2 + 2*Q₁^2*Q₂^3*l + Q₁^2*Q₂*S*l - 2*Q₁^2*Q₂*l^2*m^2*s^2 -
        2*Q₁^2*Q₂*l^2*m^2*t^2 + 4*Q₁^2*Q₂*l^2*m^2 + 4*Q₁*Q₂^2*l^2*m^2*t - 4*Q₁*Q₂^2*l*m^2*t +
        Q₂^5*l^2 - 2*Q₂^5*l + Q₂^5 - Q₂^3*S*l + Q₂^3*S + 2*Q₂^3*l^2*m^2 - 4*Q₂^3*l*m^2 +
        2*Q₂^3*m^2) * hw2 + (4*Q₁^2*Q₂^2*l^2*m^2*w - 8*Q₁^2*Q₂*l^2*m^4) * hs2
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    linear_combination key
  have hc : ContinuousOn (fun l => 1 / (√(feynR Q₁ Q₂ t m l) *
      (feynA Q₁ Q₂ l + √(feynR Q₁ Q₂ t m l)))) (uIcc 0 1) := by
    refine continuousOn_const.div (by unfold feynR feynA; fun_prop) fun l hl => ?_
    rw [hu] at hl
    have hA0 := feynA_pos h1 h2 hl
    have hS0 : 0 < √(feynR Q₁ Q₂ t m l) := Real.sqrt_pos.2 (feynR_pos m h1 h2 ht' hl)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have hσ0 : 0 < root Q₁ m := zero_lt_one.trans (one_lt_root h1 hm)
  have hσ2 : Q₁ ^ 2 * root Q₁ m ^ 2 = Q₁ ^ 2 + 4 * m ^ 2 := by rw [← mul_pow, sq_root h1]
  have hS1 : √(feynR Q₁ Q₂ t m 1) = Q₁ ^ 2 * root Q₁ m := by
    rw [Real.sqrt_eq_iff_eq_sq (feynR_pos m h1 h2 ht' ⟨zero_le_one, le_rfl⟩).le (by positivity)]
    unfold feynR feynA
    linear_combination (-(Q₁ ^ 2)) * hσ2
  have hT1 := hT 1 ⟨zero_le_one, le_rfl⟩
  rw [hS1] at hT1 ⊢
  have hA1 : feynA Q₁ Q₂ 1 = Q₁ ^ 2 := by unfold feynA; ring
  rw [hA1] at hT1 ⊢
  have hz : angleZ Q₁ Q₂ m * (Q₁ * (root Q₁ m + 1)) = w := by
    rw [angleZ, hw]
    field_simp
    linear_combination (root Q₂ m - 1) * hσ2
  have hz' : 1 - angleZ Q₁ Q₂ m * t = (Q₁ ^ 2 * root Q₁ m + Q₁ ^ 2 -
      w * (1 * Q₁ * t - (1 - 1) * Q₂)) / (Q₁ ^ 2 * (root Q₁ m + 1)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-(Q₁ * t)) * hz
  have harg : w * 1 * Q₁ * √(1 - t ^ 2) / (Q₁ ^ 2 * root Q₁ m + Q₁ ^ 2 -
      w * (1 * Q₁ * t - (1 - 1) * Q₂)) =
        angleZ Q₁ Q₂ m * √(1 - t ^ 2) / (1 - angleZ Q₁ Q₂ m * t) := by
    rw [hz', div_div_eq_mul_div, div_left_inj' hT1.ne']
    linear_combination (-(Q₁ * √(1 - t ^ 2))) * hz
  rw [harg, angleTerm, mul_zero, zero_mul, zero_mul, zero_div, Real.arctan_zero, zero_div,
    sub_zero, div_div, mul_comm (Q₁ * Q₂ * √(1 - t ^ 2))]

end QED.TotalProof.Lbl

end
