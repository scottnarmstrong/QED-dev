/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1Photon
import QED.ThreeLoopD.SetDMastersI3FValPhoton
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Primitive for the second photon integration

In the coordinate given by the numerator, the affine factors satisfy
`A D - B C = x²`. Integration by parts leaves a rational remainder with
four affine denominators. A divided difference gives the primitive its
continuous value at the zero of the numerator.
-/

public section

open MeasureTheory Set Real Filter Topology

namespace QED.ThreeLoopE

/-- An affine factor given by its constant and linear coefficients. -/
@[expose] def i1AffineAt (p : ℝ × ℝ) (x : ℝ) : ℝ := p.2 * x + p.1

/-- The divided difference of the logarithm about one. -/
@[expose] noncomputable def i1LogSlope (t : ℝ) : ℝ :=
  dslope (fun t : ℝ => log (1 + t)) 0 t

private theorem i1LogSlope_zero : i1LogSlope 0 = 1 := by
  rw [i1LogSlope, dslope_same]
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)).deriv

private theorem i1LogSlope_eq {t : ℝ} (ht : t ≠ 0) : i1LogSlope t = log (1 + t) / t := by
  rw [i1LogSlope, dslope_of_ne _ ht]
  simp [slope_def_field]

private theorem analyticAt_i1LogSlope : AnalyticAt ℝ i1LogSlope 0 := by
  have h : AnalyticAt ℝ (fun t : ℝ => log (1 + t)) 0 :=
    (by fun_prop : AnalyticAt ℝ (fun t : ℝ => 1 + t) 0).log (by norm_num)
  obtain ⟨p, hp⟩ := h
  exact hp.has_fpower_series_dslope_fslope.analyticAt

/-- The factor left by the middle-photon integral, in the numerator coordinate. -/
@[expose] noncomputable def i1SecondDensity (a b c d : ℝ × ℝ) (x : ℝ) : ℝ :=
  i1AffineAt a x / x ^ 3 * log (i1AffineAt a x * i1AffineAt d x /
    (i1AffineAt b x * i1AffineAt c x)) - 1 / (i1AffineAt d x * x)

/-- A partial fraction coefficient in the second-photon primitive. -/
@[expose] noncomputable def i1SecondResidue (a p : ℝ × ℝ) : ℝ :=
  -a.2 * (p.2 / p.1) + a.1 / 2 * (p.2 / p.1) ^ 2

/-- The regular extension of the boundary term from integration by parts. -/
@[expose] noncomputable def i1SecondBoundary (a b c : ℝ × ℝ) (x : ℝ) : ℝ :=
  -(a.2 * x + a.1 / 2) *
    (i1LogSlope (x ^ 2 / (i1AffineAt b x * i1AffineAt c x)) /
      (i1AffineAt b x * i1AffineAt c x))

/-- The primitive normalized to tend to zero at positive infinity. -/
@[expose] noncomputable def i1SecondPrimitive (a b c d : ℝ × ℝ) (x : ℝ) : ℝ :=
  i1SecondBoundary a b c x
    + i1SecondResidue a a * log (i1AffineAt a x / a.2)
    - i1SecondResidue a b * log (i1AffineAt b x / b.2)
    - i1SecondResidue a c * log (i1AffineAt c x / c.2)
    + (i1SecondResidue a d + 1 / d.1) * log (i1AffineAt d x / d.2)

/-- Away from the numerator zero, the divided difference is the original boundary term. -/
theorem i1SecondBoundary_eq {a b c d : ℝ × ℝ} {x : ℝ} (hx : x ≠ 0)
    (hb : i1AffineAt b x ≠ 0) (hc : i1AffineAt c x ≠ 0)
    (hdet : i1AffineAt a x * i1AffineAt d x - i1AffineAt b x * i1AffineAt c x = x ^ 2) :
    i1SecondBoundary a b c x = -(a.2 / x + a.1 / (2 * x ^ 2)) *
      log (i1AffineAt a x * i1AffineAt d x / (i1AffineAt b x * i1AffineAt c x)) := by
  have hp := mul_ne_zero hb hc
  have hratio : 1 + x ^ 2 / (i1AffineAt b x * i1AffineAt c x) =
      i1AffineAt a x * i1AffineAt d x / (i1AffineAt b x * i1AffineAt c x) := by
    rw [← hdet, sub_div, div_self hp]
    ring
  rw [i1SecondBoundary, i1LogSlope_eq (div_ne_zero (pow_ne_zero _ hx) hp), hratio]
  field_simp

private theorem i1Affine_coeffs {a b c d : ℝ × ℝ}
    (hdet : ∀ x : ℝ, i1AffineAt a x * i1AffineAt d x - i1AffineAt b x * i1AffineAt c x = x ^ 2) :
    a.1 * d.1 = b.1 * c.1 ∧ a.2 * d.1 + a.1 * d.2 = b.2 * c.1 + b.1 * c.2 ∧
      a.2 * d.2 - b.2 * c.2 = 1 := by
  have h0 := hdet 0
  have h1 := hdet 1
  have hn := hdet (-1)
  simp only [i1AffineAt, mul_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h0
  simp only [i1AffineAt] at h1 hn
  refine ⟨sub_eq_zero.mp h0, ?_, ?_⟩
  · linear_combination (h1 - hn) / 2
  · linear_combination (h1 + hn) / 2 - h0

private theorem i1Affine_slope_identities {a b c d : ℝ × ℝ}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (hdet : ∀ x : ℝ, i1AffineAt a x * i1AffineAt d x - i1AffineAt b x * i1AffineAt c x = x ^ 2) :
    a.2 / a.1 + d.2 / d.1 = b.2 / b.1 + c.2 / c.1 ∧
    a.2 / a.1 * (d.2 / d.1) - b.2 / b.1 * (c.2 / c.1) = 1 / (a.1 * d.1) := by
  obtain ⟨h0, h1, h2⟩ := i1Affine_coeffs hdet
  constructor
  · have hL : a.2 / a.1 + d.2 / d.1 = (a.2 * d.1 + a.1 * d.2) / (a.1*d.1) := by
      field_simp
    have hR : b.2 / b.1 + c.2 / c.1 = (b.2 * c.1 + b.1 * c.2) / (b.1*c.1) := by
      field_simp
    rw [hL, hR, h0, h1]
  · rw [div_mul_div_comm, div_mul_div_comm, ← h0, ← sub_div, h2]

private theorem i1Affine_square_cube {f g h k u : ℝ}
    (h1 : f + k = g + h) (h2 : f*k-g*h=u) :
    f^2 - g^2 - h^2 + k^2 = -2*u ∧
    f^3 - g^3 - h^3 + k^3 = -3*(f+k)*u := by
  constructor
  · calc
      _ = (f+k)^2 - (g+h)^2 - 2*(f*k-g*h) := by ring
      _ = _ := by rw [← h1, h2]; ring
  · calc
      _ = (f+k)^3 - (g+h)^3 - 3*((f+k)*(f*k) - (g+h)*(g*h)) := by ring
      _ = _ := by rw [← h1, ← h2]; ring

private theorem i1SecondResidues_sum {a b c d : ℝ × ℝ}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (hdet : ∀ x : ℝ, i1AffineAt a x * i1AffineAt d x - i1AffineAt b x * i1AffineAt c x = x ^ 2) :
    i1SecondResidue a a - i1SecondResidue a b - i1SecondResidue a c +
      (i1SecondResidue a d + 1 / d.1) = 0 := by
  obtain ⟨h1,h2⟩ := i1Affine_slope_identities ha hb hc hd hdet
  have hs := (i1Affine_square_cube h1 h2).1
  unfold i1SecondResidue
  calc
    _ = -a.2 * ((a.2 / a.1 + d.2 / d.1) - (b.2 / b.1 + c.2 / c.1)) +
        a.1 / 2 * ((a.2/a.1)^2 - (b.2/b.1)^2 - (c.2/c.1)^2 + (d.2/d.1)^2) + 1/d.1 := by ring
    _ = 0 := by rw [h1, sub_self, hs]; field_simp; ring

private theorem i1Second_partialFraction {a p : ℝ × ℝ} {x : ℝ}
    (hp : p.1 ≠ 0) (hx : x ≠ 0) (hpx : i1AffineAt p x ≠ 0) :
    (a.2 / x + a.1 / (2 * x ^ 2)) * (p.2 / i1AffineAt p x) =
      (a.1 / 2 * (p.2 / p.1)) / x ^ 2 - i1SecondResidue a p / x +
      i1SecondResidue a p * (p.2 / i1AffineAt p x) := by
  unfold i1AffineAt at hpx
  unfold i1SecondResidue i1AffineAt
  have hp' : x * p.2 + p.1 ≠ 0 := by simpa only [mul_comm] using hpx
  field_simp [hp']
  ring

private theorem hasDerivAt_i1Affine (p : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (i1AffineAt p) p.2 x := by
  unfold i1AffineAt
  convert ((hasDerivAt_id' x).const_mul p.2).add_const p.1 using 1
  exact (mul_one p.2).symm

private theorem hasDerivAt_i1Affine_log {p : ℝ × ℝ} {x : ℝ}
    (hp : p.2 ≠ 0) (hpx : i1AffineAt p x ≠ 0) :
    HasDerivAt (fun x => log (i1AffineAt p x / p.2)) (p.2 / i1AffineAt p x) x := by
  have h := (((hasDerivAt_i1Affine p x).log hpx).sub_const (log p.2))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((hasDerivAt_i1Affine p x).continuousAt.eventually_ne hpx)] with y hy
  exact log_div hy hp

private theorem hasDerivAt_i1RatioLog {a b c d : ℝ × ℝ} {x : ℝ}
    (ha : i1AffineAt a x ≠ 0) (hb : i1AffineAt b x ≠ 0) (hc : i1AffineAt c x ≠ 0)
    (hd : i1AffineAt d x ≠ 0) :
    HasDerivAt (fun x => log (i1AffineAt a x * i1AffineAt d x /
      (i1AffineAt b x * i1AffineAt c x)))
      (a.2 / i1AffineAt a x - b.2 / i1AffineAt b x - c.2 / i1AffineAt c x +
        d.2 / i1AffineAt d x) x := by
  have hA := (hasDerivAt_i1Affine a x).log ha
  have hB := (hasDerivAt_i1Affine b x).log hb
  have hC := (hasDerivAt_i1Affine c x).log hc
  have hD := (hasDerivAt_i1Affine d x).log hd
  refine (((hA.sub hB).sub hC).add hD).congr_of_eventuallyEq ?_
  filter_upwards [(hasDerivAt_i1Affine a x).continuousAt.eventually_ne ha,
    (hasDerivAt_i1Affine b x).continuousAt.eventually_ne hb,
    (hasDerivAt_i1Affine c x).continuousAt.eventually_ne hc,
    (hasDerivAt_i1Affine d x).continuousAt.eventually_ne hd] with y ha' hb' hc' hd'
  rw [log_div (mul_ne_zero ha' hd') (mul_ne_zero hb' hc'),
    log_mul ha' hd', log_mul hb' hc']
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem hasDerivAt_i1Boundary_ne {a b c d : ℝ × ℝ} {x : ℝ}
    (hx : x ≠ 0) (ha : i1AffineAt a x ≠ 0) (hb : i1AffineAt b x ≠ 0)
    (hc : i1AffineAt c x ≠ 0) (hd : i1AffineAt d x ≠ 0)
    (hdet : ∀ t : ℝ, i1AffineAt a t * i1AffineAt d t - i1AffineAt b t * i1AffineAt c t = t ^ 2) :
    HasDerivAt (i1SecondBoundary a b c)
      (i1AffineAt a x / x ^ 3 * log (i1AffineAt a x * i1AffineAt d x /
        (i1AffineAt b x * i1AffineAt c x)) -
      (a.2 / x + a.1 / (2 * x ^ 2)) *
        (a.2 / i1AffineAt a x - b.2 / i1AffineAt b x -
          c.2 / i1AffineAt c x + d.2 / i1AffineAt d x)) x := by
  have hX := hasDerivAt_id' x
  have hh : HasDerivAt (fun x => -(a.2 / x + a.1 / (2 * x ^ 2)))
      (i1AffineAt a x / x ^ 3) x := by
    have h1 := (hasDerivAt_const x a.2).div hX hx
    have h2 := (hasDerivAt_const x a.1).div ((hX.pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hx))
    refine ((h1.add h2).neg).congr_deriv ?_
    simp only [i1AffineAt, Pi.pow_apply, mul_one, zero_mul, zero_sub]
    field_simp
    ring
  have h := hh.mul (hasDerivAt_i1RatioLog ha hb hc hd)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_id.eventually_ne hx,
    (hasDerivAt_i1Affine b x).continuousAt.eventually_ne hb,
    (hasDerivAt_i1Affine c x).continuousAt.eventually_ne hc] with y hy hb' hc'
  exact i1SecondBoundary_eq hy hb' hc' (hdet y)

private theorem hasDerivAt_i1Boundary_zero {a b c : ℝ × ℝ} (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) :
    HasDerivAt (i1SecondBoundary a b c)
      (-a.2 / (b.1 * c.1) +
        a.1 / 2 * (b.2 * c.1 + b.1 * c.2) / (b.1 * c.1)^2) 0 := by
  have hX := hasDerivAt_id' (0 : ℝ)
  have hp := (hasDerivAt_i1Affine b 0).mul (hasDerivAt_i1Affine c 0)
  rw [show i1AffineAt b 0 = b.1 by simp [i1AffineAt],
    show i1AffineAt c 0 = c.1 by simp [i1AffineAt]] at hp
  have hprod : i1AffineAt b 0 * i1AffineAt c 0 ≠ 0 := by
    simpa [i1AffineAt] using mul_ne_zero hb hc
  have hz : HasDerivAt (fun t => t ^ (2 : ℕ) / (i1AffineAt b t * i1AffineAt c t)) 0 0 := by
    convert (hX.pow 2).div hp hprod using 1
    simp
  have hval : (fun t : ℝ => t ^ (2 : ℕ) / (i1AffineAt b t * i1AffineAt c t)) 0 = 0 := by simp
  have hl := analyticAt_i1LogSlope.differentiableAt.hasDerivAt
  have hl' : HasDerivAt (fun t => i1LogSlope (t ^ 2 /
      (i1AffineAt b t * i1AffineAt c t))) 0 0 := by
    rw [← hval] at hl
    convert hl.comp 0 hz using 1
    · rfl
    · rw [mul_zero]
  have hq := hl'.div hp hprod
  have hR := ((hX.const_mul a.2).add_const (a.1 / 2)).neg.mul hq
  refine hR.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.div_apply, mul_one, mul_zero, zero_add,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, i1LogSlope_zero, i1AffineAt, one_mul]
  ring

private theorem i1SecondBoundary_cancel_zero {a b c d : ℝ × ℝ}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (hdet : ∀ x : ℝ, i1AffineAt a x * i1AffineAt d x - i1AffineAt b x * i1AffineAt c x = x ^ 2) :
    (-a.2 / (b.1 * c.1) + a.1 / 2 * (b.2 * c.1 + b.1 * c.2) / (b.1 * c.1)^2) +
      i1SecondResidue a a * (a.2/a.1) - i1SecondResidue a b * (b.2/b.1) -
      i1SecondResidue a c * (c.2/c.1) + (i1SecondResidue a d + 1/d.1) * (d.2/d.1) = 0 := by
  obtain ⟨h0, -, -⟩ := i1Affine_coeffs hdet
  obtain ⟨h1, h2⟩ := i1Affine_slope_identities ha hb hc hd hdet
  obtain ⟨hs, hcub⟩ := i1Affine_square_cube h1 h2
  have hbc : (b.2 * c.1 + b.1 * c.2) / (b.1 * c.1) = b.2/b.1 + c.2/c.1 := by field_simp
  have hB : -a.2 / (b.1 * c.1) + a.1 / 2 * (b.2 * c.1 + b.1 * c.2) /
      (b.1 * c.1)^2 = -a.2 / (a.1 * d.1) + (a.1 / 2) * (a.2/a.1 + d.2/d.1) / (a.1*d.1) := by
    rw [h1, ← hbc, h0]
    ring
  have hR : i1SecondResidue a a * (a.2/a.1) - i1SecondResidue a b * (b.2/b.1) -
      i1SecondResidue a c * (c.2/c.1) + (i1SecondResidue a d + 1/d.1) * (d.2/d.1) =
        -(a.2) * ((a.2/a.1)^2 - (b.2/b.1)^2 - (c.2/c.1)^2 + (d.2/d.1)^2) +
          a.1/2 * ((a.2/a.1)^3 - (b.2/b.1)^3 - (c.2/c.1)^3 + (d.2/d.1)^3) +
          (1/d.1) * (d.2/d.1) := by
    unfold i1SecondResidue
    ring
  rw [hB, show ∀ z r s t u : ℝ, z+r-s-t+u = z+(r-s-t+u) by intros; ring,
    hR, hs, hcub]
  field_simp
  ring

private theorem i1Second_weightedDerivative {a b c d : ℝ × ℝ} {x : ℝ} (hx : x ≠ 0)
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (hax : i1AffineAt a x ≠ 0) (hbx : i1AffineAt b x ≠ 0) (hcx : i1AffineAt c x ≠ 0)
    (hdx : i1AffineAt d x ≠ 0)
    (hdet : ∀ t : ℝ, i1AffineAt a t * i1AffineAt d t - i1AffineAt b t * i1AffineAt c t = t ^ 2) :
    (a.2 / x + a.1 / (2 * x ^ 2)) *
      (a.2 / i1AffineAt a x - b.2 / i1AffineAt b x - c.2 / i1AffineAt c x + d.2 / i1AffineAt d x) =
    1 / (i1AffineAt d x * x) + i1SecondResidue a a * (a.2 / i1AffineAt a x) -
      i1SecondResidue a b * (b.2 / i1AffineAt b x) -
      i1SecondResidue a c * (c.2 / i1AffineAt c x) +
      (i1SecondResidue a d + 1 / d.1) * (d.2 / i1AffineAt d x) := by
  obtain ⟨h1, -⟩ := i1Affine_slope_identities ha hb hc hd hdet
  have hr := i1SecondResidues_sum ha hb hc hd hdet
  have hL : a.2 / a.1 - b.2 / b.1 - c.2 / c.1 + d.2 / d.1 = 0 := by linarith
  have hR : i1SecondResidue a a - i1SecondResidue a b - i1SecondResidue a c +
      i1SecondResidue a d = -(1 / d.1) := by linarith
  have hD : (1 / d.1) / x - (1 / d.1) * (d.2 / i1AffineAt d x) =
      1 / (i1AffineAt d x * x) := by
    have H : x * d.2 + d.1 ≠ 0 := by simpa [i1AffineAt, mul_comm] using hdx
    unfold i1AffineAt
    field_simp [H]
    ring
  calc
    _ = (a.1 / 2 * (a.2 / a.1 - b.2 / b.1 - c.2 / c.1 + d.2 / d.1)) / x ^ 2 -
        (i1SecondResidue a a - i1SecondResidue a b - i1SecondResidue a c +
          i1SecondResidue a d) / x +
        i1SecondResidue a a * (a.2 / i1AffineAt a x) -
        i1SecondResidue a b * (b.2 / i1AffineAt b x) -
        i1SecondResidue a c * (c.2 / i1AffineAt c x) +
        i1SecondResidue a d * (d.2 / i1AffineAt d x) := by
      linear_combination i1Second_partialFraction (a := a) ha hx hax -
        i1Second_partialFraction (a := a) hb hx hbx -
        i1Second_partialFraction (a := a) hc hx hcx +
        i1Second_partialFraction (a := a) hd hx hdx
    _ = _ := by
      rw [hL, hR]
      linear_combination hD

/-- The derivative of the primitive, including at the removable zero of the numerator. -/
theorem hasDerivAt_i1SecondPrimitive {a b c d : ℝ × ℝ} {x : ℝ}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (ha' : a.2 ≠ 0) (hb' : b.2 ≠ 0) (hc' : c.2 ≠ 0) (hd' : d.2 ≠ 0)
    (hax : i1AffineAt a x ≠ 0) (hbx : i1AffineAt b x ≠ 0) (hcx : i1AffineAt c x ≠ 0)
    (hdx : i1AffineAt d x ≠ 0)
    (hdet : ∀ t : ℝ, i1AffineAt a t * i1AffineAt d t - i1AffineAt b t * i1AffineAt c t = t ^ 2) :
    HasDerivAt (i1SecondPrimitive a b c d) (i1SecondDensity a b c d x) x := by
  have hA := (hasDerivAt_i1Affine_log ha' hax).const_mul (i1SecondResidue a a)
  have hB := (hasDerivAt_i1Affine_log hb' hbx).const_mul (i1SecondResidue a b)
  have hC := (hasDerivAt_i1Affine_log hc' hcx).const_mul (i1SecondResidue a c)
  have hD := (hasDerivAt_i1Affine_log hd' hdx).const_mul (i1SecondResidue a d + 1 / d.1)
  rcases eq_or_ne x 0 with rfl | hx
  · have H := ((((hasDerivAt_i1Boundary_zero (a := a) hb hc).add hA).sub hB).sub hC).add hD
    refine H.congr_deriv ?_
    simp only [i1AffineAt, mul_zero, zero_add, i1SecondDensity, zero_pow (by decide : (3 : ℕ) ≠ 0),
      div_zero, zero_mul, sub_zero]
    exact i1SecondBoundary_cancel_zero ha hb hc hd hdet
  · have H := ((((hasDerivAt_i1Boundary_ne hx hax hbx hcx hdx hdet).add hA).sub hB).sub hC).add hD
    refine H.congr_deriv ?_
    unfold i1SecondDensity
    linear_combination -(i1Second_weightedDerivative hx ha hb hc hd hax hbx hcx hdx hdet)

private theorem tendsto_i1Affine_log_sub {p : ℝ × ℝ} (hp : 0 < p.2) :
    Tendsto (fun x => log (i1AffineAt p x / p.2) - log x) atTop (𝓝 0) := by
  have h := (QED.ThreeLoopD.i3V_tendsto_ratio (α := p.2) (β := p.1) (δ := 0)
    (γ := 1) one_pos).div_const p.2
  simp only [one_mul, add_zero, div_one, div_self hp.ne'] at h
  have h' := (continuousAt_log one_ne_zero).tendsto.comp h
  rw [log_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-p.1 / p.2))] with x hx
  have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
  have hp0 : 0 < i1AffineAt p x := by
    rw [i1AffineAt]
    have := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hx)
    linarith
  change log ((p.2 * x + p.1) / x / p.2) = log (i1AffineAt p x / p.2) - log x
  rw [← log_div (div_pos hp0 hp).ne' hx0.ne']
  congr 1
  unfold i1AffineAt
  ring

private theorem tendsto_i1SecondBoundary {a b c d : ℝ × ℝ}
    (ha' : 0 < a.2) (hb' : 0 < b.2) (hc' : 0 < c.2) (hd' : 0 < d.2)
    (hdet : ∀ t : ℝ, i1AffineAt a t * i1AffineAt d t - i1AffineAt b t * i1AffineAt c t = t ^ 2) :
    Tendsto (i1SecondBoundary a b c) atTop (𝓝 0) := by
  have h1 := QED.ThreeLoopD.i3V_tendsto_ratio (α := a.2) (β := a.1) (δ := b.1) hb'
  have h2 := QED.ThreeLoopD.i3V_tendsto_ratio (α := d.2) (β := d.1) (δ := c.1) hc'
  have hl := (continuousAt_log (mul_pos (div_pos ha' hb') (div_pos hd' hc')).ne').tendsto.comp
    (h1.mul h2)
  have hInv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hN := ((hInv.const_mul a.2).add ((hInv.pow 2).const_mul (a.1 / 2))).neg
  have h := hN.mul hl
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, neg_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (max (-b.1 / b.2) (-c.1 / c.2)))] with x hx
  have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
  have hbc : max (-b.1 / b.2) (-c.1 / c.2) < x := (le_max_right _ _).trans_lt hx
  have hb : i1AffineAt b x ≠ 0 := by
    have := (div_lt_iff₀ hb').mp ((le_max_left _ _).trans_lt hbc)
    unfold i1AffineAt
    exact ne_of_gt (by linarith)
  have hc : i1AffineAt c x ≠ 0 := by
    have := (div_lt_iff₀ hc').mp ((le_max_right _ _).trans_lt hbc)
    unfold i1AffineAt
    exact ne_of_gt (by linarith)
  rw [i1SecondBoundary_eq hx0.ne' hb hc (hdet x)]
  change -(a.2 * x⁻¹ + a.1 / 2 * (x⁻¹)^2) *
    log ((i1AffineAt a x / i1AffineAt b x) * (i1AffineAt d x / i1AffineAt c x)) = _
  rw [div_mul_div_comm]
  ring

private theorem tendsto_i1SecondPrimitive {a b c d : ℝ × ℝ}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (ha' : 0 < a.2) (hb' : 0 < b.2) (hc' : 0 < c.2) (hd' : 0 < d.2)
    (hdet : ∀ t : ℝ, i1AffineAt a t * i1AffineAt d t - i1AffineAt b t * i1AffineAt c t = t ^ 2) :
    Tendsto (i1SecondPrimitive a b c d) atTop (𝓝 0) := by
  have hB := tendsto_i1SecondBoundary ha' hb' hc' hd' hdet
  have h := (((hB.add ((tendsto_i1Affine_log_sub ha').const_mul (i1SecondResidue a a))).sub
    ((tendsto_i1Affine_log_sub hb').const_mul (i1SecondResidue a b))).sub
    ((tendsto_i1Affine_log_sub hc').const_mul (i1SecondResidue a c))).add
    ((tendsto_i1Affine_log_sub hd').const_mul (i1SecondResidue a d + 1 / d.1))
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr fun x => ?_
  unfold i1SecondPrimitive
  linear_combination -log x * i1SecondResidues_sum ha hb hc hd hdet

private theorem i1SecondDensity_eq_integral {a b c d : ℝ × ℝ} {x : ℝ}
    (ha : 0 < i1AffineAt a x) (hb : 0 < i1AffineAt b x)
    (hc : 0 < i1AffineAt c x) (hd : 0 < i1AffineAt d x)
    (hdet : i1AffineAt a x * i1AffineAt d x - i1AffineAt b x * i1AffineAt c x = x ^ 2) :
    i1SecondDensity a b c d x =
      ∫ t in Ioi (0 : ℝ), x / ((i1AffineAt a x * t + i1AffineAt b x) *
        (i1AffineAt c x * t + i1AffineAt d x) ^ 2) := by
  rw [integral_Ioi_i1PhotonAffine ha hb hc hd hdet, hdet, i1SecondDensity]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx, hd.ne']

/-- Evaluation of the second photon slice in the centered coordinate. -/
theorem integral_Ioi_i1SecondDensity {a b c d : ℝ × ℝ} {x₀ : ℝ}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (ha' : 0 < a.2) (hb' : 0 < b.2) (hc' : 0 < c.2) (hd' : 0 < d.2)
    (ha₀ : 0 < i1AffineAt a x₀) (hb₀ : 0 < i1AffineAt b x₀)
    (hc₀ : 0 < i1AffineAt c x₀) (hd₀ : 0 < i1AffineAt d x₀)
    (hdet : ∀ t : ℝ, i1AffineAt a t * i1AffineAt d t - i1AffineAt b t * i1AffineAt c t = t ^ 2) :
    (∫ x in Ioi x₀, i1SecondDensity a b c d x) = -i1SecondPrimitive a b c d x₀ := by
  have hp (x : ℝ) (hx : x₀ ≤ x) (p : ℝ × ℝ) (hp' : 0 < p.2)
      (hp₀ : 0 < i1AffineAt p x₀) : 0 < i1AffineAt p x := by
    have hh := mul_le_mul_of_nonneg_left hx hp'.le
    unfold i1AffineAt at hp₀ ⊢
    linarith
  have hderiv : ∀ x ∈ Ici x₀,
      HasDerivAt (i1SecondPrimitive a b c d) (i1SecondDensity a b c d x) x := by
    intro x hx
    exact hasDerivAt_i1SecondPrimitive ha hb hc hd ha'.ne' hb'.ne' hc'.ne' hd'.ne'
      (hp x hx a ha' ha₀).ne' (hp x hx b hb' hb₀).ne' (hp x hx c hc' hc₀).ne'
      (hp x hx d hd' hd₀).ne' hdet
  have hlim := tendsto_i1SecondPrimitive ha hb hc hd ha' hb' hc' hd' hdet
  let m := max x₀ 0
  have hm : x₀ ≤ m := le_max_left _ _
  have hmt : 0 ≤ m := le_max_right _ _
  have hslice (x : ℝ) (hx : x₀ ≤ x) :=
    i1SecondDensity_eq_integral (hp x hx a ha' ha₀) (hp x hx b hb' hb₀)
      (hp x hx c hc' hc₀) (hp x hx d hd' hd₀) (hdet x)
  have hden (x t : ℝ) (hx : x₀ ≤ x) (ht : 0 ≤ t) :
      0 ≤ (i1AffineAt a x * t + i1AffineAt b x) * (i1AffineAt c x * t + i1AffineAt d x)^2 := by
    have hax := hp x hx a ha' ha₀
    have hbx := hp x hx b hb' hb₀
    positivity
  have htail : IntegrableOn (i1SecondDensity a b c d) (Ioi m) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (fun x hx => hderiv x (hm.trans hx)) ?_ hlim
    intro x hx
    rw [hslice x (hm.trans hx.le)]
    refine integral_nonneg_of_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht => ?_)
    exact div_nonneg (hmt.trans hx.le)
      (hden x t (hm.trans hx.le) ht.le)
  have hnear : IntegrableOn (i1SecondDensity a b c d) (Ioc x₀ m) := by
    have hcont : ContinuousOn (fun x => -i1SecondPrimitive a b c d x) (Icc x₀ m) :=
      fun x hx => (hderiv x hx.1).neg.continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo x₀ m,
        HasDerivAt (fun x => -i1SecondPrimitive a b c d x) (-(i1SecondDensity a b c d x)) x :=
      fun x hx => (hderiv x hx.1.le).neg
    have hsign : ∀ x ∈ Ioo x₀ m, 0 ≤ -(i1SecondDensity a b c d x) := by
      intro x hx
      have hx0 : x ≤ 0 := by
        by_cases h : x₀ ≤ 0
        · exact (show x < 0 by simpa only [m, max_eq_right h] using hx.2).le
        · exact False.elim (not_lt_of_ge hx.1.le
            (by simpa only [m, max_eq_left (le_of_not_ge h)] using hx.2))
      rw [hslice x hx.1.le, neg_nonneg]
      refine integral_nonpos_of_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht => ?_)
      exact div_nonpos_of_nonpos_of_nonneg hx0 (hden x t hx.1.le ht.le)
    exact (intervalIntegral.integrableOn_deriv_of_nonneg hcont hdiff hsign).neg.congr
      (Filter.Eventually.of_forall fun x => neg_neg _)
  have hint : IntegrableOn (i1SecondDensity a b c d) (Ioi x₀) :=
    Ioc_union_Ioi_eq_Ioi hm ▸ hnear.union htail
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, zero_sub]

end QED.ThreeLoopE
