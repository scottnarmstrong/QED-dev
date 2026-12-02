/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8AngularChange
public import QED.DimReg.TwoLoopBridgeSchwingerProj
import QED.DimReg.BetaPrimeNested
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The angular Gaussian in complex dimension

The longitudinal Fourier Gaussian and the transverse Gamma integral
give the completed square. The change of measure is in
`QED/DimReg/ThreeLoopVal8D8AngularChange.lean`.
-/

public section

open MeasureTheory Set Complex

namespace QED.DimReg

/-- The angular density before the longitudinal-transverse substitution.
Here `D` is half the dimension and `t` is squared radius. -/
@[expose]
noncomputable def d8AngularGaussian (D : ℂ) (A b : ℝ) (q : ℝ × ℝ) : ℂ :=
  (q.1 : ℂ) ^ (D - 1) * ((1 - q.2 ^ 2 : ℝ) : ℂ) ^ (D - 3 / 2) *
    exp (-((A * q.1 : ℝ) : ℂ)) * exp (I * (2 * b : ℝ) * (Real.sqrt q.1 * q.2 : ℝ))

private noncomputable def d8Longitudinal (A b : ℝ) (s : ℝ) : ℂ :=
  exp (I * (2 * b : ℝ) * s) * exp (-((A * s ^ 2 : ℝ) : ℂ))

private noncomputable def d8Transverse (D : ℂ) (A u : ℝ) : ℂ :=
  (u : ℂ) ^ (D - 1 / 2 - 1) * exp (-((A * u : ℝ) : ℂ))

private theorem d8AngularGaussian_pull (D : ℂ) (A b : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) :
    Real.sqrt q.1 • (d8Longitudinal A b (d8AngularMap q).1 *
      d8Transverse D A (d8AngularMap q).2) = d8AngularGaussian D A b q := by
  let t := q.1
  let z := q.2
  let u := 1 - z ^ 2
  let s := Real.sqrt t * z
  have ht : 0 < t := hq.1
  have hu : 0 < u := by
    have hz : |z| < 1 := abs_lt.mpr hq.2
    have H := sq_lt_sq.mpr (by simpa using hz : |z| < |(1 : ℝ)|)
    dsimp [u]
    linarith
  have htu : s ^ 2 + t * u = t := by
    dsimp [s, u]
    rw [mul_pow, Real.sq_sqrt ht.le]
    ring
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hpow : ((Real.sqrt t : ℝ) : ℂ) * (t : ℂ) ^ (D - 3 / 2) = (t : ℂ) ^ (D - 1) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le, ← cpow_add _ _ ht₀]
    congr 1
    push_cast
    ring
  have hE : exp (-((A * s ^ 2 : ℝ) : ℂ)) * exp (-((A * (t * u) : ℝ) : ℂ)) =
      exp (-((A * t : ℝ) : ℂ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    have h := congrArg (fun x : ℝ => (x : ℂ)) htu
    push_cast at h
    linear_combination -(A : ℂ) * h
  unfold d8AngularGaussian d8Longitudinal d8Transverse d8AngularMap
  change _ • ((exp (I * (2 * b : ℝ) * (s : ℂ)) * _) *
    (((t * u : ℝ) : ℂ) ^ (D - 1 / 2 - 1) * _)) = _
  rw [Complex.real_smul, show D - 1 / 2 - 1 = D - 3 / 2 by ring, cpow_ofReal_mul ht.le hu.le]
  change _ = (t : ℂ) ^ (D - 1) * (u : ℂ) ^ (D - 3 / 2) *
    exp (-((A * t : ℝ) : ℂ)) * exp (I * (2 * b : ℝ) * (s : ℂ))
  rw [← hpow, ← hE]
  ring

private theorem d8Longitudinal_integrable {A : ℝ} (hA : 0 < A) (b : ℝ) :
    Integrable (d8Longitudinal A b) := by
  have H := integrable_cexp_quadratic (b := (A : ℂ)) (by simpa using hA)
    (I * (2 * b : ℝ)) 0
  convert H using 1
  funext x
  rw [d8Longitudinal, ← exp_add]
  push_cast
  ring_nf

private theorem d8Longitudinal_integral {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∫ s, d8Longitudinal A b s =
      Gamma (1 / 2) * (A : ℂ) ^ (-(1 / 2 : ℂ)) * exp (-((b ^ 2 / A : ℝ) : ℂ)) := by
  unfold d8Longitudinal
  have e : (fun s : ℝ => exp (I * (2 * b : ℝ) * s) * exp (-((A * s ^ 2 : ℝ) : ℂ))) =
      fun s : ℝ => exp (I * (2 * b : ℝ) * (s : ℂ)) * exp (- (A : ℂ) * (s : ℂ) ^ 2) := by
    funext s
    push_cast
    ring_nf
  rw [e, fourierIntegral_gaussian (b := (A : ℂ)) (by simpa using hA)]
  rw [Gamma_one_half_eq, ← ofReal_div, div_eq_mul_inv,
    ofReal_mul_inv_cpow Real.pi_pos.le hA]
  congr 1
  push_cast
  field_simp [ofReal_ne_zero.mpr hA.ne']
  ring

/-- The radial-angle Gaussian factors into a longitudinal Fourier Gaussian and a transverse
Gamma integral, with no restriction on the real Fourier parameter. -/
theorem d8_integral_angularGaussian {D : ℂ} {A : ℝ} (hD : 1 / 2 < D.re)
    (hA : 0 < A) (b : ℝ) :
    IntegrableOn (d8AngularGaussian D A b) (Ioi 0 ×ˢ Ioo (-1) 1) ∧
      (∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1, d8AngularGaussian D A b q) =
        Gamma (1 / 2) * Gamma (D - 1 / 2) * (A : ℂ) ^ (-D) *
          exp (-((b ^ 2 / A : ℝ) : ℂ)) := by
  let f (z : ℝ × ℝ) := d8Longitudinal A b z.1 * d8Transverse D A z.2
  have hC := d8_angular_change f
  have hD' : 0 < (D - 1 / 2).re := by norm_num [sub_re, div_ofNat_re]; linarith
  have hT : IntegrableOn (d8Transverse D A) (Ioi 0) := SchwingerProj.integrableOn_ray hD' hA
  have hL := d8Longitudinal_integrable hA b
  have hi : IntegrableOn f (univ ×ˢ Ioi 0) := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hL.mul_prod hT
  have he (z : ℝ × ℝ) (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) :
      Real.sqrt z.1 • f (d8AngularMap z) = d8AngularGaussian D A b z :=
    d8AngularGaussian_pull D A b hz
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  refine ⟨(hC.1.mp hi).congr_fun he hm, ?_⟩
  rw [← setIntegral_congr_fun hm he, ← hC.2, Measure.volume_eq_prod]
  unfold f
  have hTE : (∫ u in Ioi (0 : ℝ), d8Transverse D A u) =
      Gamma (D - 1 / 2) * (A : ℂ) ^ (-(D - 1 / 2)) :=
    by simpa only [d8Transverse, mul_comm] using SchwingerProj.integral_ray hD' hA
  rw [setIntegral_prod_mul, setIntegral_univ, d8Longitudinal_integral hA b, hTE]
  have hpow : (A : ℂ) ^ (-(1 / 2 : ℂ)) * (A : ℂ) ^ (-(D - 1 / 2)) = (A : ℂ) ^ (-D) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hA.ne')]
    congr 1
    ring
  rw [← hpow]
  ring

end QED.DimReg
