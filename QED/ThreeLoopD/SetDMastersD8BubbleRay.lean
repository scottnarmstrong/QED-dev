/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI13Def
public import QED.DimReg.ThreeLoopVal8PairCone
import QED.DimReg.TwoLoopBridgeSchwingerProj
import QED.DimReg.BetaPrimeNested
import QED.ThreeLoopD.SetDMastersI9Analytic

/-!
# Schwinger parameters for a massive bubble

The two positive parameters separate into a fraction and a scale.
The scale integral gives the factor `Gamma ε`. A separate norm estimate
controls the squared bubble in the radial integral.
-/

public section

open MeasureTheory Set Complex QED.DimReg

namespace QED.ThreeLoopD

/-- The two Schwinger parameters of a unit-mass bubble at squared momentum `t`. -/
@[expose]
noncomputable def d8BubbleRay (ε : ℂ) (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 + p.2 : ℝ) : ℂ) ^ (ε - 2) *
    exp (-((p.1 + p.2 + t * (p.1 * p.2 / (p.1 + p.2)) : ℝ) : ℂ))

private noncomputable def betaRay (ε : ℂ) (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (ε - 1) * exp (-(((1 + t * (p.2 * (1 - p.2))) * p.1 : ℝ) : ℂ))

private theorem betaRay_pull (ε : ℂ) (t : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :
    pairCone (d8BubbleRay ε t) p = betaRay ε t p := by
  let r := p.1
  let x := p.2
  have hr : 0 < r := hp.1
  have hsum : r * x + r * (1 - x) = r := by ring
  have hprod : r * x * (r * (1 - x)) / r = r * (x * (1 - x)) := by
    field_simp [hr.ne']
  have hpw : (r : ℂ) * (r : ℂ) ^ (ε - 2) = (r : ℂ) ^ (ε - 1) := by
    conv_lhs => arg 1; rw [← cpow_one (r : ℂ)]
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), show 1 + (ε - 2) = ε - 1 by ring]
  unfold pairCone d8BubbleRay betaRay
  change r • ((↑(r * x + r * (1 - x)) : ℂ) ^ (ε - 2) *
    exp (-((r * x + r * (1 - x) +
      t * ((r * x) * (r * (1 - x)) / (r * x + r * (1 - x))) : ℝ) : ℂ))) = _
  rw [hsum, hprod, Complex.real_smul, ← mul_assoc, hpw]
  have H : r + t * (r * (x * (1 - x))) = (1 + t * (x * (1 - x))) * r := by ring
  rw [H]

/-- Integrating the Schwinger pair gives the master bubble with its Gamma factor. -/
theorem d8_integral_bubbleRay {ε : ℂ} (hε : 0 < ε.re) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (d8BubbleRay ε t) (Ioi 0 ×ˢ Ioi 0) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), d8BubbleRay ε t p) = Gamma ε * i13Bub ε t := by
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 1
  have hm : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hr : IntegrableOn (fun r : ℝ => r ^ (ε.re - 1) * Real.exp (-r)) (Ioi 0) := by
    have H : IntegrableOn (fun r : ℝ => ‖(r : ℂ) ^ (ε - 1) *
        exp (-(((1 : ℝ) * r : ℝ) : ℂ))‖) (Ioi 0) :=
      (SchwingerProj.integrableOn_ray (a := ε) hε zero_lt_one).norm
    refine H.congr_fun (fun r hr => ?_) measurableSet_Ioi
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr, norm_exp]
    simp
  have hMajor : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (ε.re - 1) * Real.exp (-p.1)) S := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hr.mul_prod
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo 0 1)))
  have hi : IntegrableOn (betaRay ε t) S := by
    refine hMajor.mono' (by unfold betaRay; fun_prop)
      (ae_restrict_of_forall_mem hm fun p hp => ?_)
    have hx : 0 < p.2 * (1 - p.2) := i9_c_pos hp.2
    have hr : 0 < p.1 := hp.1
    unfold betaRay
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr, norm_exp, neg_re, ofReal_re, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (mul_nonneg ht hx.le) hr.le])) (Real.rpow_nonneg hr.le _)
  have he : ∀ p ∈ S, pairCone (d8BubbleRay ε t) p = betaRay ε t p :=
    fun p hp => betaRay_pull ε t hp
  refine ⟨(integrableOn_pairCone_iff _).mp (hi.congr_fun (fun p hp => (he p hp).symm) hm), ?_⟩
  rw [integral_eq_pairCone, setIntegral_congr_fun hm he]
  unfold IntegrableOn S at hi
  rw [show S = Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at ⊢
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [integral_prod_symm _ hi]
  have H (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ∫ r in Ioi (0 : ℝ), betaRay ε t (r, x) =
        Gamma ε * ((1 + t * (x * (1 - x)) : ℝ) : ℂ) ^ (-ε) := by
    have h : 0 < 1 + t * (x * (1 - x)) := by
      have := mul_nonneg ht (i9_c_pos hx).le
      linarith
    simpa only [betaRay, mul_comm (Gamma ε)] using SchwingerProj.integral_ray hε h
  rw [setIntegral_congr_fun measurableSet_Ioo H, integral_const_mul]
  unfold i13Bub
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

/-- The absolute bubble integral at complex `ε` has the corresponding real exponent. -/
theorem d8_norm_bubbleRay {ε : ℂ} {t : ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    ‖d8BubbleRay ε t p‖ = (d8BubbleRay (ε.re : ℂ) t p).re := by
  have h : 0 < p.1 + p.2 := add_pos hp.1 hp.2
  rw [d8BubbleRay, d8BubbleRay, norm_mul, norm_cpow_eq_rpow_re_of_pos h, norm_exp]
  simp only [sub_re, re_ofNat, neg_re, ofReal_re]
  rw [← ofReal_ofNat (n := 2), ← ofReal_sub, ← ofReal_cpow h.le, ← ofReal_neg,
    ← ofReal_exp, ← ofReal_mul, ofReal_re]

/-- The integrated absolute value is the real-dimensional bubble. -/
theorem d8_integral_norm_bubbleRay {ε : ℂ} (hε : 0 < ε.re) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ‖d8BubbleRay ε t p‖) =
      (Gamma (ε.re : ℂ) * i13Bub (ε.re : ℂ) t).re := by
  obtain ⟨hi, hI⟩ := d8_integral_bubbleRay (ε := (ε.re : ℂ)) (by simpa using hε) ht
  rw [← hI, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
    (fun _ hp => d8_norm_bubbleRay hp)]
  exact integral_re hi

/-- For nonnegative real part, the bubble decays at least as the massless power. -/
theorem d8_norm_i13Bub_le_tail {ε : ℂ} {t : ℝ} (hε : 0 ≤ ε.re) (hε' : ε.re < 1)
    (ht : 0 < t) :
    ‖i13Bub ε t‖ ≤ (∫ x in Ioo (0 : ℝ) 1, (x * (1 - x)) ^ (-ε.re)) * t ^ (-ε.re) := by
  have h := integrableOn_mul_one_sub_rpow_Ioo (show -1 < -ε.re by linarith)
  unfold i13Bub
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (h.mul_const _) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
  have hc := i9_c_pos hx
  have ht' : 0 < 1 + x * (1 - x) * t := by positivity
  rw [norm_cpow_eq_rpow_re_of_pos ht', neg_re, ← Real.mul_rpow hc.le ht.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc ht) (by linarith) (neg_nonpos.mpr hε)

end QED.ThreeLoopD
