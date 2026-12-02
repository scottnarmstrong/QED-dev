/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Int
import QED.ThreeLoopD.SetDMastersI12RHighSGood
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master `I₁₂`: exact decomposition of `R₁`

The two terms of `Φ₁` remaining after the split in
`QED/ThreeLoopD/SetDMastersI12RHighSBadR1Pt.lean` are the beta product
`E₁` and the two-dimensional log-generating integral `E₃`, times a beta factor.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The beta factor expressed as a ratio of gamma functions. -/
@[expose] noncomputable def i12HSBeta (p q : ℂ) : ℂ :=
  Gamma p * Gamma q / Gamma (p + q)

/-- The beta product from the term proportional to `X^(1-3ε)`. -/
@[expose] noncomputable def i12HSE1 (ε : ℂ) : ℂ :=
  (2 - 3 * ε) * i12HSBeta (2 * ε) (2 * ε) *
    i12HSBeta (1 - ε) (1 - ε) * i12HSBeta (2 - 2 * ε) (1 + ε)

/-- The bracket in the term proportional to `Y^(1-3ε)`. -/
@[expose] noncomputable def i12HSE3Bracket (ε : ℂ) (X : ℝ) : ℂ :=
  (((1 - X : ℝ) : ℂ) ^ (2 - 3 * ε) - 1) / (X : ℂ) + (2 - 3 * ε)

/-- The two-dimensional remainder of the term proportional to `Y^(1-3ε)`. -/
@[expose] noncomputable def i12HSE3Kernel (ε : ℂ) (t u : ℝ) : ℂ :=
  (t : ℂ) ^ (2 * ε - 1) * ((1 - t : ℝ) : ℂ) ^ (-ε) *
    ((u : ℂ) ^ ε * ((1 - u : ℝ) : ℂ) ^ (1 - 2 * ε)) * i12HSE3Bracket ε (u * t)

/-- The `E₃` integral after factoring out the `y` dependence. -/
@[expose] noncomputable def i12HSE3 (ε : ℂ) : ℂ :=
  ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, i12HSE3Kernel ε p.1 p.2

/-- Beta integral with parameters shifted by one in the power integrand. -/
theorem i12HS_beta_sub_one {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1))
      (Ioo 0 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (p - 1) * ((1 - u : ℝ) : ℂ) ^ (q - 1)) =
      i12HSBeta p q := by
  have h := i12HS_beta_unit (p := p - 1) (q := q - 1)
    (by simp only [sub_re, one_re]; linarith) (by simp only [sub_re, one_re]; linarith)
  simpa only [sub_add_cancel, i12HSBeta] using h

/-- Beta integral for the symmetric quadratic factor. -/
theorem i12HS_beta_c {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (p - 1)) (Ioo 0 1) ∧
    (∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (p - 1)) = i12HSBeta p p := by
  have he : ∀ y ∈ Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (p - 1) =
      (y : ℂ) ^ (p - 1) * ((1 - y : ℝ) : ℂ) ^ (p - 1) :=
    fun y hy => DimReg.cpow_ofReal_mul hy.1.le (sub_pos.mpr hy.2).le (p - 1)
  have h := i12HS_beta_sub_one hp hp
  exact ⟨h.1.congr_fun (fun y hy => (he y hy).symm) measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo he).trans h.2⟩

/-- The endpoint bound on the E₃ bracket. -/
theorem norm_i12HSE3Bracket_le {ε : ℂ} (hε : ε.re < 1 / 3)
    {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSE3Bracket ε X‖ ≤ 2 * ‖2 - 3 * ε‖ := by
  let a := 2 - 3 * ε
  have ha : 0 < (a - 1).re := by
    dsimp [a]
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have hev := i12_cpow_sub_eq (1 : ℝ) (1 - X) ha 0
  simp only [mul_zero, sub_zero, ofReal_one, one_cpow] at hev
  have hD : ‖((1 - X : ℝ) : ℂ) ^ a - 1‖ ≤ ‖a‖ * X := by
    rw [norm_sub_rev, hev]
    have h := i12_norm_int_le (M := 1) (by linarith [hX.1] : 1 - X ≤ 1) (w := a)
      (f := fun t : ℝ => (t : ℂ) ^ (a - 1)) (fun t ht => by
        have h₀ : 0 < t := (sub_pos.mpr hX.2).trans ht.1
        rw [norm_cpow_eq_rpow_re_of_pos h₀]
        exact Real.rpow_le_one h₀.le ht.2 ha.le)
    convert h using 1
    ring
  unfold i12HSE3Bracket
  change ‖(((1 - X : ℝ) : ℂ) ^ a - 1) / (X : ℂ) + a‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_real, Real.norm_of_nonneg hX.1.le]
  have h := (div_le_iff₀ hX.1).2 hD
  change _ ≤ 2 * ‖a‖
  linarith

/-- Absolute convergence of the two-dimensional E₃ integral. -/
theorem i12HSE3_integrable {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    IntegrableOn (fun p : ℝ × ℝ => i12HSE3Kernel ε p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (2 * ε - 1) * ((1 - t : ℝ) : ℂ) ^ (-ε)
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ ε * ((1 - u : ℝ) : ℂ) ^ (1 - 2 * ε)
  have hf : IntegrableOn f (Ioo 0 1) := (i12HS_beta_unit (by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith) (by simp only [neg_re]; linarith)).1
  have hg : IntegrableOn g (Ioo 0 1) := (i12HS_beta_unit (by linarith) (by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith)).1
  have hfg : IntegrableOn (fun p : ℝ × ℝ => f p.1 * g p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf.mul_prod hg
  have hm : Measurable (fun p : ℝ × ℝ => i12HSE3Kernel ε p.1 p.2) := by
    unfold i12HSE3Kernel i12HSE3Bracket
    fun_prop
  refine (hfg.norm.const_mul (2 * ‖2 - 3 * ε‖)).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_)
  have hX : p.2 * p.1 ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hp.2.1 hp.1.1,
    (mul_lt_of_lt_one_right hp.2.1 hp.1.2).trans hp.2.2⟩
  change ‖(f p.1 * g p.2) * i12HSE3Bracket ε (p.2 * p.1)‖ ≤ _
  rw [norm_mul, mul_comm (2 * ‖2 - 3 * ε‖)]
  exact mul_le_mul_of_nonneg_left (norm_i12HSE3Bracket_le h1 hX) (norm_nonneg (f p.1 * g p.2))

private theorem i12HS_R1_X_point (ε : ℂ) {c t u : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12Wt ε c t u * (2 - 3 * ε) * ((u * t : ℝ) : ℂ) ^ (1 - 3 * ε) =
      (2 - 3 * ε) * ((c : ℂ) ^ (2 * ε - 1) *
        (((t : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ (-ε)) *
          ((u : ℂ) ^ (1 - 2 * ε) * ((1 - u : ℝ) : ℂ) ^ ε))) := by
  have hv := sub_pos.mpr hu.2
  have he : ((c * t : ℝ) : ℂ) ^ (2 * ε - 1) * ((u * (1 - u) : ℝ) : ℂ) ^ ε *
      ((u * t : ℝ) : ℂ) ^ (1 - 3 * ε) =
      (c : ℂ) ^ (2 * ε - 1) * (t : ℂ) ^ (-ε) * (u : ℂ) ^ (1 - 2 * ε) *
        ((1 - u : ℝ) : ℂ) ^ ε := by
    rw [i12_cpow_lin (mul_pos hc ht.1), i12_cpow_lin (mul_pos hu.1 hv),
      i12_cpow_lin (mul_pos hu.1 ht.1), i12_cpow_lin hc, i12_cpow_lin ht.1, i12_cpow_lin hu.1,
      i12_cpow_lin hv, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
      Real.log_mul hc.ne' ht.1.ne', Real.log_mul hu.1.ne' hv.ne', Real.log_mul hu.1.ne' ht.1.ne']
    congr 1
    push_cast
    ring
  unfold i12Wt
  linear_combination ((2 - 3 * ε) * ((1 - t : ℝ) : ℂ) ^ (-ε)) * he

private theorem i12HS_R1_Y_point (ε : ℂ) {c t u : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12Wt ε c t u * ((((1 - u) * c : ℝ) : ℂ) ^ (1 - 3 * ε)) *
      i12HSE3Bracket ε (u * t) = (c : ℂ) ^ (-ε) * i12HSE3Kernel ε t u := by
  have hv := sub_pos.mpr hu.2
  have he : ((c * t : ℝ) : ℂ) ^ (2 * ε - 1) * ((u * (1 - u) : ℝ) : ℂ) ^ ε *
      (((1 - u) * c : ℝ) : ℂ) ^ (1 - 3 * ε) =
      (c : ℂ) ^ (-ε) * (t : ℂ) ^ (2 * ε - 1) * (u : ℂ) ^ ε *
        ((1 - u : ℝ) : ℂ) ^ (1 - 2 * ε) := by
    rw [i12_cpow_lin (mul_pos hc ht.1), i12_cpow_lin (mul_pos hu.1 hv),
      i12_cpow_lin (mul_pos hv hc), i12_cpow_lin hc, i12_cpow_lin ht.1, i12_cpow_lin hu.1,
      i12_cpow_lin hv, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
      Real.log_mul hc.ne' ht.1.ne', Real.log_mul hu.1.ne' hv.ne', Real.log_mul hv.ne' hc.ne']
    congr 1
    push_cast
    ring
  unfold i12Wt i12HSE3Kernel
  linear_combination (((1 - t : ℝ) : ℂ) ^ (-ε) * i12HSE3Bracket ε (u * t)) * he

/-- Exact separation of `R₁` in the positive regulator strip. -/
theorem i12HS_R1_split {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (hε₀ : 0 < ε.re) :
    i12R1 ε =
      (∫ p in i12Cube, i12HSR1Positive ε (p.1 * (1 - p.1)) p.2.1 p.2.2) -
      (∫ p in i12Cube, i12HSR1Negative ε (p.1 * (1 - p.1)) p.2.1 p.2.2) +
      i12HSE1 ε + i12HSBeta (1 - ε) (1 - ε) * i12HSE3 ε := by
  have hr : ε.re < 1 / 100 := (le_abs_self _).trans_lt ((abs_re_le_norm ε).trans_lt hε)
  let cy : ℝ → ℝ := fun y => y * (1 - y)
  let X : ℝ × ℝ × ℝ → ℂ := fun p => (2 - 3 * ε) * (((cy p.1 : ℝ) : ℂ) ^ (2 * ε - 1) *
    (((p.2.1 : ℂ) ^ (-ε) * ((1 - p.2.1 : ℝ) : ℂ) ^ (-ε)) *
      ((p.2.2 : ℂ) ^ (1 - 2 * ε) * ((1 - p.2.2 : ℝ) : ℂ) ^ ε)))
  let Y : ℝ × ℝ × ℝ → ℂ := fun p => ((cy p.1 : ℝ) : ℂ) ^ (-ε) *
    i12HSE3Kernel ε p.2.1 p.2.2
  let P : ℝ × ℝ × ℝ → ℂ := fun p => i12HSR1Positive ε (cy p.1) p.2.1 p.2.2
  let N : ℝ × ℝ × ℝ → ℂ := fun p => i12HSR1Negative ε (cy p.1) p.2.1 p.2.2
  have hs : MeasurableSet i12Cube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hEq : ∀ p ∈ i12Cube,
      i12Wt ε (cy p.1) p.2.1 p.2.2 * i12Phi1 ε (p.2.2 * p.2.1)
        ((1 - p.2.2) * cy p.1) = ((P p - N p) + X p) + Y p := by
    intro p hp
    have hc : 0 < cy p.1 := mul_pos hp.1.1 (sub_pos.mpr hp.1.2)
    have ht := hp.2.1
    have hu := hp.2.2
    have hx : p.2.2 * p.2.1 ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hu.1 ht.1,
      (mul_lt_of_lt_one_right hu.1 ht.2).trans hu.2⟩
    have hy : 0 < (1 - p.2.2) * cy p.1 := mul_pos (sub_pos.mpr hu.2) hc
    have hX := i12HS_R1_X_point ε hc ht hu
    have hY := i12HS_R1_Y_point ε hc ht hu
    rw [i12HS_Phi1_split ε hx hy]
    dsimp only [P, N, X, Y, i12HSR1Positive, i12HSR1Negative]
    rw [← hX, ← hY, i12HSE3Bracket]
    ring
  have hr₂ : 0 < (2 * ε).re := by simp; linarith
  have h₂ : 0 < (1 - ε).re := by simp; linarith
  have h₃ : 0 < (2 - 2 * ε).re := by simp; linarith
  have h₄ : 0 < (1 + ε).re := by simp; linarith
  obtain ⟨hiY, hvY⟩ := i12HS_beta_c h₂
  rw [show (1 - ε) - 1 = -ε by ring] at hiY hvY
  obtain ⟨hiX, hvX⟩ := i12HS_beta_c hr₂
  obtain ⟨hit, hvt⟩ := i12HS_beta_sub_one h₂ h₂
  rw [show (1 - ε) - 1 = -ε by ring] at hit hvt
  obtain ⟨hiu, hvu⟩ := i12HS_beta_sub_one h₃ h₄
  rw [show (2 - 2 * ε) - 1 = 1 - 2 * ε by ring, show (1 + ε) - 1 = ε by ring] at hiu hvu
  obtain ⟨hPi, hNi⟩ := integrableOn_i12HSR1Phi0_terms hε hε₀
  have hX : IntegrableOn X i12Cube := by
    unfold i12Cube IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
    exact (hiX.mul_prod (hit.mul_prod hiu)).const_mul _
  have hY : IntegrableOn Y i12Cube := by
    unfold i12Cube IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hiY.mul_prod (i12HSE3_integrable hε₀ (by linarith))
  have hPX : IntegrableOn (fun p => (P p - N p) + X p) i12Cube := (hPi.sub hNi).add hX
  have hPN : IntegrableOn (fun p => P p - N p) i12Cube := hPi.sub hNi
  unfold i12R1
  change (∫ p in i12Cube, i12Wt ε (cy p.1) p.2.1 p.2.2 *
    i12Phi1 ε (p.2.2 * p.2.1) ((1 - p.2.2) * cy p.1)) = _
  have hP : IntegrableOn P i12Cube := hPi
  have hN : IntegrableOn N i12Cube := hNi
  rw [setIntegral_congr_fun hs hEq, integral_add hPX hY, integral_add hPN hX,
    integral_sub hP hN]
  have hXE : (∫ p in i12Cube, X p) = i12HSE1 ε := by
    unfold i12Cube
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    dsimp only [X, cy]
    rw [integral_const_mul, integral_prod_mul
      (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (2 * ε - 1))
      (fun z : ℝ × ℝ => ((z.1 : ℂ) ^ (-ε) * ((1 - z.1 : ℝ) : ℂ) ^ (-ε)) *
        ((z.2 : ℂ) ^ (1 - 2 * ε) * ((1 - z.2 : ℝ) : ℂ) ^ ε)),
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul
        (fun t : ℝ => (t : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ (-ε))
        (fun u : ℝ => (u : ℂ) ^ (1 - 2 * ε) * ((1 - u : ℝ) : ℂ) ^ ε),
      hvX, hvt, hvu, i12HSE1]
    ring
  have hYE : (∫ p in i12Cube, Y p) = i12HSBeta (1 - ε) (1 - ε) * i12HSE3 ε := by
    unfold i12Cube
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    dsimp only [Y, cy]
    rw [integral_prod_mul (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε))
      (fun z : ℝ × ℝ => i12HSE3Kernel ε z.1 z.2), hvY, i12HSE3]
  rw [hXE, hYE]

end QED.ThreeLoopD
