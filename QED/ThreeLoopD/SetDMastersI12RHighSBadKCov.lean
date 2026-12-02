/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPhiSub
import QED.ThreeLoopD.SetDMastersI12RHighSBadRho
import QED.ThreeLoopD.SetDMastersI12RHighPt
import QED.DimReg.BetaPrimeNested

/-!
# Set (d), master I₁₂: quadratic coordinate for the bulk ratio kernel

The symmetry of (y(1-y)) and the inverse square-root variable for the
scale put the bulk kernel into a second difference of positive powers.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The subtracted ratio integrated over the quadratic parameter at fixed Mellin scale. -/
@[expose] noncomputable def i12HSBadKParam (ε : ℂ) (z : ℝ) : ℂ :=
  ∫ y in Ioo (0 : ℝ) 1, (((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1)) *
    i12HSBadPhiSub ε (z / (y * (1 - y)))

/-- Mellin scale in the inverse square-root coordinate. -/
@[expose] noncomputable def i12HSBadKScale (x : ℝ) : ℝ :=
  (1 - x ^ 2) / (4 * x ^ 2)

/-- The base (1-sigma^2) of the beta weight. -/
@[expose] def i12HSBadKUnit (σ : ℝ) : ℝ := 1 - σ ^ 2

/-- The base (1-x^2 sigma^2) of the parametric moment. -/
@[expose] def i12HSBadKQuadratic (x σ : ℝ) : ℝ := 1 - x ^ 2 * σ ^ 2

/-- Homogeneous second difference after transport to the quadratic coordinate. -/
@[expose] noncomputable def i12HSBadKSigma (ε : ℂ) (x σ : ℝ) : ℂ :=
  let t := i12HSBadKUnit σ
  let k := x ^ 2
  let q := i12HSBadKUnit x
  let g := i12HSBadKQuadratic x σ
  let a := 2 - 3 * ε
  (t : ℂ) ^ (2 * ε - 2) *
    ((g : ℂ) ^ a - (q : ℂ) ^ a - a * ((k * t : ℝ) : ℂ) * (q : ℂ) ^ (a - 1) -
      ((k * t : ℝ) : ℂ) ^ a)

private theorem i12HSBadK_cpow_div {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (a : ℂ) :
    ((z / c : ℝ) : ℂ) ^ a = (z : ℂ) ^ a * (c : ℂ) ^ (-a) := by
  rw [div_eq_mul_inv, DimReg.cpow_ofReal_mul hz.le (inv_nonneg.mpr hc.le),
    DimReg.ofReal_inv_cpow hc]

private theorem i12HSBadK_point (ε : ℂ) {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    let a := 2 - 3 * ε
    (c : ℂ) ^ (-ε - 1) * i12HSBadPhiSub ε (z / c) =
      (c : ℂ) ^ (2 * ε - 2) / (z : ℂ) *
        (((z + c : ℝ) : ℂ) ^ a - (z : ℂ) ^ a -
          a * (c : ℂ) * (z : ℂ) ^ (a - 1) - (c : ℂ) ^ a) := by
  let a := 2 - 3 * ε
  have hc' := ofReal_ne_zero.mpr hc.ne'
  have hz' := ofReal_ne_zero.mpr hz.ne'
  have hP : (c : ℂ) ^ (-ε - 1) * (c : ℂ) * (c : ℂ) ^ (-a) =
      (c : ℂ) ^ (2 * ε - 2) := by
    conv_lhs => arg 1; arg 2; rw [← cpow_one (c : ℂ)]
    rw [← cpow_add _ _ hc', ← cpow_add _ _ hc']
    unfold a
    congr 1
    ring
  have hZ : (z : ℂ) ^ (-3 * ε) * (z : ℂ) = (z : ℂ) ^ (a - 1) := by
    conv_lhs => arg 2; rw [← cpow_one (z : ℂ)]
    rw [← cpow_add _ _ hz']
    unfold a
    congr 1
    ring
  have hC : (c : ℂ) ^ (-(-3 * ε)) = ((c : ℂ) ^ (-a) * (c : ℂ)) * (c : ℂ) := by
    conv_rhs => arg 1; arg 2; rw [← cpow_one (c : ℂ)]
    conv_rhs => arg 2; rw [← cpow_one (c : ℂ)]
    rw [← cpow_add _ _ hc', ← cpow_add _ _ hc']
    unfold a
    congr 1
    ring
  have h1 : (c : ℂ) ^ a * (c : ℂ) ^ (-a) = 1 := by
    rw [← cpow_add _ _ hc', add_neg_cancel, cpow_zero]
  have hN : z / c + 1 = (z + c) / c := by field_simp
  unfold i12HSBadPhiSub i12Phi0
  rw [hN, i12HSBadK_cpow_div hc (add_pos hz hc), i12HSBadK_cpow_div hc hz,
    i12HSBadK_cpow_div hc hz, mul_one, ofReal_one, one_cpow, ofReal_div]
  change ((c : ℂ) ^ (-ε - 1) *
    (((((z + c : ℝ) : ℂ) ^ a * (c : ℂ) ^ (-a) -
        (z : ℂ) ^ a * (c : ℂ) ^ (-a) - 1) / ((z : ℂ) / (c : ℂ))) -
      a * ((z : ℂ) ^ (-3 * ε) * (c : ℂ) ^ (-(-3 * ε))))) =
      (c : ℂ) ^ (2 * ε - 2) / (z : ℂ) *
        ((((z + c : ℝ) : ℂ) ^ a) - (z : ℂ) ^ a -
          a * (c : ℂ) * (z : ℂ) ^ (a - 1) - (c : ℂ) ^ a)
  rw [hC, div_div_eq_mul_div, ← hP, ← hZ]
  field_simp [hz']
  linear_combination ((c : ℂ) ^ (-ε - 1)) * h1

private theorem i12HSBadK_sigma_point (ε : ℂ) {x σ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hs : σ ∈ Ioo (0 : ℝ) 1) :
    let a := 2 - 3 * ε
    let c := i12HSBadKUnit σ / 4
    let z := i12HSBadKScale x
    (c : ℂ) ^ (-ε - 1) * i12HSBadPhiSub ε (z / c) =
      (4 : ℂ) ^ (-(2 * ε - 2)) * ((4 * x ^ 2 : ℝ) : ℂ) ^ (-a) / (z : ℂ) *
        i12HSBadKSigma ε x σ := by
  let t := i12HSBadKUnit σ
  let k := x ^ 2
  let q := i12HSBadKUnit x
  let g := i12HSBadKQuadratic x σ
  let v := 4 * k
  let a := 2 - 3 * ε
  let c := t / 4
  let z := i12HSBadKScale x
  have ht : 0 < t := by unfold t i12HSBadKUnit; nlinarith [hs.1, hs.2]
  have hq : 0 < q := by unfold q i12HSBadKUnit; nlinarith [hx.1, hx.2]
  have hk : 0 < k := sq_pos_of_pos hx.1
  have hv : 0 < v := by positivity
  have hgE : g = q + k * t := by unfold g q k t i12HSBadKUnit i12HSBadKQuadratic; ring
  have hg : 0 < g := hgE.symm ▸ add_pos hq (mul_pos hk ht)
  have hc : 0 < c := div_pos ht (by norm_num)
  have hz : 0 < z := div_pos hq hv
  have hE : z + c = g / v := by
    rw [hgE]
    change q / v + t / 4 = _
    field_simp [hv.ne']
    unfold v
    ring
  have hEc : c = (k * t) / v := by
    change t / 4 = _
    field_simp
    unfold v
    ring
  have hP :
      a * ((k * t / v : ℝ) : ℂ) * ((q / v : ℝ) : ℂ) ^ (a - 1) =
        (v : ℂ) ^ (-a) * a * ((k * t : ℝ) : ℂ) * (q : ℂ) ^ (a - 1) := by
    rw [i12HSBadK_cpow_div hv hq, ofReal_div, div_eq_mul_inv]
    have hW : (v : ℂ)⁻¹ * (v : ℂ) ^ (-(a - 1)) = (v : ℂ) ^ (-a) := by
      conv_lhs => arg 1; rw [← cpow_one (v : ℂ), ← cpow_neg]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hv.ne')]
      congr 1
      ring
    linear_combination a * ((k * t : ℝ) : ℂ) * (q : ℂ) ^ (a - 1) * hW
  change (c : ℂ) ^ (-ε - 1) * i12HSBadPhiSub ε (z / c) =
    (4 : ℂ) ^ (-(2 * ε - 2)) * (v : ℂ) ^ (-a) / (z : ℂ) * i12HSBadKSigma ε x σ
  rw [i12HSBadK_point ε hc hz, hE]
  have hc0 : (c : ℂ) ^ (2 * ε - 2) = (t : ℂ) ^ (2 * ε - 2) * (4 : ℂ) ^ (-(2 * ε - 2)) := by
    simpa only [ofReal_ofNat] using i12HSBadK_cpow_div (by norm_num : (0 : ℝ) < 4) ht (2 * ε - 2)
  rw [hc0, hEc, show z = q / v from rfl, hP, i12HSBadK_cpow_div hv hg,
    i12HSBadK_cpow_div hv hq, i12HSBadK_cpow_div hv (mul_pos hk ht)]
  change _ = _ * ((t : ℂ) ^ (2 * ε - 2) * ((g : ℂ) ^ a - (q : ℂ) ^ a -
    a * ((k * t : ℝ) : ℂ) * (q : ℂ) ^ (a - 1) - ((k * t : ℝ) : ℂ) ^ a))
  ring

private theorem i12HSBadK_fibre_integrable {ε : ℂ} (hε : ‖ε‖ < 1 / 100) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1) *
      i12HSBadPhiSub ε (z / (y * (1 - y)))) (Ioo 0 1) := by
  let B : ℝ → ℂ := fun y => ((y * (1 - y) : ℝ) : ℂ) ^ (-(7 / 8) : ℂ)
  have hi : IntegrableOn B (Ioo 0 1) := by
    have h := (i12HS_beta_c (p := 1 / 8) (by norm_num)).1
    simpa only [show (1 / 8 : ℂ) - 1 = -(7 / 8) by norm_num] using h
  have hm : Measurable (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1) *
      i12HSBadPhiSub ε (z / (y * (1 - y)))) := by
    unfold i12HSBadPhiSub i12Phi0
    fun_prop
  refine (hi.norm.const_mul (27 * z ^ (-(1 / 4) : ℝ))).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_)
  let c := y * (1 - y)
  have hc : 0 < c := mul_pos hy.1 (sub_pos.mpr hy.2)
  have hc₁ : c ≤ 1 := by unfold c; nlinarith [hy.2, sq_nonneg y]
  have hR := abs_le.mp ((abs_re_le_norm ε).trans hε.le)
  change ‖(c : ℂ) ^ (-ε - 1) * i12HSBadPhiSub ε (z / c)‖ ≤ 27 * z ^ (-(1 / 4) : ℝ) * ‖B y‖
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hc, sub_re, neg_re, one_re]
  calc
    _ ≤ c ^ (-ε.re - 1) * (27 * (z / c) ^ (-(1 / 4) : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_i12HSBadPhiSub_le hε (div_pos hz hc))
        (Real.rpow_nonneg hc.le _)
    _ = 27 * z ^ (-(1 / 4) : ℝ) * c ^ (-ε.re - 3 / 4) := by
      rw [Real.div_rpow hz.le hc.le, show c ^ (-ε.re - 3 / 4) =
        c ^ (-ε.re - 1) / c ^ (-(1 / 4) : ℝ) by rw [← Real.rpow_sub hc]; congr 1; ring]
      ring
    _ ≤ _ := by
      change _ ≤ (27 * z ^ (-(1 / 4) : ℝ)) * ‖(c : ℂ) ^ (-(7 / 8) : ℂ)‖
      rw [norm_cpow_eq_rpow_re_of_pos hc]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc hc₁ ?_)
        (by positivity)
      norm_num
      linarith [hR.1]

/-- Fixed scale has an absolutely convergent quadratic beta-weight representation. -/
theorem i12HSBadKParam_eq_sigma {ε : ℂ} (hε : ‖ε‖ < 1 / 100) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (i12HSBadKSigma ε x) (Ioo 0 1) ∧
    i12HSBadKParam ε (i12HSBadKScale x) =
      (4 : ℂ) ^ (-(2 * ε - 2)) * ((4 * x ^ 2 : ℝ) : ℂ) ^ (-(2 - 3 * ε)) /
        (i12HSBadKScale x : ℂ) * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKSigma ε x σ) := by
  let z := i12HSBadKScale x
  let f : ℝ → ℂ := fun c => (c : ℂ) ^ (-ε - 1) * i12HSBadPhiSub ε (z / c)
  let A := (4 : ℂ) ^ (-(2 * ε - 2)) * ((4 * x ^ 2 : ℝ) : ℂ) ^ (-(2 - 3 * ε)) / (z : ℂ)
  have hz : 0 < z := by
    unfold z i12HSBadKScale
    exact div_pos (by nlinarith [hx.1, hx.2]) (by positivity [hx.1])
  have hA : A ≠ 0 := by
    unfold A
    have hh : (4 * x ^ 2 : ℝ) ≠ 0 := by positivity [hx.1]
    exact div_ne_zero (mul_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
      (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hh))))
      (ofReal_ne_zero.mpr hz.ne')
  obtain ⟨hi, hv⟩ := i12HS_symmetrize_c_fibre (f := f) (i12HSBadK_fibre_integrable hε hz)
  let G : ℝ → ℂ := fun σ => f (i12HSBadKUnit σ / 4)
  have hf : (fun ρ : ℝ => f (ρ * i12H ρ)) = fun s => G (1 - s) := by
    funext s
    unfold G i12HSBadKUnit i12H
    congr 1
    ring
  rw [hf] at hi hv
  have hcov : (∫ s in Ioo (0 : ℝ) 1, G (1 - s)) = ∫ s in Ioo (0 : ℝ) 1, G s := by
    have h := intervalIntegral.integral_comp_sub_left G 1 (a := 0) (b := 1)
    simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] using h
  have hi' : IntegrableOn G (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
    have h := hi.comp_sub_left 1
    simpa [sub_sub_cancel] using h.symm
  have he : EqOn G (fun σ => A * i12HSBadKSigma ε x σ) (Ioo 0 1) := by
    intro σ hσ
    exact i12HSBadK_sigma_point ε hx hσ
  have hiA := IntegrableOn.congr_fun hi' he measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · have hh := hiA.const_mul A⁻¹
    refine IntegrableOn.congr_fun hh ?_ measurableSet_Ioo
    intro σ _
    change A⁻¹ * (A * i12HSBadKSigma ε x σ) = _
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  · change (∫ y in Ioo (0 : ℝ) 1, f (y * (1 - y))) = _
    rw [hv, hcov, setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]

end QED.ThreeLoopD
