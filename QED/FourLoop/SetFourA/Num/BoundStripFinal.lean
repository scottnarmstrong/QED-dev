/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundRatioFinal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The bound in the strip

`stripBound`: the statement `StripBound` of the contract, for the integral over the shapes as a
function of the complex logarithm of the scale.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The shapes. -/
def shapes : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The continuation of `scaleIntegral`. -/
noncomputable def scaleC (z : ℂ) : ℂ := ∫ p in shapes, shapeC (cexp z) p.1 p.2

theorem measurableSet_shapes : MeasurableSet shapes := measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_shapes : volume shapes = 1 := by
  rw [shapes, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The open set of the logarithms of the scale. -/
def scaleSet (C : ℝ) : Set ℂ :=
  {z | ratioFactor < Real.cos z.im} ∩ {z | (1 + max 0 z.re) ^ 2 * Real.exp z.re ^ 2 < C}

theorem isOpen_scaleSet (C : ℝ) : IsOpen (scaleSet C) :=
  (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

theorem growth_cexp (z : ℂ) : growth (cexp z) = logGrowth z.re := by
  rw [growth, logGrowth, norm_exp, Real.log_exp]

theorem scalePoint_exp {z : ℂ} (h : ratioFactor ≤ Real.cos z.im) {p : ℝ × ℝ} (hp : p ∈ shapes) :
    ScalePoint (cexp z) p.1 p.2 := by
  refine ⟨norm_pos_iff.2 (exp_ne_zero z), ?_, hp.1.1, hp.1.2.le, hp.2.1.le, hp.2.2.le⟩
  rw [norm_exp, exp_re, mul_comm]
  gcongr

theorem rootRatio_real {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1) : RootRatio r := by
  refine ⟨?_, ?_⟩
  · rw [norm_real, Real.norm_of_nonneg h₀.le]
    linarith
  · rw [ofReal_re]
    linarith

theorem continuousOn_shapes {z : ℂ} (h : ratioFactor ≤ Real.cos z.im) :
    ContinuousOn (fun p : ℝ × ℝ ↦ shapeC (cexp z) p.1 p.2) shapes := by
  intro p hp
  have k := continuousAt_shapeC (scale_regular (scalePoint_exp h hp))
    (rootRatio_real hp.1.1 hp.1.2) hp.2.1.le hp.2.2.le
  have c : ContinuousAt (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), p.2)) p := by fun_prop
  exact (ContinuousAt.comp (g := fun q : ℂ × ℝ ↦ shapeC (cexp z) q.1 q.2)
    (f := fun p : ℝ × ℝ ↦ ((p.1 : ℂ), p.2)) (x := p) k c).continuousWithinAt

/-- The majorant in the strip. -/
theorem shape_bound {z : ℂ} (h : ratioFactor ≤ Real.cos z.im) {p : ℝ × ℝ} (hp : p ∈ shapes) :
    ‖shapeC (cexp z) p.1 p.2‖ ≤ scaleConst * logGrowth z.re ^ 2 *
      min (Real.exp z.re ^ 2) (1 / (1 + p.1 ^ 2 * Real.exp z.re ^ 2)) := by
  have k := scale_bound (scalePoint_exp h hp) (isAreaRoot_shape p.1 hp.2.1.le hp.2.2.le)
  rwa [growth_cexp, norm_exp] at k

theorem scaleConst_pos : 0 < scaleConst := by
  rw [scaleConst]
  norm_num

/-- **The integral over the shapes is holomorphic in the strip.** -/
theorem differentiableAt_scaleC {z : ℂ} (h : ratioFactor < Real.cos z.im) :
    DifferentiableAt ℂ scaleC z := by
  set C := (1 + max 0 z.re) ^ 2 * Real.exp z.re ^ 2 + 1 with hC
  have mem : z ∈ scaleSet C := ⟨h, by rw [mem_ofPred_eq, hC]; linarith⟩
  have fin : volume shapes ≠ ⊤ := by simp [volume_shapes]
  unfold scaleC
  refine differentiableAt_integral (B := fun _ ↦ scaleConst * C)
    ((isOpen_scaleSet C).mem_nhds mem) (fun y hy ↦
      (continuousOn_shapes hy.1.le).aestronglyMeasurable measurableSet_shapes)
      (integrableOn_const fin) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_shapes).2 (ae_of_all _ fun p hp y hy ↦ ?_)
    refine (shape_bound hy.1.le hp).trans ?_
    have := scaleConst_pos
    calc _ ≤ scaleConst * logGrowth y.re ^ 2 * Real.exp y.re ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ = scaleConst * ((1 + max 0 y.re) ^ 2 * Real.exp y.re ^ 2) := by
          rw [logGrowth, mul_assoc]
      _ ≤ _ := by
          gcongr
          exact (show (1 + max 0 y.re) ^ 2 * Real.exp y.re ^ 2 < C from hy.2).le
  · refine (ae_restrict_iff' measurableSet_shapes).2 (ae_of_all _ fun p hp y hy ↦ ?_)
    have k := differentiableAt_weightedC (scale_regular (scalePoint_exp hy.1.le hp))
      (√(1 - p.2 ^ 2) * rootC p.1 p.2)
    have e : DifferentiableAt ℂ cexp y := by fun_prop
    exact DifferentiableAt.comp y
      (g := fun v : (ℂ × ℂ × ℂ) × ℂ ↦ weightedC v.1.1 v.1.2.1 v.1.2.2 v.2)
      (f := fun y : ℂ ↦ ((cexp y, (p.1 : ℂ), (p.2 : ℂ)), (√(1 - p.2 ^ 2) : ℂ) * rootC p.1 p.2)) k
      ((e.prodMk (differentiableAt_const _)).prodMk (differentiableAt_const _))

theorem scaleC_ofReal (x : ℝ) : scaleC x = (scaleIntegral x : ℂ) := by
  have h : ratioFactor ≤ Real.cos (x : ℂ).im := by
    rw [ofReal_im, Real.cos_zero, ratioFactor]
    norm_num
  have int : IntegrableOn (fun p : ℝ × ℝ ↦ shapeC (cexp x) p.1 p.2) shapes := by
    have fin : volume shapes ≠ ⊤ := by simp [volume_shapes]
    refine Integrable.mono' (g := fun _ ↦ scaleConst * logGrowth x ^ 2 * Real.exp x ^ 2)
      (integrableOn_const fin) ((continuousOn_shapes h).aestronglyMeasurable measurableSet_shapes)
      ((ae_restrict_iff' measurableSet_shapes).2 (ae_of_all _ fun p hp ↦
        (shape_bound h hp).trans ?_))
    have := scaleConst_pos
    rw [ofReal_re]
    gcongr
    exact min_le_left _ _
  rw [scaleC, shapes, Measure.volume_eq_prod, setIntegral_prod _ int, scaleIntegral,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have := ratioC_ofReal (x := x) hr
  rw [ofReal_exp] at this
  exact this

theorem integral_ratio {m : ℝ} (hm : 0 < m) :
    ∫ r in Ioo (0 : ℝ) 1, 1 / (1 + r ^ 2 * m ^ 2) ≤ 2 / m := by
  have e : ∀ r : ℝ, 1 / (1 + r ^ 2 * m ^ 2) = 1 / (1 + (r * m) ^ 2) := fun r ↦ by rw [mul_pow]
  simp_rw [e]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun t ↦ 1 / (1 + t ^ 2)) hm.ne',
    integral_one_div_one_add_sq, zero_mul, Real.arctan_zero, sub_zero, one_mul, smul_eq_mul,
    div_eq_inv_mul]
  gcongr
  linarith [Real.arctan_lt_pi_div_two m, Real.pi_lt_d2]

theorem norm_scaleC_le {z : ℂ} (h : ratioFactor ≤ Real.cos z.im) :
    ‖scaleC z‖ ≤ scaleConst * logGrowth z.re ^ 2 * min (Real.exp z.re ^ 2)
      (2 / Real.exp z.re) := by
  have hm := Real.exp_pos z.re
  have hC := scaleConst_pos
  have hD : 0 ≤ scaleConst * logGrowth z.re ^ 2 := by positivity
  rw [mul_min_of_nonneg _ _ hD]
  refine le_min ?_ ?_
  · have k := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := shapes)
      (f := fun p : ℝ × ℝ ↦ shapeC (cexp z) p.1 p.2)
      (C := scaleConst * logGrowth z.re ^ 2 * Real.exp z.re ^ 2) (by simp [volume_shapes])
      fun p hp ↦ (shape_bound h hp).trans (by gcongr; exact min_le_left _ _)
    simpa [scaleC, Measure.real, volume_shapes] using k
  · have cont : Continuous fun p : ℝ × ℝ ↦ scaleConst * logGrowth z.re ^ 2 *
        (1 / (1 + p.1 ^ 2 * Real.exp z.re ^ 2)) := by
      refine continuous_const.mul (continuous_const.div (by fun_prop) fun p ↦ ?_)
      positivity
    have int : IntegrableOn (fun p : ℝ × ℝ ↦ scaleConst * logGrowth z.re ^ 2 *
        (1 / (1 + p.1 ^ 2 * Real.exp z.re ^ 2))) shapes :=
      (cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    refine (norm_integral_le_of_norm_le int ((ae_restrict_iff' measurableSet_shapes).2
      (ae_of_all _ fun p hp ↦ (shape_bound h hp).trans (by
        gcongr
        exact min_le_right _ _)))).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hD
    have s := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun r : ℝ ↦ 1 / (1 + r ^ 2 * Real.exp z.re ^ 2)) (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) (Ioo 0 1)
    simp only [mul_one] at s
    rw [shapes, Measure.volume_eq_prod, s]
    simpa using integral_ratio hm

theorem ratioFactor_lt_cos {x : ℝ} (h : |x| ≤ turnBound) : ratioFactor < Real.cos x := by
  have hp := Real.pi_gt_d4
  have hp' := Real.pi_lt_d2
  rw [← Real.cos_abs]
  refine lt_of_lt_of_le ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
    (by linarith [turnBound_lt]) h)
  rw [← Real.sin_pi_div_two_sub, turnBound, ratioFactor]
  have h₁ : (607 : ℝ) / 10000 ≤ Real.pi / 2 - 151 / 100 := by linarith
  refine lt_of_lt_of_le ?_ (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁)
  refine lt_of_le_of_lt ?_ (Real.sin_gt_sub_cube (x := 607 / 10000) (by norm_num))
  norm_num

/-- **The bound in the strip.** -/
theorem stripBound (c : BoundData) (h : c.stripWidth ≤ 151 / 100)
    (hc : 6 * 10 ^ 13 ≤ c.stripConst) : StripBound c := by
  have mem : ∀ z : ℂ, |z.im| ≤ c.stripWidth → ratioFactor < Real.cos z.im := fun z hz ↦
    ratioFactor_lt_cos (hz.trans (by rwa [turnBound]))
  have closed : IsClosed {z : ℂ | |z.im| ≤ c.stripWidth} :=
    isClosed_le (by fun_prop) continuous_const
  have sub : closure {z : ℂ | |z.im| < c.stripWidth} ⊆ {z : ℂ | |z.im| ≤ c.stripWidth} :=
    closure_minimal (fun y hy ↦ le_of_lt (show |y.im| < c.stripWidth from hy)) closed
  refine ⟨scaleC, ⟨fun z hz ↦ (differentiableAt_scaleC (mem z
    (le_of_lt (show |z.im| < c.stripWidth from hz)))).differentiableWithinAt,
    fun z hz ↦ (differentiableAt_scaleC (mem z (sub hz))).continuousAt.continuousWithinAt⟩,
    scaleC_ofReal, fun z hz ↦ (norm_scaleC_le (mem z hz).le).trans ?_⟩
  have e₁ : Real.exp (2 * z.re) = Real.exp z.re ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hm := Real.exp_pos z.re
  rw [e₁, Real.exp_neg, ← div_eq_mul_inv, scaleConst]
  gcongr

end QED.FourLoop.SetFourA.Num.Bound
