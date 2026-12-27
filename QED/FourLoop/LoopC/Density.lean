/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhoton
import QED.FourLoop.SetFour.OpenCounter
import QED.FourLoop.SetOneD.ElectronMassOne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the densities that remain after the subtraction

The subtracted terms of the inner photon are integrals over its momentum. As densities in the
parameter `s` of this photon they are multiples of four functions.

* `selfOne`, `selfShell`: the self-energy on the mass shell is `selfOne s + selfShell s * slash p`;
* `vertexOne`: the vertex at external momentum zero;
* `squareOne`: the photon around all three vertices;
* `massOne_split`: the mass counterterm is `selfOne s - selfShell s`, so it cancels;
* `kappaOne`, `kappaTwo`: the coefficients of the line without inner photon, and of this line with a
  slashed photon momentum;
* `integral_kappaOne`, `integral_kappaTwo`: **their integrals are `-13 / 8` and `-3 / 8`**.

With `b = s y` and `g = y ^ 2 / (1 + y)`, both are Laplace transforms in `g` of functions with one
sign, and the integral over `s` may be done first.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.FourLoop.QuenchedLoop (massOne)
open QED.FourLoop.OpenPhoton (waveOne waveKernel waveOne_eq waveKernel_integrable)

namespace QED.FourLoop.LoopC

/-- The exponential of the electron parameter `b` on the mass shell. -/
noncomputable def shellExp (s b : ℝ) : ℝ := exp (-(b ^ 2 / (s + b)))

/-- The scalar part of the self-energy on the mass shell. -/
noncomputable def selfOne (s : ℝ) : ℝ := -∫ b in Ioi 0, 1 / (s + b) ^ 2 * shellExp s b

/-- The part of the self-energy along the external momentum. -/
noncomputable def selfShell (s : ℝ) : ℝ := -(∫ b in Ioi 0, s / (s + b) ^ 3 * shellExp s b) / 2

/-- The vertex at external momentum zero. -/
noncomputable def vertexOne (s : ℝ) : ℝ :=
  (∫ x in Ioi 0, x * (2 + x) / (1 + x) ^ 2 * exp (-(s * x))) / 4

/-- The square of the electron line on the mass shell. -/
noncomputable def squareOne (s : ℝ) : ℝ := (∫ b in Ioi 0, b / (s + b) ^ 2 * shellExp s b) / 4

/-- The coefficient of the line without inner photon. -/
noncomputable def kappaOne (s : ℝ) : ℝ :=
  waveOne s - 4 * squareOne s + 3 * vertexOne s + 2 * selfShell s

/-- The coefficient of the line with a slashed photon momentum. -/
noncomputable def kappaTwo (s : ℝ) : ℝ := selfShell s + vertexOne s

/-! ### Integrals over the electron parameter -/

section Kernels

variable {s : ℝ}

/-- A bounded function times the exponential is integrable. -/
theorem integrable_shellExp (hs : 0 < s) {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ b, 0 < b → |h b| ≤ C) : IntegrableOn (fun b => h b * shellExp s b) (Ioi 0) := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
    (C * exp s)) (by unfold shellExp; fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun b (hb : 0 < b) => ?_)
  have hu : 0 < s + b := add_pos hs hb
  rw [norm_eq_abs, abs_mul, shellExp, abs_of_pos (exp_pos _), mul_assoc, ← exp_add]
  refine mul_le_mul (hC b hb) (exp_le_exp.2 ?_) (exp_pos _).le h0
  have h : b - s ≤ b ^ 2 / (s + b) := by rw [le_div_iff₀ hu]; nlinarith
  linarith

private theorem small (hs : 0 < s) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    1 / (s + b) ^ n ≤ 1 / s ^ n :=
  one_div_le_one_div_of_le (pow_pos hs n) (pow_le_pow_left₀ hs.le (by linarith) n)

theorem integrable_selfOne (hs : 0 < s) :
    IntegrableOn (fun b => 1 / (s + b) ^ 2 * shellExp s b) (Ioi 0) :=
  integrable_shellExp hs (by fun_prop) (C := 1 / s ^ 2) fun b hb => by
    rw [abs_of_pos (by positivity)]; exact small hs hb 2

theorem integrable_selfShell (hs : 0 < s) :
    IntegrableOn (fun b => s / (s + b) ^ 3 * shellExp s b) (Ioi 0) :=
  integrable_shellExp hs (by fun_prop) (C := s * (1 / s ^ 3)) fun b hb => by
    rw [abs_of_pos (by positivity), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (small hs hb 3) hs.le

theorem integrable_squareOne (hs : 0 < s) :
    IntegrableOn (fun b => b / (s + b) ^ 2 * shellExp s b) (Ioi 0) :=
  integrable_shellExp hs (by fun_prop) (C := 1 / s) fun b hb => by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_pos hs hb]

/-- **The mass counterterm cancels.** -/
theorem massOne_split (hs : 0 < s) : massOne s = selfOne s - selfShell s := by
  have e : ∫ b in Ioi 0, QuenchedLoop.Electron.massKernel s b = ∫ b in Ioi 0,
      (4 * (1 / (s + b) ^ 2 * shellExp s b) - 2 * (s / (s + b) ^ 3 * shellExp s b)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
    have hu : s + b ≠ 0 := (add_pos hs hb).ne'
    simp only [QuenchedLoop.Electron.massKernel, shellExp]
    field_simp
    ring
  rw [QuenchedLoop.Electron.massOne_eq hs, e, integral_sub ((integrable_selfOne hs).const_mul _)
    ((integrable_selfShell hs).const_mul _), integral_const_mul, integral_const_mul, selfOne,
    selfShell]
  ring

/-- The infrared logarithms of the charge counterterm and of the subtraction cancel. -/
theorem waveOne_split (hs : 0 < s) : waveOne s - 4 * squareOne s = selfShell s -
    ∫ b in Ioi 0, b ^ 3 / (s + b) ^ 4 * shellExp s b := by
  have i₁ := waveKernel_integrable hs
  have i₂ := integrable_squareOne hs
  have i₃ := integrable_selfShell hs
  have e : ∫ b in Ioi 0, b ^ 3 / (s + b) ^ 4 * shellExp s b = ∫ b in Ioi 0,
      (b / (s + b) ^ 2 * shellExp s b - 1 / 4 * waveKernel s b -
        1 / 2 * (s / (s + b) ^ 3 * shellExp s b)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
    have hu : s + b ≠ 0 := (add_pos hs hb).ne'
    simp only [waveKernel, shellExp]
    field_simp
    ring
  have j := i₂.sub (i₁.const_mul (1 / 4))
  simp only [Pi.sub_def] at j
  rw [e, integral_sub j (i₃.const_mul _), integral_sub i₂ (i₁.const_mul _), integral_const_mul,
    integral_const_mul, waveOne_eq s hs, squareOne, selfShell]
  ring

end Kernels

/-! ### The scaled electron parameter -/

/-- The exponent for the electron parameter `s y`, divided by `s`. -/
noncomputable def gap (y : ℝ) : ℝ := y ^ 2 / (1 + y)

/-- The derivative of `gap`. -/
noncomputable def gapD (y : ℝ) : ℝ := (y ^ 2 + 2 * y) / (1 + y) ^ 2

theorem gap_pos {y : ℝ} (hy : 0 < y) : 0 < gap y := by unfold gap; positivity
theorem gapD_pos {y : ℝ} (hy : 0 < y) : 0 < gapD y := by unfold gapD; positivity

theorem gapD_le {y : ℝ} (hy : 0 < y) : gapD y ≤ 1 := by
  rw [gapD, div_le_one (by positivity)]; nlinarith

theorem hasDerivAt_gap {y : ℝ} (hy : 0 ≤ y) : HasDerivAt gap (gapD y) y := by
  have hu : 1 + y ≠ 0 := by positivity
  refine (((hasDerivAt_id' y).pow 2).div ((hasDerivAt_id' y).const_add 1) hu).congr_deriv ?_
  simp only [gapD, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.pow_apply]
  congr 1
  ring

theorem le_gap {y : ℝ} (hy : 0 ≤ y) : y - 1 ≤ gap y := by
  rw [gap, le_div_iff₀ (by positivity)]; nlinarith

theorem tendsto_gap : Tendsto gap atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun _ h => le_gap h)
    (tendsto_atTop_add_const_right _ (-1) tendsto_id)

@[fun_prop] theorem measurable_gap : Measurable gap := by unfold gap; fun_prop
@[fun_prop] theorem measurable_gapD : Measurable gapD := by unfold gapD; fun_prop

section Scaled

variable {s : ℝ}

theorem integrable_gap (hs : 0 < s) {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ y, 0 < y → |h y| ≤ C) : IntegrableOn (fun y => exp (-(s * gap y)) * h y) (Ioi 0) := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul
    (C * exp s)) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y (hy : 0 < y) => ?_)
  rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm, mul_assoc, ← exp_add]
  refine mul_le_mul (hC y hy) (exp_le_exp.2 ?_) (exp_pos _).le h0
  nlinarith [mul_le_mul_of_nonneg_left (le_gap hy.le) hs.le]

/-- The electron parameter in units of `s`. -/
theorem integral_scale (hs : 0 < s) {F h : ℝ → ℝ} (e : ∀ y, 0 < y → s * F (s * y) = h y) :
    ∫ b in Ioi 0, F b * shellExp s b = ∫ y in Ioi 0, exp (-(s * gap y)) * h y := by
  have h1 := integral_comp_mul_left_Ioi' (fun b => F b * shellExp s b) 0 hs
  rw [mul_zero] at h1
  rw [← h1, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have h2 : shellExp s (s * y) = exp (-(s * gap y)) := by
    rw [shellExp, gap]; congr 2; field_simp
  simp only [h2, ← e y hy]
  ring

private theorem tendsto_exp_gap (hs : 0 < s) :
    Tendsto (fun y => exp (-(s * gap y))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_gap.const_mul_atTop hs)

private theorem hasDerivAt_exp_gap (s : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun y => exp (-(s * gap y))) (exp (-(s * gap y)) * -(s * gapD y)) y :=
  ((hasDerivAt_gap hy).const_mul s).neg.exp

private theorem inv_sq_le {y : ℝ} (hy : 0 < y) : |((1 + y) ^ 2)⁻¹| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

/-- The self-energy along the external momentum, by parts. -/
theorem selfShell_eq (hs : 0 < s) : selfShell s = -(1 / (4 * s)) +
    (∫ y in Ioi 0, exp (-(s * gap y)) * (gapD y * ((1 + y) ^ 2)⁻¹)) / 4 := by
  have i₁ : IntegrableOn (fun y => exp (-(s * gap y)) * ((1 + y) ^ 3)⁻¹) (Ioi 0) :=
    integrable_gap hs (by fun_prop) (C := 1) fun y hy => by
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have i₂ : IntegrableOn (fun y => exp (-(s * gap y)) * (gapD y * ((1 + y) ^ 2)⁻¹)) (Ioi 0) :=
    integrable_gap hs (by fun_prop) (C := 1) fun y hy => by
      rw [abs_mul, abs_of_pos (gapD_pos hy)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gapD_le hy)).trans (inv_sq_le hy)
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => exp (-(s * gap y)) * -(((1 + y) ^ 2)⁻¹ / 2))
      (exp (-(s * gap y)) * ((1 + y) ^ 3)⁻¹ +
        s / 2 * (exp (-(s * gap y)) * (gapD y * ((1 + y) ^ 2)⁻¹))) y := by
    intro y (hy : 0 ≤ y)
    have hu : 1 + y ≠ 0 := by positivity
    have h2 : HasDerivAt (fun y : ℝ => -(((1 + y) ^ 2)⁻¹ / 2)) ((1 + y) ^ 3)⁻¹ y := by
      refine ((((hasDerivAt_id' y).const_add 1).pow 2).inv (pow_ne_zero 2 hu)
        |>.div_const 2).neg.congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.pow_apply]
      field_simp
    refine ((hasDerivAt_exp_gap s hy).mul h2).congr_deriv ?_
    ring
  have ht : Tendsto (fun y => exp (-(s * gap y)) * -(((1 + y) ^ 2)⁻¹ / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun y hy => ?_) (tendsto_exp_gap hs)
    have h := inv_sq_le hy
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), abs_neg, abs_div]
    refine mul_le_of_le_one_right (exp_pos _).le ?_
    rw [abs_two]
    linarith
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i₁.add (i₂.const_mul _)) ht
  rw [integral_add i₁ (i₂.const_mul _), integral_const_mul] at h
  have e := integral_scale hs (F := fun b => s / (s + b) ^ 3) (h := fun y => s⁻¹ * ((1 + y) ^ 3)⁻¹)
    fun y hy => by
      have hu : 1 + y ≠ 0 := by positivity
      rw [show s + s * y = s * (1 + y) by ring]
      field_simp
  have e' : ∫ y in Ioi 0, exp (-(s * gap y)) * (s⁻¹ * ((1 + y) ^ 3)⁻¹) =
      s⁻¹ * ∫ y in Ioi 0, exp (-(s * gap y)) * ((1 + y) ^ 3)⁻¹ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by ring)
  rw [selfShell, e, e']
  have g0 : gap 0 = 0 := by simp [gap]
  simp only [g0, mul_zero, neg_zero, exp_zero, add_zero, one_pow, inv_one] at h
  generalize (∫ y in Ioi 0, exp (-(s * gap y)) * ((1 + y) ^ 3)⁻¹) = X at h ⊢
  generalize (∫ y in Ioi 0, exp (-(s * gap y)) * (gapD y * ((1 + y) ^ 2)⁻¹)) = Y at h ⊢
  field_simp
  linear_combination -4 * h

/-- The vertex in the scaled electron parameter. -/
theorem vertexOne_eq (hs : 0 < s) : vertexOne s = 1 / (4 * s) -
    (∫ y in Ioi 0, exp (-(s * gap y)) * (gapD y * ((1 + gap y) ^ 2)⁻¹)) / 4 := by
  have i₀ : IntegrableOn (fun x => exp (-(s * x))) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hb : ∀ x : ℝ, 0 < x → |((1 + x) ^ 2)⁻¹| ≤ 1 := fun x hx => inv_sq_le hx
  have i₁ : IntegrableOn (fun x => ((1 + x) ^ 2)⁻¹ * exp (-(s * x))) (Ioi 0) := by
    refine Integrable.mono' i₀ (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (hb x hx)
  have h0 : ∫ x in Ioi 0, exp (-(s * x)) = 1 / s := by
    simpa using integral_exp_mul_Ioi (a := -s) (by linarith) 0
  have e : ∫ x in Ioi 0, x * (2 + x) / (1 + x) ^ 2 * exp (-(s * x)) =
      ∫ x in Ioi 0, (exp (-(s * x)) - ((1 + x) ^ 2)⁻¹ * exp (-(s * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    have hu : 1 + x ≠ 0 := by positivity
    field_simp
    ring
  have g0 : gap 0 = 0 := by simp [gap]
  have hc : ContinuousOn (fun x : ℝ => ((1 + x) ^ 2)⁻¹ * exp (-(s * x))) (Ici 0) := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun x (hx : 0 ≤ x) => ?_) (by fun_prop)
    positivity
  have hm : ∀ y ∈ Ici (0 : ℝ), gap y ∈ Ici (0 : ℝ) := fun y (hy : 0 ≤ y) => by
    rw [mem_Ici, gap]; positivity
  have i₂ : IntegrableOn (fun y => exp (-(s * gap y)) * (gapD y * ((1 + gap y) ^ 2)⁻¹)) (Ioi 0) :=
    integrable_gap hs (by fun_prop) (C := 1) fun y hy => by
      rw [abs_mul, abs_of_pos (gapD_pos hy)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gapD_le hy)).trans (inv_sq_le (gap_pos hy))
  have h := integral_comp_mul_deriv_Ioi (f := gap) (f' := gapD) (a := 0)
    (g := fun x => ((1 + x) ^ 2)⁻¹ * exp (-(s * x)))
    (fun y hy => (hasDerivAt_gap hy).continuousAt.continuousWithinAt) tendsto_gap
    (fun y (hy : 0 < y) => (hasDerivAt_gap hy.le).hasDerivWithinAt)
    (hc.mono (image_subset_iff.2 fun y hy => hm y (Ioi_subset_Ici_self hy)))
    (((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 i₁).mono_set (image_subset_iff.2 hm))
    ((integrableOn_Ici_iff_integrableOn_Ioi (by simp [g0, gapD])).2 (i₂.congr_fun (fun y _ => by
      simp only [Function.comp_apply]; ring) measurableSet_Ioi))
  rw [g0] at h
  rw [vertexOne, e, integral_sub i₀ i₁, h0, ← h]
  simp only [Function.comp_apply]
  rw [sub_div, div_div, mul_comm s 4]
  congr 2
  exact integral_congr_ae (.of_forall fun y => by ring)

/-- The weight of `kappaTwo`. -/
noncomputable def weightTwo (y : ℝ) : ℝ := gapD y * (((1 + gap y) ^ 2)⁻¹ - ((1 + y) ^ 2)⁻¹)

/-- The weight of the rest of `kappaOne`. -/
noncomputable def weightOne (y : ℝ) : ℝ := y ^ 3 / (1 + y) ^ 4

theorem kappaTwo_eq (hs : 0 < s) :
    kappaTwo s = -(∫ y in Ioi 0, exp (-(s * gap y)) * weightTwo y) / 4 := by
  have i₁ : IntegrableOn (fun y => exp (-(s * gap y)) * (gapD y * ((1 + y) ^ 2)⁻¹)) (Ioi 0) :=
    integrable_gap hs (by fun_prop) (C := 1) fun y hy => by
      rw [abs_mul, abs_of_pos (gapD_pos hy)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gapD_le hy)).trans (inv_sq_le hy)
  have i₂ : IntegrableOn (fun y => exp (-(s * gap y)) * (gapD y * ((1 + gap y) ^ 2)⁻¹)) (Ioi 0) :=
    integrable_gap hs (by fun_prop) (C := 1) fun y hy => by
      rw [abs_mul, abs_of_pos (gapD_pos hy)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gapD_le hy)).trans (inv_sq_le (gap_pos hy))
  have e : ∫ y in Ioi 0, exp (-(s * gap y)) * weightTwo y =
      ∫ y in Ioi 0, (exp (-(s * gap y)) * (gapD y * ((1 + gap y) ^ 2)⁻¹) -
        exp (-(s * gap y)) * (gapD y * ((1 + y) ^ 2)⁻¹)) :=
    integral_congr_ae (.of_forall fun y => by simp only [weightTwo]; ring)
  rw [kappaTwo, selfShell_eq hs, vertexOne_eq hs, e, integral_sub i₂ i₁]
  ring

theorem kappaOne_eq (hs : 0 < s) :
    kappaOne s = 3 * kappaTwo s - ∫ y in Ioi 0, exp (-(s * gap y)) * weightOne y := by
  have e := integral_scale hs (F := fun b => b ^ 3 / (s + b) ^ 4) (h := weightOne) fun y hy => by
    have hu : 1 + y ≠ 0 := by positivity
    rw [show s + s * y = s * (1 + y) by ring, weightOne]
    field_simp
  rw [kappaOne, kappaTwo, waveOne_split hs, e]
  ring

end Scaled

/-! ### The integrals over the parameter of the photon -/

/-- The Laplace transform of a weight that is not negative, integrated. -/
theorem integral_laplace {w : ℝ → ℝ} (hw : Measurable w) (h0 : ∀ y, 0 < y → 0 ≤ w y)
    (hi : IntegrableOn (fun y => w y / gap y) (Ioi 0)) :
    IntegrableOn (fun s => ∫ y in Ioi 0, exp (-(s * gap y)) * w y) (Ioi 0) ∧
      ∫ s in Ioi 0, ∫ y in Ioi 0, exp (-(s * gap y)) * w y = ∫ y in Ioi 0, w y / gap y := by
  have h1 : ∀ y, 0 < y → IntegrableOn (fun s => exp (-(s * gap y)) * w y) (Ioi 0) ∧
      ∫ s in Ioi 0, exp (-(s * gap y)) * w y = w y / gap y := by
    intro y hy
    have hg := gap_pos hy
    have e : (fun s => exp (-(s * gap y)) * w y) = fun s => exp (-gap y * s) * w y := by
      funext s; congr 2; ring
    rw [e, integral_mul_const, integral_exp_mul_Ioi (by linarith)]
    refine ⟨(integrableOn_exp_mul_Ioi (by linarith) 0).mul_const _, ?_⟩
    rw [mul_zero, exp_zero, neg_div_neg_eq]
    ring
  have hf : Integrable (Function.uncurry fun s y => exp (-(s * gap y)) * w y)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' (by unfold Function.uncurry; fun_prop)]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => (h1 y hy).1), ?_⟩
    refine hi.congr_fun (fun y (hy : 0 < y) => ?_) measurableSet_Ioi
    simp only [Function.uncurry_apply_pair]
    rw [← (h1 y hy).2]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [norm_mul, norm_eq_abs, abs_of_pos (exp_pos _), abs_of_nonneg (h0 y hy)]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [integral_integral_swap hf]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => (h1 y hy).2

theorem weightTwo_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ weightTwo y := by
  have hg := gap_pos hy
  have h : gap y ≤ y := by rw [gap, div_le_iff₀ (by positivity)]; nlinarith
  refine mul_nonneg (gapD_pos hy).le (sub_nonneg.2 (inv_anti₀ (by positivity) ?_))
  gcongr

/-- The integral of the weight of `kappaTwo`. -/
theorem integral_weightTwo : IntegrableOn (fun y => weightTwo y / gap y) (Ioi 0) ∧
    ∫ y in Ioi 0, weightTwo y / gap y = 3 / 2 := by
  let q : ℝ → ℝ := fun y => 1 + y + y ^ 2
  let F : ℝ → ℝ := fun y => 2 * log (1 + y) - log (q y) + (1 + y) / q y - 2 * (1 + y)⁻¹ -
    ((1 + y) ^ 2)⁻¹ / 2
  let D : ℝ → ℝ := fun y => 2 / (1 + y) - (1 + 2 * y) / q y +
    (q y - (1 + y) * (1 + 2 * y)) / q y ^ 2 + 2 / (1 + y) ^ 2 + 1 / (1 + y) ^ 3
  have hq : ∀ y, 0 ≤ y → 0 < q y := fun y hy => by positivity
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt F (D y) y := by
    intro y (hy : 0 ≤ y)
    have hu : 1 + y ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id' y).const_add 1
    have h2 : HasDerivAt q (1 + 2 * y) y := by
      refine (h1.add ((hasDerivAt_id' y).pow 2)).congr_deriv ?_
      simp
    refine (((((h1.log hu).const_mul 2).sub (h2.log (hq y hy).ne')).add
      (h1.div h2 (hq y hy).ne')).sub ((h1.inv hu).const_mul 2)).sub
        (((h1.pow 2).inv (pow_ne_zero 2 hu)).div_const 2) |>.congr_deriv ?_
    simp only [D, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, one_mul, mul_one, Pi.pow_apply]
    field_simp
    ring
  have he : ∀ y, 0 < y → D y = weightTwo y / gap y := by
    intro y hy
    have hu : 1 + y ≠ 0 := by positivity
    have hq' : 1 + y + y ^ 2 ≠ 0 := (hq y hy.le).ne'
    have hg : 1 + gap y = (1 + y + y ^ 2) / (1 + y) := by rw [gap]; field_simp
    rw [weightTwo, hg, gapD, gap]
    simp only [D, q]
    field_simp
    ring
  have t1 : Tendsto (fun y : ℝ => (1 + y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have t2 : Tendsto (fun y => q y * ((1 + y)⁻¹) ^ 2) atTop (𝓝 1) := by
    have h : Tendsto (fun y : ℝ => 1 - (1 + y)⁻¹ + ((1 + y)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using (t1.const_sub 1).add (t1.pow 2)
    refine h.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
    have hu : 1 + y ≠ 0 := by positivity
    simp only [q]
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun y => -log (q y * ((1 + y)⁻¹) ^ 2) +
        (1 + y)⁻¹ * (q y * ((1 + y)⁻¹) ^ 2)⁻¹ - 2 * (1 + y)⁻¹ - ((1 + y)⁻¹) ^ 2 / 2)
          atTop (𝓝 0) := by
      simpa using (((t2.log one_ne_zero).neg.add (t1.mul (t2.inv₀ one_ne_zero))).sub
        (t1.const_mul 2)).sub ((t1.pow 2).div_const 2)
    refine h.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
    have hu : 1 + y ≠ 0 := by positivity
    have hq' := (hq y hy).ne'
    simp only [F]
    rw [log_mul hq' (by positivity), log_pow, log_inv]
    push_cast
    field_simp
    ring
  have hn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ D y := fun y (hy : 0 < y) => by
    rw [he y hy]; exact div_nonneg (weightTwo_nonneg hy) (gap_pos hy).le
  have h1 := integrableOn_Ioi_deriv_of_nonneg' hd hn ht
  refine ⟨h1.congr_fun (fun y hy => he y hy) measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi fun y hy => he y hy,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]
  simp only [F, q]
  norm_num

/-- The integral of the weight of the rest of `kappaOne`. -/
theorem integral_weightOne : IntegrableOn (fun y => weightOne y / gap y) (Ioi 0) ∧
    ∫ y in Ioi 0, weightOne y / gap y = 1 / 2 := by
  have hd : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => ((1 + y) ^ 2)⁻¹ / 2 - (1 + y)⁻¹) (y / (1 + y) ^ 3) y := by
    intro y (hy : 0 ≤ y)
    have hu : 1 + y ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id' y).const_add 1
    refine (((h1.pow 2).inv (pow_ne_zero 2 hu)).div_const 2).sub (h1.inv hu) |>.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, mul_one, Pi.pow_apply]
    field_simp
    ring
  have t1 : Tendsto (fun y : ℝ => (1 + y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have ht : Tendsto (fun y : ℝ => ((1 + y) ^ 2)⁻¹ / 2 - (1 + y)⁻¹) atTop (𝓝 0) := by
    simpa using ((t1.pow 2).div_const 2).sub t1
  have hn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y / (1 + y) ^ 3 := fun y (hy : 0 < y) => by positivity
  have he : ∀ y ∈ Ioi (0 : ℝ), y / (1 + y) ^ 3 = weightOne y / gap y := by
    intro y (hy : 0 < y)
    have hu : 1 + y ≠ 0 := by positivity
    rw [weightOne, gap]
    field_simp
  refine ⟨(integrableOn_Ioi_deriv_of_nonneg' hd hn ht).congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]
  norm_num

theorem measurable_weightTwo : Measurable weightTwo := by unfold weightTwo; fun_prop
theorem measurable_weightOne : Measurable weightOne := by unfold weightOne; fun_prop

/-- **The coefficient of the line with a slashed photon momentum.** -/
theorem integral_kappaTwo : IntegrableOn kappaTwo (Ioi 0) ∧
    ∫ s in Ioi 0, kappaTwo s = -(3 / 8) := by
  obtain ⟨h1, h2⟩ := integral_laplace measurable_weightTwo (fun _ => weightTwo_nonneg)
    integral_weightTwo.1
  have e : ∀ s ∈ Ioi (0 : ℝ), kappaTwo s =
      -(∫ y in Ioi 0, exp (-(s * gap y)) * weightTwo y) / 4 := fun s hs => kappaTwo_eq hs
  have j : IntegrableOn (fun s => -(∫ y in Ioi 0, exp (-(s * gap y)) * weightTwo y) / 4) (Ioi 0) :=
    h1.neg.div_const 4
  refine ⟨j.congr_fun (fun s hs => (e s hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_div, integral_neg, h2,
    integral_weightTwo.2]
  norm_num

/-- **The coefficient of the line without inner photon.** -/
theorem integral_kappaOne : IntegrableOn kappaOne (Ioi 0) ∧
    ∫ s in Ioi 0, kappaOne s = -(13 / 8) := by
  obtain ⟨h1, h2⟩ := integral_laplace measurable_weightOne
    (fun y hy => by unfold weightOne; positivity) integral_weightOne.1
  have e : ∀ s ∈ Ioi (0 : ℝ), kappaOne s =
      3 * kappaTwo s - ∫ y in Ioi 0, exp (-(s * gap y)) * weightOne y := fun s hs => kappaOne_eq hs
  have i := integral_kappaTwo.1.const_mul 3
  have j : IntegrableOn (fun s => 3 * kappaTwo s -
      ∫ y in Ioi 0, exp (-(s * gap y)) * weightOne y) (Ioi 0) := i.sub h1
  refine ⟨j.congr_fun (fun s hs => (e s hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub i h1, integral_const_mul, h2,
    integral_kappaTwo.2, integral_weightOne.2]
  norm_num

end QED.FourLoop.LoopC

end
