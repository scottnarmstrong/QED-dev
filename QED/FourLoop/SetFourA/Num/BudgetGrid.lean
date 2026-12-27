/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BudgetShape
public import QED.Quadrature.StripBudget
import QED.FourLoop.SetFourA.Num.ReductionIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The error of the finite sum

`rule_error` proves `RuleError R g ε` from the bounds of the integrand, the defect of the rules and
the inequality `gridError c g δ ≤ ε`. The number `gridError c g δ` is the sum of

* the error of the trapezoid rule on the whole line, `21 C / (exp (2 π a / h) - 1)`;
* the integrals of the two bounds of `scaleIntegral` beyond the last scales;
* the errors of the rules in the shapes at all scales, `h ∑ shapeError`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl (a1EightSetIVa)

namespace QED.FourLoop.SetFourA.Num.Budget

/-! ### Integrals of exponentials with powers -/

theorem tendsto_pow_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (1 + x) ^ n * Real.exp (-(b * x))) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => b * (1 + x)) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hb
  have k := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp t).const_mul
    (Real.exp b / b ^ n)
  rw [mul_zero] at k
  refine k.congr fun x => ?_
  have e : Real.exp (-(b * x)) = Real.exp b * Real.exp (-(b * (1 + x))) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Function.comp, mul_pow]
  rw [e]
  field_simp

/-- The integral of the bound at large scales. -/
theorem integral_cube_exp {X : ℝ} (hX : 0 ≤ X) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ 3 * Real.exp (-2 * x)) (Ioi X) ∧
      ∫ x in Ioi X, (1 + x) ^ 3 * Real.exp (-2 * x) = Real.exp (-2 * X) *
        ((1 + X) ^ 3 / 2 + 3 * (1 + X) ^ 2 / 4 + 3 * (1 + X) / 4 + 3 / 8) := by
  have d (x : ℝ) : HasDerivAt (fun x : ℝ => -(Real.exp (-2 * x) *
      ((1 + x) ^ 3 / 2 + 3 * (1 + x) ^ 2 / 4 + 3 * (1 + x) / 4 + 3 / 8)))
      ((1 + x) ^ 3 * Real.exp (-2 * x)) x := by
    have h₁ : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * x) * (-2 * 1)) x :=
      ((hasDerivAt_id x).const_mul (-2)).exp
    refine (h₂.mul (((((h₁.pow 3).div_const 2).add (((h₁.pow 2).const_mul 3).div_const 4)).add
      ((h₁.const_mul 3).div_const 4)).add_const (3 / 8))).neg.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply]
    norm_num
    ring
  have lim : Tendsto (fun x : ℝ => -(Real.exp (-2 * x) *
      ((1 + x) ^ 3 / 2 + 3 * (1 + x) ^ 2 / 4 + 3 * (1 + x) / 4 + 3 / 8))) atTop (𝓝 0) := by
    have t (n : ℕ) := tendsto_pow_exp n (b := 2) two_pos
    have k := ((((t 3).const_mul (1 / 2)).add ((t 2).const_mul (3 / 4))).add
      (((t 1).const_mul (3 / 4)).add ((t 0).const_mul (3 / 8)))).neg
    simp only [mul_zero, add_zero, neg_zero] at k
    refine k.congr fun x => ?_
    rw [show -(2 * x) = -2 * x by ring]; ring
  have pos : ∀ x ∈ Ioi X, 0 ≤ (1 + x) ^ 3 * Real.exp (-2 * x) := fun x hx => by
    have : 0 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => d x) pos lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => d x) pos lim]
  ring

theorem integral_square_exp : IntegrableOn (fun x : ℝ => (1 + x) ^ 2 * Real.exp (-x)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-x) = 5 := by
  have d (x : ℝ) : HasDerivAt (fun x : ℝ => -(Real.exp (-x) * ((1 + x) ^ 2 + 2 * (1 + x) + 2)))
      ((1 + x) ^ 2 * Real.exp (-x)) x := by
    have h₁ : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    refine ((hasDerivAt_neg x).exp.mul (((h₁.pow 2).add (h₁.const_mul 2)).add_const 2)).neg
      |>.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply]
    norm_num
    ring
  have lim : Tendsto (fun x : ℝ => -(Real.exp (-x) * ((1 + x) ^ 2 + 2 * (1 + x) + 2)))
      atTop (𝓝 0) := by
    have t (n : ℕ) := tendsto_pow_exp n (b := 1) one_pos
    have k := (((t 2).add ((t 1).const_mul 2)).add ((t 0).const_mul 2)).neg
    simp only [mul_zero, add_zero, neg_zero] at k
    refine k.congr fun x => ?_
    rw [one_mul]; ring
  have pos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (1 + x) ^ 2 * Real.exp (-x) := fun x _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => d x) pos lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => d x) pos lim]
  norm_num

/-! ### The strip -/

/-- The bound in the strip. -/
noncomputable def stripMajorant (C x : ℝ) : ℝ :=
  C * logGrowth x ^ 2 * min (Real.exp (2 * x)) (2 * Real.exp (-x))

theorem continuous_stripMajorant (C : ℝ) : Continuous (stripMajorant C) := by
  unfold stripMajorant logGrowth
  fun_prop

variable {C : ℝ}

theorem stripMajorant_nonneg (hC : 0 ≤ C) (x : ℝ) : 0 ≤ stripMajorant C x := by
  rw [stripMajorant]; positivity

theorem stripMajorant_left (hC : 0 ≤ C) {x : ℝ} (hx : x ≤ 0) :
    stripMajorant C x ≤ C * Real.exp (2 * x) := by
  rw [stripMajorant, logGrowth, max_eq_left hx, add_zero, one_pow, mul_one]
  gcongr
  exact min_le_left _ _

theorem stripMajorant_right (hC : 0 ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    stripMajorant C x ≤ 2 * C * ((1 + x) ^ 2 * Real.exp (-x)) := by
  rw [stripMajorant, logGrowth, max_eq_right hx]
  calc _ ≤ C * (1 + x) ^ 2 * (2 * Real.exp (-x)) := by gcongr; exact min_le_right _ _
    _ = _ := by ring

/-- The integral of the bound in the strip. -/
theorem integral_stripMajorant (hC : 0 ≤ C) : Integrable (stripMajorant C) ∧
    ∫ x, stripMajorant C x ≤ 21 / 2 * C := by
  have m := (continuous_stripMajorant C).aestronglyMeasurable (μ := volume)
  have g₁ : IntegrableOn (fun x : ℝ => C * Real.exp (2 * x)) (Iic 0) :=
    (integrableOn_exp_mul_Iic two_pos 0).const_mul C
  have g₂ : IntegrableOn (fun x : ℝ => 2 * C * ((1 + x) ^ 2 * Real.exp (-x))) (Ioi 0) :=
    integral_square_exp.1.const_mul _
  have i₁ : IntegrableOn (stripMajorant C) (Iic 0) :=
    g₁.mono' m.restrict (ae_restrict_of_forall_mem measurableSet_Iic fun x hx => by
      rw [Real.norm_of_nonneg (stripMajorant_nonneg hC x)]; exact stripMajorant_left hC hx)
  have i₂ : IntegrableOn (stripMajorant C) (Ioi 0) :=
    g₂.mono' m.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      rw [Real.norm_of_nonneg (stripMajorant_nonneg hC x)]
      exact stripMajorant_right hC (mem_Ioi.mp hx).le)
  have int : Integrable (stripMajorant C) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact i₁.union i₂
  refine ⟨int, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i₁ i₂]
  have b₁ := setIntegral_mono_on i₁ g₁ measurableSet_Iic fun x hx => stripMajorant_left hC hx
  have b₂ := setIntegral_mono_on i₂ g₂ measurableSet_Ioi fun x hx =>
    stripMajorant_right hC (mem_Ioi.mp hx).le
  rw [integral_const_mul, integral_exp_mul_Iic two_pos] at b₁
  rw [integral_const_mul, integral_square_exp.2] at b₂
  simp only [mul_zero, Real.exp_zero] at b₁
  linarith

theorem stripMajorant_decay (hC : 0 ≤ C) :
    stripMajorant C =O[cocompact ℝ] fun x => |x| ^ (-2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (256 * C) ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have p : 0 < |x| := abs_pos.mpr hx
  rw [Real.norm_of_nonneg (stripMajorant_nonneg hC x),
    Real.norm_of_nonneg (Real.rpow_nonneg p.le _), Real.rpow_neg p.le,
    show |x| ^ (2 : ℝ) = |x| ^ 2 by exact_mod_cast Real.rpow_natCast |x| 2]
  have key : stripMajorant C x ≤ 32 * C * Real.exp (-(|x| / 2)) := by
    rcases le_total x 0 with h | h
    · refine (stripMajorant_left hC h).trans ?_
      rw [abs_of_nonpos h]
      have : Real.exp (2 * x) ≤ Real.exp (-(-x / 2)) := Real.exp_le_exp.mpr (by linarith)
      have := Real.exp_pos (-(-x / 2))
      nlinarith
    · refine (stripMajorant_right hC h).trans ?_
      rw [abs_of_nonneg h]
      have a : 1 + x ≤ 4 * Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
      have a₂ : (1 + x) ^ 2 ≤ 16 * Real.exp (x / 2) := by
        calc _ ≤ (4 * Real.exp (x / 4)) ^ 2 := by gcongr
          _ = 16 * (Real.exp (x / 4) * Real.exp (x / 4)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
      calc _ ≤ 2 * C * (16 * Real.exp (x / 2) * Real.exp (-x)) := by gcongr
        _ = 32 * C * (Real.exp (x / 2) * Real.exp (-x)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
  refine key.trans ?_
  have q := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ |x| / 2)
  have e : Real.exp (-(|x| / 2)) ≤ 8 * (|x| ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _)
      (by positivity)]
    nlinarith
  calc _ ≤ 32 * C * (8 * (|x| ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

theorem closure_strip {a : ℝ} (ha : 0 < a) :
    closure {z : ℂ | |z.im| < a} = {z : ℂ | |z.im| ≤ a} := by
  have e₁ : {z : ℂ | |z.im| < a} = Complex.im ⁻¹' Ioo (-a) a := by ext z; simp [abs_lt]
  have e₂ : {z : ℂ | |z.im| ≤ a} = Complex.im ⁻¹' Icc (-a) a := by ext z; simp [abs_le]
  rw [e₁, e₂, Complex.closure_preimage_im, closure_Ioo (by linarith)]

/-! ### The finite sum -/

variable {c : BoundData} {R : RuleFamily} {g : Grid} {δ : ℝ}

/-- The bound of the error of the finite sum. -/
noncomputable def gridError (c : BoundData) (g : Grid) (δ : ℝ) : ℝ :=
  21 * c.stripConst / (Real.exp (2 * Real.pi * c.stripWidth / g.step) - 1) +
    c.highConst * (Real.exp (-2 * (g.step * g.right)) * ((1 + g.step * g.right) ^ 3 / 2 +
      3 * (1 + g.step * g.right) ^ 2 / 4 + 3 * (1 + g.step * g.right) / 4 + 3 / 8)) +
    c.lowConst * (Real.exp (-c.lowRate * (g.step * g.left)) / c.lowRate) +
    g.step * ∑ k ∈ Finset.Icc (-(g.left : ℤ)) g.right, shapeError c δ (k * g.step) (g.shape k)

/-- The conditions on the grid. -/
structure GridAllowed (c : BoundData) (g : Grid) : Prop where
  /-- The step is positive. -/
  step : 0 < g.step
  /-- The width of the strip is positive. -/
  width : 0 < c.stripWidth
  /-- The constant in the strip is not negative. -/
  strip : 0 ≤ c.stripConst
  /-- The constant at large scales is not negative. -/
  high : 0 ≤ c.highConst
  /-- The constant at small scales is not negative. -/
  low : 0 ≤ c.lowConst
  /-- The rate at small scales is positive. -/
  rate : 0 < c.lowRate
  /-- The last scale is in the range of the bound, where this bound decreases. -/
  right : max c.highEnd (1 / 2) ≤ g.step * g.right
  /-- The first scale is in the range of the bound. -/
  left : -c.lowEnd ≤ g.step * g.left
  /-- The rules in the shapes. -/
  shape : ∀ k ∈ Finset.Icc (-(g.left : ℤ)) g.right, ShapeAllowed (k * g.step) (g.shape k)

theorem antitone_cube_exp {X : ℝ} (hX : 1 / 2 ≤ X) (hC : 0 ≤ C) :
    AntitoneOn (fun x : ℝ => C * ((1 + x) ^ 3 * Real.exp (-2 * x))) (Ici X) := by
  intro x hx y hy hxy
  have x₀ : 1 / 2 ≤ x := hX.trans hx
  have u : 0 < 1 + x := by linarith
  refine mul_le_mul_of_nonneg_left ?_ hC
  have a : 1 + y ≤ (1 + x) * Real.exp (2 / 3 * (y - x)) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 / 3 * (y - x))) u.le
    nlinarith [mul_nonneg (sub_nonneg.mpr x₀) (sub_nonneg.mpr hxy)]
  have v : 0 ≤ 1 + y := by linarith
  calc _ ≤ ((1 + x) * Real.exp (2 / 3 * (y - x))) ^ 3 * Real.exp (-2 * y) := by
        gcongr
    _ = (1 + x) ^ 3 * (Real.exp (2 / 3 * (y - x)) ^ 3 * Real.exp (-2 * y)) := by ring
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring

/-- **The error of the finite sum** is at most `gridError c g δ`. -/
theorem abs_sub_gridSum_le (b : AnalyticBounds c) (hc : Proper c) (hw : WeightedIntegral)
    (m : WeightedMeasurable) (hg : GridAllowed c g) (fits : R.Fits g δ) :
    |a1EightSetIVa - gridSum R g| ≤ gridError c g δ := by
  obtain ⟨G, hG, eq, bound⟩ := b.strip
  have hs : (0 : ℝ) < g.step := by exact_mod_cast hg.step
  obtain ⟨intG, leG⟩ := integral_stripMajorant hg.strip
  have strip : Quadrature.Strip.StripBound G c.stripWidth (stripMajorant c.stripConst) :=
    { nonneg := hg.width.le
      cont := by have := hG.continuousOn; rwa [closure_strip hg.width] at this
      diff := hG.differentiableOn
      bound := bound
      integrable := intG
      decay := ⟨2, by norm_num, stripMajorant_decay hg.strip⟩ }
  have right := (le_max_right _ _).trans hg.right
  obtain ⟨int₁, val₁⟩ := integral_cube_exp (X := g.step * g.right) (by linarith)
  have int₂ : IntegrableOn (fun x : ℝ => c.lowConst * Real.exp (-c.lowRate * x))
      (Ioi (g.step * g.left)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hg.rate) _).const_mul _
  have key := Quadrature.Strip.finite_error strip hg.width hs (K := g.left) (J := g.right)
    (g := fun x => c.highConst * ((1 + x) ^ 3 * Real.exp (-2 * x)))
    (g' := fun x => c.lowConst * Real.exp (-c.lowRate * x))
    (antitone_cube_exp right hg.high) (int₁.const_mul _)
    (fun x hx => by
      rw [eq, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact b.tail.2 x ((le_max_left _ _).trans (hg.right.trans (mem_Ioi.mp hx).le)))
    (fun x _ y _ h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hg.rate]))
      hg.low) int₂
    (fun x hx => by
      rw [eq, Complex.norm_real, Real.norm_eq_abs]
      refine (b.tail.1 (-x) (by linarith [mem_Ioi.mp hx, hg.left])).trans (le_of_eq ?_)
      rw [mul_neg, neg_mul])
  have total : ∫ x : ℝ, G x = (a1EightSetIVa : ℂ) := by
    rw [hw.2.2.2, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall eq)
  rw [integral_const_mul, val₁, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hg.rate), Quadrature.Strip.finiteRule_eq, total] at key
  have e : ((g.step : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(g.left : ℤ)) g.right,
      G ((g.step * k : ℝ) : ℂ) = ((g.step * ∑ k ∈ Finset.Icc (-(g.left : ℤ)) g.right,
        scaleIntegral (k * g.step) : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← eq]
    congr 1
    push_cast; ring
  rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at key
  have shapes : |(g.step : ℝ) * ∑ k ∈ Finset.Icc (-(g.left : ℤ)) g.right,
      scaleIntegral (k * g.step) - gridSum R g| ≤
      g.step * ∑ k ∈ Finset.Icc (-(g.left : ℤ)) g.right, shapeError c δ (k * g.step)
        (g.shape k) := by
    rw [gridSum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => ?_)) hs.le
    rw [abs_sub_comm]
    exact shapeSum_error b hc m (hg.shape k hk) (fits k hk)
  have E : 0 < Real.exp (2 * Real.pi * c.stripWidth / g.step) - 1 := by
    have := hg.width
    rw [sub_pos, Real.one_lt_exp_iff]
    positivity
  have first : 2 * (∫ x, stripMajorant c.stripConst x) /
      (Real.exp (2 * Real.pi * c.stripWidth / g.step) - 1) ≤
      21 * c.stripConst / (Real.exp (2 * Real.pi * c.stripWidth / g.step) - 1) :=
    div_le_div_of_nonneg_right (by linarith) E.le
  refine (abs_sub_le _ _ _).trans ((add_le_add key shapes).trans ?_)
  rw [gridError, neg_div_neg_eq]
  linarith

/-- **`RuleError` from the bounds of the integrand.** -/
theorem rule_error {ε : ℝ} (b : AnalyticBounds c) (hc : Proper c) (hg : GridAllowed c g)
    (fits : R.Fits g δ) (h : gridError c g δ ≤ ε) : RuleError R g ε :=
  (abs_sub_gridSum_le b hc Reduction.weightedIntegral Reduction.weightedMeasurable hg fits).trans h

end QED.FourLoop.SetFourA.Num.Budget

end
