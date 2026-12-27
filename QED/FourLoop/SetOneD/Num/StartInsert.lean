/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartLimit
public import Mathlib.RingTheory.Binomial
import QED.TotalProof.LblTriMoment
import Mathlib.Analysis.Analytic.Binomial

/-!
# The power series of the sums without photon

`insertOne_hasSeries`, `insertTwo_hasSeries`: for every `d` the loops with one and with two mass
insertions are power series in `s`, by the binomial series under the integral. `insertOne_table`,
`insertTwo_table`: the first nine coefficients are those of the tables `insertOneTable` and
`insertTwoTable`.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace QED.FourLoop.QuenchedLoop.Num

/-- The coefficients of the integral of `x (1 - x) (1 + x (1 - x) s) ^ a`. -/
@[expose] noncomputable def bubbleCoeff (a : ℝ) (k : ℕ) : ℝ :=
  Ring.choose a k * (((k + 1).factorial : ℝ) ^ 2 / (2 * k + 3).factorial)

private theorem summable_choose (a : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable fun k : ℕ => |Ring.choose a k| * r ^ k := by
  lift r to NNReal using h0.le
  have hr : (r : ENNReal) < (binomialSeries ℝ a).radius := by
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    exact_mod_cast h1
  refine ((binomialSeries ℝ a).summable_norm_mul_pow hr).congr fun k => ?_
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_norm]
  rfl

private theorem hasSum_choose (a : ℝ) {x : ℝ} (h : |x| < 1) :
    HasSum (fun k : ℕ => Ring.choose a k * x ^ k) ((1 + x) ^ a) := by
  have h1 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum
    (y := x) (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using h)
  simpa only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] using h1

/-- **The binomial series under the integral.** -/
theorem bubble_hasSum (a : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    HasSum (fun k => bubbleCoeff a k * s ^ k)
      (∫ x in (0 : ℝ)..1, x * (1 - x) * (1 + x * (1 - x) * s) ^ a) := by
  have hX {x : ℝ} (hx : x ∈ Ι (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 := by
    rw [uIoc_of_le zero_le_one] at hx
    constructor <;> nlinarith [hx.1, hx.2]
  have hg := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1)
    (F := fun (k : ℕ) x => x * (1 - x) * (Ring.choose a k * (x * (1 - x) * s) ^ k))
    (f := fun x => x * (1 - x) * (1 + x * (1 - x) * s) ^ a)
    (fun k _ => |Ring.choose a k| * s ^ k)
    (fun k => Continuous.aestronglyMeasurable (by fun_prop))
    (fun k => ae_of_all _ fun x hx => ?_)
    (ae_of_all _ fun x _ => summable_choose a h0 h1) (by simp)
    (ae_of_all _ fun x hx => ?_)
  · refine hg.congr_fun fun k => ?_
    have e (x : ℝ) : x * (1 - x) * (Ring.choose a k * (x * (1 - x) * s) ^ k) =
        Ring.choose a k * s ^ k * (x ^ (k + 1) * (1 - x) ^ (k + 1)) := by
      rw [mul_pow, mul_pow]
      ring
    simp only [e, intervalIntegral.integral_const_mul]
    rw [QED.TotalProof.Lbl.integral_pow_mul_one_sub_pow,
      show k + 1 + (k + 1) + 1 = 2 * k + 3 by ring, bubbleCoeff]
    ring
  · obtain ⟨h2, h3⟩ := hX hx
    rw [norm_mul (x * (1 - x)), norm_mul (Ring.choose a k), norm_pow, Real.norm_of_nonneg h2,
      Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg h2 h0.le)]
    have h4 : (x * (1 - x) * s) ^ k ≤ s ^ k :=
      pow_le_pow_left₀ (mul_nonneg h2 h0.le) (mul_le_of_le_one_left h0.le h3) k
    exact (mul_le_of_le_one_left (by positivity) h3).trans
      (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
  · obtain ⟨h2, h3⟩ := hX hx
    refine (hasSum_choose a ?_).mul_left _
    rw [abs_of_nonneg (mul_nonneg h2 h0.le)]
    nlinarith

private theorem integrable_bubble (a : ℝ) {s : ℝ} (h0 : 0 < s) :
    IntervalIntegrable (fun x : ℝ => x * (1 - x) * (1 + x * (1 - x) * s) ^ a) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.rpow_const (by fun_prop) fun x hx => .inl ?_))
  rw [uIcc_of_le zero_le_one] at hx
  have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) h0.le
  positivity

private theorem integral_base : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
  have h := QED.TotalProof.Lbl.integral_pow_mul_one_sub_pow 1 1
  simp only [pow_one] at h
  rw [h]
  norm_num [Nat.factorial]

/-- The coefficients of `insertOne d`. -/
@[expose] noncomputable def insertOneCoeff (d : ℝ) (k : ℕ) : ℝ :=
  4 * (d - 1) / 3 * (bubbleCoeff (d / 2 - 3) k - if k = 0 then 1 / 6 else 0)

/-- The coefficients of `insertTwo d`. -/
@[expose] noncomputable def insertTwoCoeff (d : ℝ) (k : ℕ) : ℝ :=
  -(4 * (d - 1) / 3) * ((3 - d / 2) * bubbleCoeff (d / 2 - 4) k -
    1 / 2 * bubbleCoeff (d / 2 - 3) k - if k = 0 then (5 - d) / 2 * (1 / 6) else 0)

/-- **The power series of the loop with one mass insertion.** -/
theorem insertOne_hasSeries (d : ℝ) : HasSeries (insertOne d) (insertOneCoeff d) := by
  refine ⟨1, one_pos, fun s h0 h1 => ?_⟩
  have h2 := hasSum_ite_eq (0 : ℕ) (1 / 6 : ℝ)
  have h := ((bubble_hasSum (d / 2 - 3) h0 h1).sub h2).mul_left (4 * (d - 1) / 3)
  have e : insertOne d s = 4 * (d - 1) / 3 *
      ((∫ x in (0 : ℝ)..1, x * (1 - x) * (1 + x * (1 - x) * s) ^ (d / 2 - 3)) - 1 / 6) := by
    rw [insertOne, ← integral_base, ← intervalIntegral.integral_sub (integrable_bubble _ h0)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [e]
  refine h.congr_fun fun k => ?_
  rw [insertOneCoeff]
  split_ifs with hk
  · simp [hk]
  · ring

/-- **The power series of the loop with two mass insertions.** -/
theorem insertTwo_hasSeries (d : ℝ) : HasSeries (insertTwo d) (insertTwoCoeff d) := by
  refine ⟨1, one_pos, fun s h0 h1 => ?_⟩
  have h2 := hasSum_ite_eq (0 : ℕ) ((5 - d) / 2 * (1 / 6) : ℝ)
  have h := ((((bubble_hasSum (d / 2 - 4) h0 h1).mul_left (3 - d / 2)).sub
    ((bubble_hasSum (d / 2 - 3) h0 h1).mul_left (1 / 2))).sub h2).mul_left (-(4 * (d - 1) / 3))
  have e : insertTwo d s = -(4 * (d - 1) / 3) *
      ((3 - d / 2) * (∫ x in (0 : ℝ)..1, x * (1 - x) * (1 + x * (1 - x) * s) ^ (d / 2 - 4)) -
        1 / 2 * (∫ x in (0 : ℝ)..1, x * (1 - x) * (1 + x * (1 - x) * s) ^ (d / 2 - 3)) -
          (5 - d) / 2 * (1 / 6)) := by
    have i1 := (integrable_bubble (d / 2 - 4) h0).const_mul (3 - d / 2)
    have i2 := (integrable_bubble (d / 2 - 3) h0).const_mul (1 / 2)
    have i3 : IntervalIntegrable (fun x : ℝ => (5 - d) / 2 * (x * (1 - x))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have e1 := intervalIntegral.integral_sub (i1.sub i2) i3
    have e2 := intervalIntegral.integral_sub i1 i2
    simp only [intervalIntegral.integral_const_mul] at e2
    rw [insertTwo, ← integral_base, ← intervalIntegral.integral_const_mul ((5 - d) / 2), ← e2,
      ← e1]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [e]
  refine h.congr_fun fun k => ?_
  rw [insertTwoCoeff]
  split_ifs with hk
  · simp [hk]
  · ring

private theorem choose_step (a : ℝ) (k : ℕ) :
    Ring.choose a (k + 1) = Ring.choose a k * (a - k) / (k + 1) := by
  have h (n : ℕ) : (n.factorial : ℝ) * Ring.choose a n = (descPochhammer ℝ n).eval a := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      descPochhammer_map]
  have h1 := h (k + 1)
  rw [descPochhammer_succ_eval, ← h k, Nat.factorial_succ] at h1
  have h2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h3 : (k + 1 : ℝ) ≠ 0 := by positivity
  push_cast at h1
  rw [eq_div_iff h3]
  refine mul_left_cancel₀ h2 ?_
  linear_combination h1

/-- **The table of `insertOne`** has the coefficients of its power series. -/
theorem insertOne_table (d : ℝ) (k : Fin 9) :
    quot (insertOneTable k) (epsAt d) = insertOneCoeff d k := by
  fin_cases k
  · norm_num [quot, insertOneTable, toRat, listVal, insertOneCoeff, bubbleCoeff, Nat.factorial]
  all_goals
    simp [quot, insertOneTable, toRat, listVal, insertOneCoeff, bubbleCoeff, choose_step, epsAt,
      Nat.factorial]
    ring

/-- **The table of `insertTwo`** has the coefficients of its power series. -/
theorem insertTwo_table (d : ℝ) (k : Fin 9) :
    quot (insertTwoTable k) (epsAt d) = insertTwoCoeff d k := by
  fin_cases k
  · norm_num [quot, insertTwoTable, toRat, listVal, insertTwoCoeff, bubbleCoeff, Nat.factorial]
    exact .inr (by ring)
  all_goals
    simp [quot, insertTwoTable, toRat, listVal, insertTwoCoeff, bubbleCoeff, choose_step, epsAt,
      Nat.factorial]
    ring

end QED.FourLoop.QuenchedLoop.Num

end
