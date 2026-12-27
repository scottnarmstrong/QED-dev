/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
import QED.FourLoop.SetOneD.CopyLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over the total parameter of a loop without photon

A loop without photon depends on the total parameter `T` of its lines and on the fraction `x` of
the lines that carry the external momentum. At the squared external momentum `z` its density is
`exp (-T)` times a combination `turnDens` of powers of `T`, of `exp (-T a)` and of `x`, with
`a = z x (1 - x)`.

* `turn_integrable`: the density is integrable in `T` and `x`.
* `turn_integral`: the integral over `T` is an elementary function `turnValue` of `x`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.FourLoop.QuenchedLoop.Copies (frullani)

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-- The coefficients of the powers of `T`, as functions of the fraction `x`. -/
structure TurnCoeff where
  p : ℝ → ℝ
  p' : ℝ → ℝ
  p'' : ℝ → ℝ
  r : ℝ → ℝ
  r' : ℝ → ℝ
  u : ℝ → ℝ

/-- The coefficients are continuous. -/
structure TurnCoeff.Cont (c : TurnCoeff) : Prop where
  p : Continuous c.p
  p' : Continuous c.p'
  p'' : Continuous c.p''
  r : Continuous c.r
  r' : Continuous c.r'
  u : Continuous c.u

/-- The rate `z x (1 - x)`. -/
def turnRate (z x : ℝ) : ℝ := z * (x * (1 - x))

/-- The density in the total parameter `T` and the fraction `x`. -/
def turnDens (c : TurnCoeff) (z T x : ℝ) : ℝ :=
  let a := turnRate z x
  let e := Real.exp (-(T * a))
  Real.exp (-T) * ((e - 1 + T * a) * (c.p x * T + c.p' x + c.p'' x / T) +
    (e - 1) * (c.r x * T + c.r' x) + e * (c.u x * T))

/-- The integral of the density over `T`. -/
def turnValue (c : TurnCoeff) (z x : ℝ) : ℝ :=
  let a := turnRate z x
  c.p x * (1 / (1 + a) ^ 2 - 1 + 2 * a) + c.p' x * (1 / (1 + a) - 1 + a) +
    c.p'' x * (a - Real.log (1 + a)) + c.r x * (1 / (1 + a) ^ 2 - 1) +
    c.r' x * (1 / (1 + a) - 1) + c.u x * (1 / (1 + a) ^ 2)

/-! ### Integrals of exponentials -/

theorem exp_moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun T : ℝ => T ^ n * Real.exp (-(b * T))) (Ioi 0) ∧
      ∫ T in Ioi (0 : ℝ), T ^ n * Real.exp (-(b * T)) = n.factorial / b ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := b) (by positivity) hb
  have e : ∀ T ∈ Ioi (0 : ℝ), T ^ ((n : ℝ) + 1 - 1) * Real.exp (-(b * T)) =
      T ^ n * Real.exp (-(b * T)) := fun T _ => by
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi e] at h
  constructor
  · have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := b)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith) one_pos hb
    refine h1.congr_fun (fun T _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  · rw [h, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast, one_div, inv_pow]
    field_simp

/-- The function is integrable over the positive axis with the integral `v`. -/
def HasInt (f : ℝ → ℝ) (v : ℝ) : Prop := IntegrableOn f (Ioi 0) ∧ ∫ T in Ioi (0 : ℝ), f T = v

theorem HasInt.add {f g : ℝ → ℝ} {v w : ℝ} (hf : HasInt f v) (hg : HasInt g w) :
    HasInt (fun T => f T + g T) (v + w) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem HasInt.smul {f : ℝ → ℝ} {v : ℝ} (c : ℝ) (hf : HasInt f v) :
    HasInt (fun T => c * f T) (c * v) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem HasInt.congr {f g : ℝ → ℝ} {v w : ℝ} (hf : HasInt f v) (h : ∀ T, 0 < T → f T = g T)
    (e : v = w) : HasInt g w :=
  ⟨hf.1.congr_fun h measurableSet_Ioi, by
    rw [← setIntegral_congr_fun measurableSet_Ioi h, hf.2, e]⟩

theorem turnRate_nonneg {z x : ℝ} (hz : 0 ≤ z) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ turnRate z x :=
  mul_nonneg hz (mul_nonneg hx.1 (sub_nonneg.2 hx.2))

/-- **The integral over the total parameter.** -/
theorem turn_integral (c : TurnCoeff) {z x : ℝ} (hz : 0 ≤ z) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasInt (fun T => turnDens c z T x) (turnValue c z x) := by
  have ha := turnRate_nonneg hz hx
  set a := turnRate z x with ea
  have hb : 0 < 1 + a := by linarith
  have b0 := exp_moment 0 hb
  have b1 := exp_moment 1 hb
  have o0 := exp_moment 0 one_pos
  have o1 := exp_moment 1 one_pos
  have o2 := exp_moment 2 one_pos
  have fr : HasInt (fun T => (Real.exp (-((1 + a) * T)) - Real.exp (-(1 * T))) / T)
      (Real.log (1 / (1 + a))) := ⟨(frullani hb one_pos).1, (frullani hb one_pos).2.1⟩
  have h := ((((HasInt.smul (c.p x + c.r x + c.u x) b1).add
    (HasInt.smul (c.p' x + c.r' x) b0)).add (HasInt.smul (c.p'' x) fr)).add
      (HasInt.smul (c.p'' x * a - c.p' x - c.r' x) o0)).add
        ((HasInt.smul (c.p' x * a - c.p x - c.r x) o1).add (HasInt.smul (c.p x * a) o2))
  refine h.congr (fun T hT => ?_) ?_
  · have e1 : Real.exp (-((1 + a) * T)) = Real.exp (-T) * Real.exp (-(T * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [turnDens, ← ea, e1, one_mul, pow_zero, pow_one]
    field_simp
    ring
  · rw [one_div (1 + a), Real.log_inv]
    simp only [turnValue, ← ea, Nat.factorial, one_pow]
    push_cast
    field_simp
    ring

/-- The bounds of the exponential. -/
theorem exp_bounds {y : ℝ} (hy : 0 ≤ y) : |Real.exp (-y) - 1 + y| ≤ y ∧
    |Real.exp (-y) - 1| ≤ 1 ∧ |Real.exp (-y)| ≤ 1 := by
  have h0 := Real.exp_pos (-y)
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-y)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    by rwa [abs_of_pos h0]⟩

/-- **The density is integrable** in `T` and `x`. -/
theorem turn_integrable {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun q : ℝ × ℝ => turnDens c z q.1 q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have bd {f : ℝ → ℝ} (hf : Continuous f) : ∃ M, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨|M|, abs_nonneg M, fun x hx => (hM x hx).trans (le_abs_self M)⟩
  obtain ⟨P, P0, hP⟩ := bd hc.p
  obtain ⟨P', P0', hP'⟩ := bd hc.p'
  obtain ⟨Q, Q0, hQ⟩ := bd hc.p''
  obtain ⟨R, R0, hR⟩ := bd hc.r
  obtain ⟨R', R0', hR'⟩ := bd hc.r'
  obtain ⟨U, U0, hU⟩ := bd hc.u
  have m0 := exp_moment 0 one_pos
  have m1 := exp_moment 1 one_pos
  have m2 := exp_moment 2 one_pos
  have hF : IntegrableOn (fun T : ℝ => (z * Q + R') * (T ^ 0 * Real.exp (-(1 * T))) +
      (z * P' + R + U) * (T ^ 1 * Real.exp (-(1 * T))) +
        z * P * (T ^ 2 * Real.exp (-(1 * T)))) (Ioi 0) :=
    ((m0.1.const_mul _).add (m1.1.const_mul _)).add (m2.1.const_mul _)
  have hG : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := by
    simp
  have hM := Integrable.mul_prod hF hG
  refine hM.mono' ?_ ?_
  · have h1 := hc.p.measurable
    have h2 := hc.p'.measurable
    have h3 := hc.p''.measurable
    have h4 := hc.r.measurable
    have h5 := hc.r'.measurable
    have h6 := hc.u.measurable
    obtain ⟨p, p', p'', r, r', u⟩ := c
    refine Measurable.aestronglyMeasurable ?_
    simp only [turnDens, turnRate]
    simp only at h1 h2 h3 h4 h5 h6
    fun_prop
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    obtain ⟨T, x⟩ := q
    have hT : 0 < T := hq.1
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
    have ha := turnRate_nonneg hz hx
    have ha' : turnRate z x ≤ z := by
      have : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
      exact mul_le_of_le_one_right hz this
    obtain ⟨e1, e2, e3⟩ := exp_bounds (mul_nonneg hT.le ha)
    have e1' := e1.trans (mul_le_mul_of_nonneg_left ha' hT.le)
    simp only [turnDens, mul_one, Real.norm_eq_abs, pow_zero, pow_one, one_mul]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have k1 : |(Real.exp (-(T * turnRate z x)) - 1 + T * turnRate z x) *
        (c.p x * T + c.p' x + c.p'' x / T)| ≤ T * z * (P * T + P' + Q / T) := by
      rw [abs_mul]
      refine mul_le_mul e1' ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (hP' x hx)))
        ?_)
      · rw [abs_mul, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_right (hP x hx) hT.le
      · rw [abs_div, abs_of_pos hT]
        exact div_le_div_of_nonneg_right (hQ x hx) hT.le
    have k2 : |(Real.exp (-(T * turnRate z x)) - 1) * (c.r x * T + c.r' x)| ≤
        1 * (R * T + R') := by
      rw [abs_mul]
      refine mul_le_mul e2 ?_ (abs_nonneg _) zero_le_one
      refine (abs_add_le _ _).trans (add_le_add ?_ (hR' x hx))
      rw [abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_right (hR x hx) hT.le
    have k3 : |Real.exp (-(T * turnRate z x)) * (c.u x * T)| ≤ 1 * (U * T) := by
      rw [abs_mul]
      refine mul_le_mul e3 ?_ (abs_nonneg _) zero_le_one
      rw [abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_right (hU x hx) hT.le
    have k4 : T * z * (P * T + P' + Q / T) = z * P * T ^ 2 + z * P' * T + z * Q := by
      field_simp
    have k := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)
    refine (mul_le_mul_of_nonneg_left k (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [k4]
    ring

/-- **The integral over `T` and `x`.** -/
theorem turn_double {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 ≤ z) :
    ∫ q, turnDens c z q.1 q.2 ∂(volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, turnValue c z x := by
  rw [integral_prod_symm _ (turn_integrable hc hz), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  exact (turn_integral c hz ⟨hx.1.le, hx.2.le⟩).2

end

end QED.FourLoop.QuenchedLoop.Num
end
