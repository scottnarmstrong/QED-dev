/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution on the half line with the kernels of the regulated photon

With `D(x) = 1 / (x + a) - 1 / (x + b)`, `0 < a < b`, the functions `(x D(x))²` and `x D(x)²` are
the Laplace transforms of the kernels `photonKer a b` and `gaugeKer a b`.

* `wconv k f t = ∫₀ᵗ k(s) f(t - s) ds`, and `wconv_laplace`: its Laplace transform is the product.
* `ConvKer.wconv_bound`: convolution with a nonnegative kernel of mass at most one with
  `s k(s) ≤ 4` maps a function bounded by `A (1 + |log s|)` to one bounded by
  `18 A (1 + |log t|)`.
* `abs_wconv_photonKer_le`: the bound for `photonKer a b`, with a constant which does not depend
  on `a` and `b`.
* `abs_gaugeKer_le`: `|gaugeKer a b s| ≤ 4`.
* `tendsto_wconv_photonKer`, `tendsto_wconv_gaugeKer`: the limits `a → 0`, `b → ∞`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology

namespace QED.FourLoop.SetThree

/-- The convolution on the half line. -/
noncomputable def wconv (k f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, k s * f (t - s)

/-! ### The kernels -/

/-- The kernel with Laplace transform `b² / (x + b)²`. -/
noncomputable def gamKer (b s : ℝ) : ℝ := b ^ 2 * s * exp (-(b * s))

/-- The kernel with Laplace transform `a b / ((x + a) (x + b))`. -/
noncomputable def crossKer (a b s : ℝ) : ℝ :=
  a * b / (b - a) * (exp (-(a * s)) - exp (-(b * s)))

/-- The kernel with Laplace transform `(x D(x))²`, `D(x) = 1 / (x + a) - 1 / (x + b)`. -/
noncomputable def photonKer (a b s : ℝ) : ℝ := gamKer b s - 2 * crossKer a b s + gamKer a s

/-- The kernel with Laplace transform `x D(x)²`, `D(x) = 1 / (x + a) - 1 / (x + b)`. -/
noncomputable def gaugeKer (a b s : ℝ) : ℝ :=
  (1 - a * s) * exp (-(a * s)) + (1 - b * s) * exp (-(b * s)) -
    2 * ((b * exp (-(b * s)) - a * exp (-(a * s))) / (b - a))

variable {a b c s t x A : ℝ} {k f : ℝ → ℝ}

theorem measurable_gamKer (b : ℝ) : Measurable (gamKer b) := by unfold gamKer; fun_prop

theorem measurable_crossKer (a b : ℝ) : Measurable (crossKer a b) := by unfold crossKer; fun_prop

theorem measurable_photonKer (a b : ℝ) : Measurable (photonKer a b) := by
  unfold photonKer gamKer crossKer; fun_prop

theorem measurable_gaugeKer (a b : ℝ) : Measurable (gaugeKer a b) := by unfold gaugeKer; fun_prop

/-! ### Laplace transforms of the kernels -/

/-- The Laplace transform of an exponential. -/
theorem laplace_exp (hx : 0 < x + c) :
    IntegrableOn (fun s => exp (-(x * s)) * exp (-(c * s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * exp (-(c * s)) = 1 / (x + c) := by
  have e : (fun s => exp (-(x * s)) * exp (-(c * s))) = fun s => exp (-(x + c) * s) := by
    funext s; rw [← exp_add]; congr 1; ring
  rw [e]
  have h : -(x + c) < 0 := by linarith
  refine ⟨integrableOn_exp_mul_Ioi h 0, ?_⟩
  rw [integral_exp_mul_Ioi h, mul_zero, exp_zero, neg_div_neg_eq]

/-- The Laplace transform of the identity times an exponential. -/
theorem laplace_id_exp (hx : 0 < x + c) :
    IntegrableOn (fun s => exp (-(x * s)) * (s * exp (-(c * s)))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * (s * exp (-(c * s))) = 1 / (x + c) ^ 2 := by
  have e : ∀ s ∈ Ioi (0 : ℝ), exp (-(x * s)) * (s * exp (-(c * s))) =
      s ^ ((2 : ℝ) - 1) * exp (-((x + c) * s)) := fun s _ => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, mul_left_comm, ← exp_add]
    congr 2; ring
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_ (fun s hs => (e s hs).symm) measurableSet_Ioi
    simpa only [rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (2 : ℝ) - 1) (by norm_num) one_pos hx
  · rw [setIntegral_congr_fun measurableSet_Ioi e,
      integral_rpow_mul_exp_neg_mul_Ioi two_pos hx, rpow_two,
      show Gamma 2 = 1 by simp, one_div_pow, mul_one]

theorem laplace_gamKer (hb : 0 < b) (hx : 0 ≤ x) :
    IntegrableOn (fun s => exp (-(x * s)) * gamKer b s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * gamKer b s = b ^ 2 / (x + b) ^ 2 := by
  obtain ⟨h, e⟩ := laplace_id_exp (x := x) (c := b) (by linarith)
  have e1 : (fun s => exp (-(x * s)) * gamKer b s) =
      fun s => b ^ 2 * (exp (-(x * s)) * (s * exp (-(b * s)))) := by
    funext s; unfold gamKer; ring
  rw [e1]
  exact ⟨h.const_mul _, by rw [integral_const_mul, e]; ring⟩

theorem laplace_crossKer (ha : 0 < a) (hab : a < b) (hx : 0 ≤ x) :
    IntegrableOn (fun s => exp (-(x * s)) * crossKer a b s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * crossKer a b s = a * b / ((x + a) * (x + b)) := by
  obtain ⟨h, e⟩ := laplace_exp (x := x) (c := a) (by linarith)
  obtain ⟨h', e'⟩ := laplace_exp (x := x) (c := b) (by linarith)
  have e1 : (fun s => exp (-(x * s)) * crossKer a b s) = fun s => a * b / (b - a) *
      (exp (-(x * s)) * exp (-(a * s)) - exp (-(x * s)) * exp (-(b * s))) := by
    funext s; unfold crossKer; ring
  rw [e1]
  refine ⟨(h.sub h').const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub h h', e, e']
  have h1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h2 : x + a ≠ 0 := (by linarith : 0 < x + a).ne'
  have h3 : x + b ≠ 0 := (by linarith : 0 < x + b).ne'
  field_simp
  ring

/-- **The Laplace transform of `photonKer`.** -/
theorem laplace_photonKer (ha : 0 < a) (hab : a < b) (hx : 0 ≤ x) :
    IntegrableOn (fun s => exp (-(x * s)) * photonKer a b s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * photonKer a b s =
        (x * (1 / (x + a) - 1 / (x + b))) ^ 2 := by
  obtain ⟨h1, e1⟩ := laplace_gamKer (ha.trans hab) hx
  obtain ⟨h2, e2⟩ := laplace_crossKer ha hab hx
  obtain ⟨h3, e3⟩ := laplace_gamKer ha hx
  have e : (fun s => exp (-(x * s)) * photonKer a b s) = fun s =>
      (exp (-(x * s)) * gamKer b s - 2 * (exp (-(x * s)) * crossKer a b s)) +
        exp (-(x * s)) * gamKer a s := by
    funext s; unfold photonKer; ring
  rw [e]
  refine ⟨(h1.sub (h2.const_mul 2)).add h3, ?_⟩
  refine (integral_add (h1.sub (h2.const_mul 2)) h3).trans ?_
  rw [e3]
  refine (congrArg (· + _) (integral_sub h1 (h2.const_mul 2))).trans ?_
  rw [integral_const_mul, e1, e2]
  have h2 : x + a ≠ 0 := (by linarith : 0 < x + a).ne'
  have h3 : x + b ≠ 0 := (by linarith : 0 < x + b).ne'
  field_simp
  ring

/-- **The Laplace transform of `gaugeKer`.** -/
theorem laplace_gaugeKer (ha : 0 < a) (hab : a < b) (hx : 0 ≤ x) :
    IntegrableOn (fun s => exp (-(x * s)) * gaugeKer a b s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * gaugeKer a b s =
        x * (1 / (x + a) - 1 / (x + b)) ^ 2 := by
  have p2 : 0 < x + a := by linarith
  have p3 : 0 < x + b := by linarith
  obtain ⟨h1, e1⟩ := laplace_exp p2
  obtain ⟨h2, e2⟩ := laplace_exp p3
  obtain ⟨h3, e3⟩ := laplace_id_exp p2
  obtain ⟨h4, e4⟩ := laplace_id_exp p3
  have p1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have e : (fun s => exp (-(x * s)) * gaugeKer a b s) = fun s =>
      (((1 + 2 * a / (b - a)) * (exp (-(x * s)) * exp (-(a * s))) +
        (1 - 2 * b / (b - a)) * (exp (-(x * s)) * exp (-(b * s)))) -
        a * (exp (-(x * s)) * (s * exp (-(a * s))))) -
        b * (exp (-(x * s)) * (s * exp (-(b * s)))) := by
    funext s; unfold gaugeKer; ring
  rw [e]
  have i1 := (h1.const_mul (1 + 2 * a / (b - a))).add (h2.const_mul (1 - 2 * b / (b - a)))
  have i2 := i1.sub (h3.const_mul a)
  refine ⟨i2.sub (h4.const_mul b), ?_⟩
  refine (integral_sub i2 (h4.const_mul b)).trans ?_
  refine (congrArg (· - _) ((integral_sub i1 (h3.const_mul a)).trans
    (congrArg (· - _) (integral_add (h1.const_mul _) (h2.const_mul _))))).trans ?_
  simp only [integral_const_mul, e1, e2, e3, e4]
  have := p2.ne'
  have := p3.ne'
  field_simp
  ring

/-! ### Pointwise bounds of the kernels -/

private theorem mul_exp_le (s : ℝ) : s * exp (-s) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  linarith [add_one_le_exp s]

private theorem sq_mul_exp_le (hs : 0 ≤ s) : s ^ 2 * exp (-s) ≤ 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [quadratic_le_exp_of_nonneg hs]

/-- The properties of a kernel that are used for the bound of the convolution. -/
structure ConvKer (k : ℝ → ℝ) : Prop where
  meas : Measurable k
  int : IntegrableOn k (Ioi 0)
  nonneg : ∀ s, 0 < s → 0 ≤ k s
  mass : ∫ s in Ioi (0 : ℝ), k s ≤ 1
  tail : ∀ s, 0 < s → s * k s ≤ 4

theorem gamKer_nonneg (hs : 0 ≤ s) : 0 ≤ gamKer b s :=
  mul_nonneg (mul_nonneg (sq_nonneg b) hs) (exp_pos _).le

theorem crossKer_nonneg (ha : 0 < a) (hab : a < b) (hs : 0 ≤ s) : 0 ≤ crossKer a b s := by
  have : 0 < b - a := sub_pos.2 hab
  have hb := ha.trans hab
  refine mul_nonneg (by positivity) (sub_nonneg.2 (exp_le_exp.2 ?_))
  nlinarith

theorem convKer_gamKer (hb : 0 < b) : ConvKer (gamKer b) where
  meas := measurable_gamKer b
  int := by simpa using (laplace_gamKer hb le_rfl).1
  nonneg _ hs := gamKer_nonneg hs.le
  mass := by
    have h := (laplace_gamKer hb le_rfl).2
    simp only [zero_mul, neg_zero, exp_zero, one_mul, zero_add] at h
    rw [h, div_self (by positivity)]
  tail s hs := by
    have h := sq_mul_exp_le (mul_pos hb hs).le
    have e : s * gamKer b s = (b * s) ^ 2 * exp (-(b * s)) := by unfold gamKer; ring
    linarith

private theorem exp_diff_le (a b s : ℝ) :
    exp (-(a * s)) - exp (-(b * s)) ≤ (b - a) * s * exp (-(a * s)) := by
  have e : exp (-(b * s)) = exp (-(a * s)) * exp (-((b - a) * s)) := by
    rw [← exp_add]; congr 1; ring
  have h := add_one_le_exp (-((b - a) * s))
  have h0 := (exp_pos (-(a * s))).le
  rw [e]
  nlinarith

theorem convKer_crossKer (ha : 0 < a) (hab : a < b) : ConvKer (crossKer a b) where
  meas := measurable_crossKer a b
  int := by simpa using (laplace_crossKer ha hab le_rfl).1
  nonneg _ hs := crossKer_nonneg ha hab hs.le
  mass := by
    have h := (laplace_crossKer ha hab le_rfl).2
    simp only [zero_mul, neg_zero, exp_zero, one_mul, zero_add] at h
    rw [h, div_self (mul_pos ha (ha.trans hab)).ne']
  tail s hs := by
    have hb := ha.trans hab
    have hd : 0 < b - a := sub_pos.2 hab
    have hu : 0 ≤ a * s := (mul_pos ha hs).le
    rcases le_total b (2 * a) with h | h
    · calc s * crossKer a b s ≤ s * (a * b / (b - a) * ((b - a) * s * exp (-(a * s)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_diff_le a b s)
              (by positivity)) hs.le
        _ = a * s ^ 2 * exp (-(a * s)) * b := by field_simp
        _ ≤ a * s ^ 2 * exp (-(a * s)) * (2 * a) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 2 * ((a * s) ^ 2 * exp (-(a * s))) := by ring
        _ ≤ 4 := by linarith [sq_mul_exp_le hu]
    · have h1 : a * b / (b - a) ≤ 2 * a := by
        rw [div_le_iff₀ hd]; nlinarith
      calc s * crossKer a b s ≤ s * (2 * a * exp (-(a * s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 (by linarith [exp_pos (-(b * s))])
              (sub_nonneg.2 (exp_le_exp.2 (by nlinarith))) (by positivity)) hs.le
        _ = 2 * (a * s * exp (-(a * s))) := by ring
        _ ≤ 4 := by linarith [mul_exp_le (a * s)]

/-- **The kernel of the longitudinal part is bounded.** -/
theorem abs_gaugeKer_le (ha : 0 < a) (hab : a < b) (hs : 0 ≤ s) : |gaugeKer a b s| ≤ 4 := by
  have hb := ha.trans hab
  have hd : 0 < b - a := sub_pos.2 hab
  have one : ∀ u : ℝ, 0 ≤ u → |(1 - u) * exp (-u)| ≤ 1 := fun u hu => by
    have h1 := mul_exp_le u
    have h2 : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h3 := exp_pos (-u)
    rw [abs_le]; constructor <;> nlinarith
  have hu : 0 ≤ a * s := mul_nonneg ha.le hs
  have h2 : |(b * exp (-(b * s)) - a * exp (-(a * s))) / (b - a)| ≤ 1 := by
    have m : exp (-(b * s)) ≤ exp (-(a * s)) := exp_le_exp.2 (by nlinarith)
    have m1 : exp (-(a * s)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have d := exp_diff_le a b s
    have p := exp_pos (-(b * s))
    have q := mul_exp_le (a * s)
    rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left d ha.le
      have := mul_le_mul_of_nonneg_left q hd.le
      nlinarith
    · nlinarith
  have h1 := one _ hu
  have h3 := one _ (mul_nonneg hb.le hs)
  unfold gaugeKer
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Convolution -/

/-- The majorant of the integrand of a convolution. -/
private noncomputable def convMaj (k : ℝ → ℝ) (t s : ℝ) : ℝ :=
  2 * (1 + |log t|) * k s + 8 / t * ((1 + |log t| + log t) - log (t - s))

private theorem convMaj_integrable (hk : ConvKer k) (ht : 0 < t) :
    IntervalIntegrable (convMaj k t) volume 0 t := by
  have h1 : IntervalIntegrable k volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 (hk.int.mono_set Ioc_subset_Ioi_self)
  have h2 : IntervalIntegrable (fun s => log (t - s)) volume 0 t := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := t) (b := 0)).comp_sub_left t
  exact (h1.const_mul _).add ((intervalIntegrable_const.sub h2).const_mul _)

private theorem convMaj_integral (hk : ConvKer k) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, convMaj k t s ≤ 18 * (1 + |log t|) := by
  have h1 : IntervalIntegrable k volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 (hk.int.mono_set Ioc_subset_Ioi_self)
  have h2 : IntervalIntegrable (fun s => log (t - s)) volume 0 t := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := t) (b := 0)).comp_sub_left t
  have m : ∫ s in (0 : ℝ)..t, k s ≤ 1 := by
    rw [intervalIntegral.integral_of_le ht.le]
    exact (setIntegral_mono_set hk.int ((ae_restrict_mem measurableSet_Ioi).mono hk.nonneg)
      Ioc_subset_Ioi_self.eventuallyLE).trans hk.mass
  have l : ∫ s in (0 : ℝ)..t, log (t - s) = t * log t - t := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => log s) t]
    simp [integral_log]
  unfold convMaj
  rw [intervalIntegral.integral_add (h1.const_mul _)
    ((intervalIntegrable_const.sub h2).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const h2,
    l, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have e : 8 / t * (t * (1 + |log t| + log t) - (t * log t - t)) = 8 * (1 + |log t|) + 8 := by
    field_simp; ring
  have a0 := abs_nonneg (log t)
  have := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2 * (1 + |log t|))
  linarith

private theorem convMaj_ge (hk : ConvKer k) (hA : 0 ≤ A)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (hs : 0 < s) (hst : s < t) :
    |k s * f (t - s)| ≤ A * convMaj k t s := by
  have ht := hs.trans hst
  have hd : 0 < t - s := sub_pos.2 hst
  have k0 := hk.nonneg s hs
  have a0 := abs_nonneg (log t)
  have l1 : log (t - s) ≤ log t := log_le_log hd (by linarith)
  have hl : 1 + |log (t - s)| ≤ 1 + |log t| + (log t - log (t - s)) := by
    have := abs_sub_abs_le_abs_sub (log (t - s)) (log t)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 l1)] at this
    linarith
  have key : k s * (1 + |log (t - s)|) ≤ convMaj k t s := by
    have q0 : 0 ≤ 8 / t * ((1 + |log t| + log t) - log (t - s)) :=
      mul_nonneg (by positivity) (by linarith)
    have q1 : 0 ≤ 2 * (1 + |log t|) * k s := by positivity
    unfold convMaj
    rcases le_total s (t / 2) with h | h
    · have l2 : log t - log (t - s) ≤ 1 := by
        rw [← log_div ht.ne' hd.ne']
        have : t / (t - s) ≤ 2 := by rw [div_le_iff₀ hd]; linarith
        exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have := mul_le_mul_of_nonneg_left (show 1 + |log (t - s)| ≤ 2 * (1 + |log t|) by linarith) k0
      linarith
    · have hk8 : k s ≤ 8 / t := by
        rw [le_div_iff₀ ht]
        nlinarith [hk.tail s hs]
      have := mul_le_mul hk8 hl (by positivity) (by positivity)
      linarith
  rw [abs_mul, abs_of_nonneg k0]
  calc k s * |f (t - s)| ≤ k s * (A * (1 + |log (t - s)|)) :=
        mul_le_mul_of_nonneg_left (hf _ hd) k0
    _ = A * (k s * (1 + |log (t - s)|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hA

theorem ConvKer.intervalIntegrable (hk : ConvKer k) (hA : 0 ≤ A) (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    IntervalIntegrable (fun s => k s * f (t - s)) volume 0 t := by
  have h := ((convMaj_integrable hk ht).const_mul A).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  refine Integrable.mono' (h.mono_set Ioo_subset_Ioc_self)
    (hk.meas.mul (mf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => convMaj_ge hk hA hf hs.1 hs.2

/-- **Convolution with a kernel of mass at most one keeps a logarithmic bound.** -/
theorem ConvKer.wconv_bound (hk : ConvKer k) (hA : 0 ≤ A)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    |wconv k f t| ≤ 18 * A * (1 + |log t|) := by
  have h : |wconv k f t| ≤ ∫ s in (0 : ℝ)..t, A * convMaj k t s := by
    unfold wconv
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_
      ((convMaj_integrable hk ht).const_mul A)
    have n : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
    filter_upwards [n] with s hn hs
    exact convMaj_ge hk hA hf hs.1 (lt_of_le_of_ne hs.2 hn)
  refine h.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have := mul_le_mul_of_nonneg_left (convMaj_integral hk ht) hA
  linarith

/-- The convolution with `photonKer` as a sum of three convolutions. -/
theorem wconv_photonKer (ha : 0 < a) (hab : a < b) (hA : 0 ≤ A) (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    wconv (photonKer a b) f t =
      wconv (gamKer b) f t - 2 * wconv (crossKer a b) f t + wconv (gamKer a) f t := by
  have i1 := (convKer_gamKer (ha.trans hab)).intervalIntegrable hA mf hf ht
  have i2 := ((convKer_crossKer ha hab).intervalIntegrable hA mf hf ht).const_mul 2
  have i3 := (convKer_gamKer ha).intervalIntegrable hA mf hf ht
  unfold wconv
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2,
    ← intervalIntegral.integral_add (i1.sub i2) i3]
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold photonKer; ring

/-- **The convolution with `photonKer a b` keeps a logarithmic bound**, uniformly in `a < b`. -/
theorem abs_wconv_photonKer_le (ha : 0 < a) (hab : a < b) (hA : 0 ≤ A) (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    |wconv (photonKer a b) f t| ≤ 72 * A * (1 + |log t|) := by
  have h1 := abs_le.1 ((convKer_gamKer (ha.trans hab)).wconv_bound hA hf ht)
  have h2 := abs_le.1 ((convKer_crossKer ha hab).wconv_bound hA hf ht)
  have h3 := abs_le.1 ((convKer_gamKer ha).wconv_bound hA hf ht)
  rw [wconv_photonKer ha hab hA mf hf ht, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The Laplace transform of a convolution.** -/
theorem wconv_laplace (hk : IntegrableOn (fun s => exp (-(x * s)) * k s) (Ioi 0))
    (hf : IntegrableOn (fun s => exp (-(x * s)) * f s) (Ioi 0)) :
    IntegrableOn (fun t => exp (-(x * t)) * wconv k f t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), exp (-(x * t)) * wconv k f t =
        (∫ s in Ioi (0 : ℝ), exp (-(x * s)) * k s) *
          ∫ s in Ioi (0 : ℝ), exp (-(x * s)) * f s := by
  have e : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, ContinuousLinearMap.mul ℝ ℝ (exp (-(x * s)) * k s)
      (exp (-(x * (t - s))) * f (t - s)) = exp (-(x * t)) * wconv k f t := fun t => by
    rw [wconv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have : exp (-(x * t)) = exp (-(x * s)) * exp (-(x * (t - s))) := by
      rw [← exp_add]; congr 1; ring
    simp only [ContinuousLinearMap.mul_apply', this]
    ring
  have h1 := integral_posConvolution hf hf (ContinuousLinearMap.mul ℝ ℝ)
  refine ⟨?_, ?_⟩
  · have h := integrable_posConvolution hk hf (ContinuousLinearMap.mul ℝ ℝ)
    unfold posConvolution at h
    rw [integrable_indicator_iff measurableSet_Ioi] at h
    exact h.congr (Eventually.of_forall e)
  · have h := integral_posConvolution hk hf (ContinuousLinearMap.mul ℝ ℝ)
    simp only [e] at h
    exact h

/-- The convolution is measurable on the half line. -/
theorem measurable_wconv (hk : Measurable k) (hf : Measurable f) :
    Measurable ((Ioi (0 : ℝ)).indicator (wconv k f)) := by
  have m : Measurable (Function.uncurry fun t s : ℝ =>
      (Ioc 0 t).indicator (fun s => k s * f (t - s)) s) := by
    have e : (Function.uncurry fun t s : ℝ => (Ioc 0 t).indicator (fun s => k s * f (t - s)) s) =
        {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator fun p => k p.2 * f (p.1 - p.2) := by
      funext p; rfl
    rw [e]
    exact Measurable.indicator (by fun_prop) ((measurableSet_lt measurable_const
      measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
  have h := (m.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.indicator
    (measurableSet_Ioi (a := (0 : ℝ)))
  convert h using 1
  refine indicator_congr fun t ht => ?_
  have h0 : (0 : ℝ) < t := ht
  rw [integral_indicator measurableSet_Ioc, wconv, intervalIntegral.integral_of_le h0.le]

/-! ### The limits `a → 0`, `b → ∞` -/

private theorem intervalIntegrable_reflect (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (t : ℝ) :
    IntegrableOn (fun s => f (t - s)) (Ioo 0 t) := by
  have h2 : IntervalIntegrable (fun s => A * (1 + |log (t - s)|)) volume 0 t := by
    have := (intervalIntegral.intervalIntegrable_log' (a := t) (b := 0)).comp_sub_left t
    simp only [sub_self, sub_zero] at this
    exact (intervalIntegrable_const.add this.abs).const_mul A
  refine Integrable.mono' (h2.1.mono_set Ioo_subset_Ioc_self)
    (mf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => hf _ (sub_pos.2 hs.2)

private theorem wconv_eq_Ioo (ht : 0 ≤ t) :
    wconv k f t = ∫ s in Ioo (0 : ℝ) t, k s * f (t - s) := by
  rw [wconv, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

/-- The antiderivative of `gamKer`. -/
private theorem integral_gamKer (b t : ℝ) :
    ∫ s in (0 : ℝ)..t, gamKer b s = 1 - (1 + b * t) * exp (-(b * t)) := by
  have d : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -((1 + b * s) * exp (-(b * s)))) (gamKer b s) s := fun s _ => by
    have h1 : HasDerivAt (fun s => 1 + b * s) b s := by
      simpa using ((hasDerivAt_id s).const_mul b).const_add 1
    have h2 : HasDerivAt (fun s => exp (-(b * s))) (exp (-(b * s)) * -b) s := by
      simpa using ((hasDerivAt_id s).const_mul b).neg.exp
    refine (h1.mul h2).neg.congr_deriv ?_
    unfold gamKer; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((by unfold gamKer; fun_prop : Continuous (gamKer b)).intervalIntegrable 0 t)]
  simp
  ring

/-- **The kernel `gamKer b` is an approximate identity** for `b → ∞`. -/
theorem tendsto_wconv_gamKer (mf : Measurable f) (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|))
    (ht : 0 < t) (hc : ContinuousAt f t) :
    Tendsto (fun b => wconv (gamKer b) f t) atTop (𝓝 (f t)) := by
  simp only [wconv_eq_Ioo ht.le, ← smul_eq_mul]
  refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto (x₀ := 0)
    (g := fun s => f (t - s)) measurableSet_Ioo measurableSet_Ioo subset_rfl self_mem_nhdsWithin
    (by simp) (Eventually.of_forall fun b s hs => gamKer_nonneg hs.1.le) (fun u hu h0 => ?_) ?_
    (Eventually.of_forall fun b => (measurable_gamKer b).aestronglyMeasurable)
    (intervalIntegrable_reflect mf hf t) ?_
  · obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu 0 h0
    have lim : Tendsto (fun b : ℝ => 6 / (r ^ 2 * b)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with b hb b0 s hs
    have hs0 := hs.1.1
    have hrs : r ≤ s := by
      by_contra hcon
      exact hs.2 (hru (by simpa [abs_of_pos hs0] using not_le.1 hcon))
    rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (gamKer_nonneg hs0.le)]
    refine lt_of_le_of_lt ?_ hb
    have hu0 : 0 ≤ b * s := (mul_pos b0 hs0).le
    have h3 : (b * s) ^ 3 * exp (-(b * s)) ≤ 6 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have := pow_div_factorial_le_exp (b * s) hu0 3
      norm_num [Nat.factorial] at this
      linarith
    rw [le_div_iff₀ (by positivity)]
    have p := (exp_pos (-(b * s))).le
    calc gamKer b s * (r ^ 2 * b) = b ^ 3 * s * exp (-(b * s)) * r ^ 2 := by unfold gamKer; ring
      _ ≤ b ^ 3 * s * exp (-(b * s)) * s ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrs 2) (by positivity)
      _ = (b * s) ^ 3 * exp (-(b * s)) := by ring
      _ ≤ 6 := h3
  · have e : ∀ b, ∫ s in Ioo (0 : ℝ) t, gamKer b s = 1 - (1 + b * t) * exp (-(b * t)) :=
      fun b => by rw [← integral_gamKer, intervalIntegral.integral_of_le ht.le,
        integral_Ioc_eq_integral_Ioo]
    simp only [e]
    have h1 : Tendsto (fun b : ℝ => b * t) atTop atTop := tendsto_id.atTop_mul_const ht
    have h2 : Tendsto (fun u : ℝ => (1 + u) * exp (-u)) atTop (𝓝 0) := by
      have p0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
      have p1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa [add_mul] using p0.add p1
    simpa using (h2.comp h1).const_sub 1
  · have : ContinuousAt (fun s => f (t - s)) 0 :=
      ContinuousAt.comp (f := fun s : ℝ => t - s) (by simpa using hc) (by fun_prop)
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds

private theorem photon_filter :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 < 1 ∧ 2 < p.2 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [h1.prod_mk (eventually_gt_atTop (2 : ℝ))] with p h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem small_kernels {p : ℝ × ℝ} (h : 0 < p.1 ∧ p.1 < 1 ∧ 2 < p.2) (hs : 0 ≤ s) :
    0 ≤ crossKer p.1 p.2 s ∧ crossKer p.1 p.2 s ≤ 2 * p.1 ∧ 0 ≤ gamKer p.1 s ∧
      gamKer p.1 s ≤ p.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hab : p.1 < p.2 := by linarith
  have hd : 0 < p.2 - p.1 := sub_pos.2 hab
  refine ⟨crossKer_nonneg h1 hab hs, ?_, gamKer_nonneg hs, ?_⟩
  · have b1 : p.1 * p.2 / (p.2 - p.1) ≤ 2 * p.1 := by rw [div_le_iff₀ hd]; nlinarith
    have b2 : exp (-(p.1 * s)) - exp (-(p.2 * s)) ≤ 1 := by
      have : exp (-(p.1 * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      linarith [exp_pos (-(p.2 * s))]
    have b0 : 0 ≤ exp (-(p.1 * s)) - exp (-(p.2 * s)) :=
      sub_nonneg.2 (exp_le_exp.2 (by nlinarith))
    exact (mul_le_mul b1 b2 b0 (by positivity)).trans_eq (mul_one _)
  · have e : gamKer p.1 s = p.1 * (p.1 * s * exp (-(p.1 * s))) := by unfold gamKer; ring
    rw [e]
    exact mul_le_of_le_one_right h1.le (mul_exp_le _)

/-- A kernel that tends to zero uniformly gives a convolution that tends to zero. -/
private theorem tendsto_wconv_small {K : ℝ × ℝ → ℝ → ℝ}
    (hK : ∀ p : ℝ × ℝ, 0 < p.1 ∧ p.1 < 1 ∧ 2 < p.2 → ∀ s, 0 ≤ s → 0 ≤ K p s ∧ K p s ≤ 2 * p.1)
    (mf : Measurable f) (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    Tendsto (fun p => wconv (K p) f t) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have hi := (intervalIntegrable_reflect mf hf t).norm
  have lim : Tendsto (fun p : ℝ × ℝ => 2 * p.1 * ∫ s in Ioo (0 : ℝ) t, ‖f (t - s)‖)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ (atTop : Filter ℝ)) (𝓝 0) :=
      (tendsto_id.mono_right nhdsWithin_le_nhds).comp tendsto_fst
    simpa using (this.const_mul 2).mul_const (∫ s in Ioo (0 : ℝ) t, ‖f (t - s)‖)
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [photon_filter] with p hp
  rw [wconv_eq_Ioo ht.le, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  obtain ⟨h0, h1⟩ := hK p hp s hs.1.le
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **The limit of the photon regulators in the transverse part.** -/
theorem tendsto_wconv_photonKer (hA : 0 ≤ A) (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) (hc : ContinuousAt f t) :
    Tendsto (fun p : ℝ × ℝ => wconv (photonKer p.1 p.2) f t) (𝓝[>] 0 ×ˢ atTop) (𝓝 (f t)) := by
  have h1 := (tendsto_wconv_gamKer mf hf ht hc).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := (atTop : Filter ℝ)))
  have h2 := tendsto_wconv_small (K := fun p => crossKer p.1 p.2)
    (fun p hp s hs => ⟨(small_kernels hp hs).1, (small_kernels hp hs).2.1⟩) mf hf ht
  have h3 := tendsto_wconv_small (K := fun p => gamKer p.1)
    (fun p hp s hs => ⟨(small_kernels hp hs).2.2.1,
      (small_kernels hp hs).2.2.2.trans (by linarith [hp.1])⟩) mf hf ht
  have h := (h1.sub (h2.const_mul 2)).add h3
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [photon_filter] with p hp
  exact (wconv_photonKer hp.1 (by linarith [hp.2.1, hp.2.2]) hA mf hf ht).symm

private theorem tendsto_gaugeKer (hs : 0 < s) :
    Tendsto (fun p : ℝ × ℝ => gaugeKer p.1 p.2 s) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  have ha : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ (atTop : Filter ℝ)) (𝓝 0) :=
    (tendsto_id.mono_right nhdsWithin_le_nhds).comp tendsto_fst
  have hb : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  have hbs : Tendsto (fun p : ℝ × ℝ => p.2 * s) (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) atTop :=
    hb.atTop_mul_const hs
  have p0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hbs
  have p1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hbs
  have t1 : Tendsto (fun p : ℝ × ℝ => (1 - p.1 * s) * exp (-(p.1 * s)))
      (𝓝[>] 0 ×ˢ (atTop : Filter ℝ)) (𝓝 1) := by
    have : Continuous fun a : ℝ => (1 - a * s) * exp (-(a * s)) := by fun_prop
    simpa [Function.comp_def] using (this.tendsto 0).comp ha
  have t2 : Tendsto (fun p : ℝ × ℝ => (1 - p.2 * s) * exp (-(p.2 * s)))
      (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
    simpa [sub_mul, Function.comp_def] using p0.sub p1
  have t3 : Tendsto (fun p : ℝ × ℝ => (p.2 * exp (-(p.2 * s)) - p.1 * exp (-(p.1 * s))) /
      (p.2 - p.1)) (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
    have n : Tendsto (fun p : ℝ × ℝ => p.2 * exp (-(p.2 * s)) - p.1 * exp (-(p.1 * s)))
        (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
      have q1 : Tendsto (fun p : ℝ × ℝ => p.2 * exp (-(p.2 * s)))
          (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
        have := p1.const_mul s⁻¹
        simp only [Function.comp_def, pow_one, mul_zero] at this
        refine this.congr fun p => ?_
        field_simp
      have q2 : Tendsto (fun p : ℝ × ℝ => p.1 * exp (-(p.1 * s)))
          (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
        have : Continuous fun a : ℝ => a * exp (-(a * s)) := by fun_prop
        simpa [Function.comp_def] using (this.tendsto 0).comp ha
      simpa using q1.sub q2
    refine n.div_atTop ?_
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) hb)
    filter_upwards [photon_filter] with p hp
    linarith [hp.2.1]
  simpa [gaugeKer] using (t1.add t2).sub (t3.const_mul 2)

/-- The convolution with `gaugeKer a b` is at most four times the integral of the function. -/
theorem abs_wconv_gaugeKer_le (ha : 0 < a) (hab : a < b) (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    |wconv (gaugeKer a b) f t| ≤ 4 * ∫ s in (0 : ℝ)..t, |f s| := by
  have hi := (intervalIntegrable_reflect mf hf t).norm
  have e : ∫ s in (0 : ℝ)..t, |f s| = ∫ s in Ioo (0 : ℝ) t, ‖f (t - s)‖ := by
    have := intervalIntegral.integral_comp_sub_left (fun s => |f s|) t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at this
    rw [← this, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    rfl
  rw [e, wconv_eq_Ioo ht.le, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (abs_gaugeKer_le ha hab hs.1.le) (norm_nonneg _)

/-- **The limit of the photon regulators in the longitudinal part.** -/
theorem tendsto_wconv_gaugeKer (mf : Measurable f)
    (hf : ∀ s, 0 < s → |f s| ≤ A * (1 + |log s|)) (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ => wconv (gaugeKer p.1 p.2) f t) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  have hi := intervalIntegrable_reflect mf hf t
  have e : ∫ s in (0 : ℝ)..t, f s = ∫ s in Ioo (0 : ℝ) t, 1 * f (t - s) := by
    have := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at this
    rw [← this, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    simp only [one_mul]
  simp only [wconv_eq_Ioo ht.le]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => 4 * ‖f (t - s)‖)
    (Eventually.of_forall fun p => ((measurable_gaugeKer _ _).mul
      (mf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
    (hi.norm.const_mul 4) ?_
  · filter_upwards [photon_filter] with p hp
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_gaugeKer_le hp.1 (by linarith [hp.2.1, hp.2.2]) hs.1.le) (norm_nonneg _)
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      (tendsto_gaugeKer hs.1).mul_const _

end QED.FourLoop.SetThree
