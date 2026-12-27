/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblMaster
public import QED.TotalProof.LblTriBasic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The triangle integral of `1 / D²`

Let `D = denA a b c` be `1` plus a quadratic form in the coordinates of the triangle and let
`gram a b c = 2 a b + 2 b c + 2 c a - a² - b² - c²` be positive.

* `secondMoment`: the integral of `1 / D²` is a sum of three one-dimensional integrals. With the
  critical point `(x₀, y₀)` of `D`, `1 / D²` is the divergence of `(x - x₀, y - y₀) / D`, up to a
  factor;
* `hasDerivAt_scale`: the derivative of `σ² ∫ 1 / D` in the scale `σ` of the lengths.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num

/-- Sixteen times the square of the area of the triangle with the squared sides `a`, `b`, `c`. -/
def gram (a b c : ℝ) : ℝ := 2 * a * b + 2 * b * c + 2 * c * a - a ^ 2 - b ^ 2 - c ^ 2

/-- The integral of `1 / (1 + s u (1 - u))` over `0 < u < 1`. -/
noncomputable def edgeInt (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, 1 / (1 + s * (u * (1 - u)))

variable {a b c : ℝ}

theorem denA_ge_one (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y ≤ 1) : 1 ≤ denA a b c x y := by
  have hz : 0 ≤ 1 - x - y := by linarith
  have h1 := mul_nonneg ha (mul_nonneg hx hy)
  have h2 := mul_nonneg hb (mul_nonneg hx hz)
  have h3 := mul_nonneg hc (mul_nonneg hy hz)
  rw [denA]
  linarith

theorem continuous_denA_pair : Continuous fun p : ℝ × ℝ => denA a b c p.1 p.2 := by
  unfold denA
  fun_prop

/-- A continuous function divided by a power of the denominator is integrable. -/
theorem integrableOn_div_denA (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => f p / denA a b c p.1 p.2 ^ n) tri := by
  refine Integrable.mono (integrableOn_tri_continuous hf) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (hf.continuousOn.div
      (continuous_denA_pair.pow n).continuousOn fun p hp => ?_) measurableSet_tri
    have := denA_ge_one ha hb hc hp.1.le hp.2.1.le hp.2.2.le
    positivity
  · refine (ae_restrict_iff' measurableSet_tri).2 (.of_forall fun p hp => ?_)
    have := denA_ge_one ha hb hc hp.1.le hp.2.1.le hp.2.2.le
    have h1 : 1 ≤ denA a b c p.1 p.2 ^ n := one_le_pow₀ this
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ denA a b c p.1 p.2 ^ n)]
    exact div_le_self (norm_nonneg _) h1

private theorem edge_pos {s u : ℝ} (hs : 0 ≤ s) (hu : u ∈ uIcc (0 : ℝ) 1) :
    0 < 1 + s * (u * (1 - u)) := by
  rw [uIcc_of_le zero_le_one] at hu
  have := mul_nonneg hs (mul_nonneg hu.1 (sub_nonneg.2 hu.2))
  linarith

private theorem edge_integrable {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun u => f u / (1 + s * (u * (1 - u)))) volume 0 1 :=
  (hf.continuousOn.div (by fun_prop) fun _ hu => (edge_pos hs hu).ne').intervalIntegrable

/-- **The integral of `1 / D²` over the triangle.** -/
theorem secondMoment (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 < gram a b c) :
    ∫ p in tri, 1 / denA a b c p.1 p.2 ^ 2 =
      (a * (b + c - a) * edgeInt a + b * (a + c - b) * edgeInt b + c * (a + b - c) * edgeInt c) /
        (2 * (gram a b c + a * b * c)) := by
  set g := gram a b c with hgd
  have hg0 := hg.ne'
  set x₀ := c * (a + b - c) / g with hx₀
  set y₀ := b * (a + c - b) / g with hy₀
  let D := denA a b c
  have hD {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : D x y ≠ 0 :=
    (one_pos.trans_le (denA_ge_one ha hb hc hx hy h)).ne'
  -- the two derivatives
  have dx (x y : ℝ) : HasDerivAt (fun x => D x y) (a * y + b * (1 - 2 * x - y) - c * y) x := by
    have h := (((((hasDerivAt_id' x).mul_const y).const_mul a).const_add 1).add
      (((hasDerivAt_id' x).fun_mul
        (((hasDerivAt_id' x).const_sub 1).sub_const y)).const_mul b)).add
        ((((hasDerivAt_id' x).const_sub 1).sub_const y).const_mul y |>.const_mul c)
    exact h.congr_deriv (by ring)
  have dy (x y : ℝ) : HasDerivAt (fun y => D x y) (a * x - b * x + c * (1 - x - 2 * y)) y := by
    have h := ((((hasDerivAt_id' y).const_mul x).const_mul a).const_add 1).add
      ((((hasDerivAt_id' y).const_sub (1 - x)).const_mul x).const_mul b) |>.add
        (((hasDerivAt_id' y).fun_mul ((hasDerivAt_id' y).const_sub (1 - x))).const_mul c)
    exact h.congr_deriv (by ring)
  let V' : ℝ → ℝ → ℝ := fun x y =>
    (D x y - (x - x₀) * (a * y + b * (1 - 2 * x - y) - c * y)) / D x y ^ 2
  let W' : ℝ → ℝ → ℝ := fun x y =>
    (D x y - (y - y₀) * (a * x - b * x + c * (1 - x - 2 * y))) / D x y ^ 2
  have iV : IntegrableOn (fun p : ℝ × ℝ => V' p.1 p.2) tri :=
    integrableOn_div_denA ha hb hc (f := fun p => D p.1 p.2 - (p.1 - x₀) *
      (a * p.2 + b * (1 - 2 * p.1 - p.2) - c * p.2)) (continuous_denA_pair.sub (by fun_prop)) 2
  have iW : IntegrableOn (fun p : ℝ × ℝ => W' p.1 p.2) tri :=
    integrableOn_div_denA ha hb hc (f := fun p => D p.1 p.2 - (p.2 - y₀) *
      (a * p.1 - b * p.1 + c * (1 - p.1 - 2 * p.2))) (continuous_denA_pair.sub (by fun_prop)) 2
  have eV := setIntegral_tri_dx (V := fun x y => (x - x₀) / D x y) (V' := V')
    (fun y hy => ContinuousOn.div (by fun_prop) (fun x _ =>
      (dx x y).continuousAt.continuousWithinAt)
      fun x hx => hD hx.1 hy.1.le (by linarith [hx.2]))
    (fun y hy x hx => (((hasDerivAt_id' x).sub_const x₀).fun_div (dx x y)
      (hD hx.1.le hy.1.le (by linarith [hx.2]))).congr_deriv (by simp only [V', one_mul])) iV
  have eW := setIntegral_tri_dy (V := fun x y => (y - y₀) / D x y) (V' := W')
    (fun x hx => ContinuousOn.div (by fun_prop) (fun y _ =>
      (dy x y).continuousAt.continuousWithinAt)
      fun y hy => hD hx.1.le hy.1 (by linarith [hy.2]))
    (fun x hx y hy => (((hasDerivAt_id' y).sub_const y₀).fun_div (dy x y)
      (hD hx.1.le hy.1.le (by linarith [hy.2]))).congr_deriv (by simp only [W', one_mul])) iW
  -- the divergence
  have key : ∫ p in tri, (V' p.1 p.2 + W' p.1 p.2) =
      2 * (g + a * b * c) / g * ∫ p in tri, 1 / denA a b c p.1 p.2 ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_tri fun p hp => ?_
    have h := hD hp.1.le hp.2.1.le hp.2.2.le
    have e : D p.1 p.2 - (p.1 - x₀) * (a * p.2 + b * (1 - 2 * p.1 - p.2) - c * p.2) +
        (D p.1 p.2 - (p.2 - y₀) * (a * p.1 - b * p.1 + c * (1 - p.1 - 2 * p.2))) =
        2 * (g + a * b * c) / g := by
      simp only [D, denA, hx₀, hy₀]
      field_simp
      rw [hgd, gram]
      ring
    simp only [V', W']
    rw [← add_div, e]
    simp only [D]
    ring
  rw [integral_add iV iW, eV, eW] at key
  -- the edges
  have e1 : ∫ y in (0 : ℝ)..1, ((1 - y - x₀) / D (1 - y) y - (0 - x₀) / D 0 y) =
      (∫ u in (0 : ℝ)..1, (1 - u - x₀) / (1 + a * (u * (1 - u)))) + x₀ * edgeInt c := by
    rw [edgeInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (edge_integrable ha (by fun_prop)) ((edge_integrable hc continuous_const).const_mul _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [D, denA]
    ring_nf
  have e2 : ∫ x in (0 : ℝ)..1, ((1 - x - y₀) / D x (1 - x) - (0 - y₀) / D x 0) =
      (∫ u in (0 : ℝ)..1, (u - y₀) / (1 + a * (u * (1 - u)))) + y₀ * edgeInt b := by
    have h : ∫ u in (0 : ℝ)..1, (u - y₀) / (1 + a * (u * (1 - u))) =
        ∫ u in (0 : ℝ)..1, (1 - u - y₀) / (1 + a * (u * (1 - u))) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun u : ℝ => (u - y₀) / (1 + a * (u * (1 - u)))) 1
      rw [sub_self, sub_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring_nf
    rw [h, edgeInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (edge_integrable ha (by fun_prop)) ((edge_integrable hb continuous_const).const_mul _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [D, denA]
    ring_nf
  have e3 : (∫ u in (0 : ℝ)..1, (1 - u - x₀) / (1 + a * (u * (1 - u)))) +
      (∫ u in (0 : ℝ)..1, (u - y₀) / (1 + a * (u * (1 - u)))) = (1 - x₀ - y₀) * edgeInt a := by
    rw [edgeInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (edge_integrable ha (by fun_prop)) (edge_integrable ha (by fun_prop))]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring_nf
  rw [e1, e2] at key
  have h0 : 0 < g + a * b * c := by positivity
  have e4 : 1 - x₀ - y₀ = a * (b + c - a) / g := by
    rw [hx₀, hy₀]
    field_simp
    rw [hgd, gram]
    ring
  rw [e4] at e3
  generalize (∫ p in tri, 1 / denA a b c p.1 p.2 ^ 2) = J at key ⊢
  rw [eq_div_iff (by positivity)]
  have key' : 2 * (g + a * b * c) / g * J =
      (a * (b + c - a) * edgeInt a + b * (a + c - b) * edgeInt b + c * (a + b - c) * edgeInt c) /
        g := by
    rw [← key]
    linear_combination e3 + edgeInt c * hx₀ + edgeInt b * hy₀
  field_simp at key'
  linear_combination key'

/-- **The derivative of `σ² ∫ 1 / D` in the scale `σ`.** -/
theorem hasDerivAt_scale (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (σ : ℝ) :
    HasDerivAt (fun σ => ∫ p in tri, σ ^ 2 / denA (σ ^ 2 * a) (σ ^ 2 * b) (σ ^ 2 * c) p.1 p.2)
      (∫ p in tri, 2 * σ / denA (σ ^ 2 * a) (σ ^ 2 * b) (σ ^ 2 * c) p.1 p.2 ^ 2) σ := by
  have hi (τ : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (n : ℕ) := integrableOn_div_denA
    (mul_nonneg (sq_nonneg τ) ha) (mul_nonneg (sq_nonneg τ) hb) (mul_nonneg (sq_nonneg τ) hc) hf n
  have hge (τ : ℝ) {p : ℝ × ℝ} (hp : p ∈ tri) := denA_ge_one (mul_nonneg (sq_nonneg τ) ha)
    (mul_nonneg (sq_nonneg τ) hb) (mul_nonneg (sq_nonneg τ) hc) hp.1.le hp.2.1.le hp.2.2.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict tri)
    (F := fun σ p => σ ^ 2 / denA (σ ^ 2 * a) (σ ^ 2 * b) (σ ^ 2 * c) p.1 p.2)
    (F' := fun σ p => 2 * σ / denA (σ ^ 2 * a) (σ ^ 2 * b) (σ ^ 2 * c) p.1 p.2 ^ 2)
    (bound := fun _ => 2 * (|σ| + 1)) (Metric.ball_mem_nhds σ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine .of_forall fun τ => ?_
    have := (hi τ (continuous_const (y := τ ^ 2)) 1).aestronglyMeasurable
    simpa only [pow_one] using this
  · have := hi σ (continuous_const (y := σ ^ 2)) 1
    simp only [pow_one] at this
    exact this
  · exact (hi σ (continuous_const (y := 2 * σ)) 2).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_tri).2 (.of_forall fun p hp τ hτ => ?_)
    have h1 : 1 ≤ denA (τ ^ 2 * a) (τ ^ 2 * b) (τ ^ 2 * c) p.1 p.2 ^ 2 := one_le_pow₀ (hge τ hp)
    have h2 : |τ| ≤ |σ| + 1 := by
      have h3 := abs_sub_abs_le_abs_sub τ σ
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (one_pos.trans_le h1), abs_mul, abs_two]
    exact (div_le_self (by positivity) h1).trans (by linarith)
  · exact integrableOn_const volume_tri_lt_top.ne
  · refine (ae_restrict_iff' measurableSet_tri).2 (.of_forall fun p hp τ _ => ?_)
    have h1 := (one_pos.trans_le (hge τ hp)).ne'
    set P := a * (p.1 * p.2) + b * (p.1 * (1 - p.1 - p.2)) + c * (p.2 * (1 - p.1 - p.2))
    have e (τ : ℝ) : denA (τ ^ 2 * a) (τ ^ 2 * b) (τ ^ 2 * c) p.1 p.2 = 1 + τ ^ 2 * P := by
      simp only [denA, P]
      ring
    simp only [e] at h1 ⊢
    have h := (hasDerivAt_pow 2 τ).fun_div (((hasDerivAt_pow 2 τ).mul_const P).const_add 1) h1
    refine h.congr_deriv ?_
    congr 1
    push_cast
    ring

end QED.FourLoop.SetFourA.Num

end
