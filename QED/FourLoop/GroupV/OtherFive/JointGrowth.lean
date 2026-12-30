/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointEndpointWeights
public import QED.FourLoop.Passage.RowLimit

/-!
# Enough decay at both ends of the direct row

An order estimate on each nonconstant entry suffices. An arbitrary
fixed power of the logarithm is allowed, as long as there is a strict
gap in the powers of the variable. Here the orders are real numbers,
so the test applies to fractional powers too.
-/

open Filter Topology QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Bound the absolute value of a weight by a power times a polynomial in the log. -/
def Growth (l : Filter ℝ) (w : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ᶠ t in l, |w t| ≤ C * |t ^ a| * (1 + |Real.log t| ^ k)

namespace Growth

variable {l : Filter ℝ} {w : ℝ → ℝ} {a p : ℝ}

/-- Any weight with a finite limit admits exponent zero. -/
theorem bounded {v : ℝ} (h : Tendsto w l (𝓝 v)) : Growth l w 0 := by
  refine ⟨|v| + 1, 0, ?_⟩
  filter_upwards [h.abs.eventually (gt_mem_nhds (lt_add_one |v|))] with t ht
  simp only [Real.rpow_zero, abs_one, pow_zero, mul_one]
  linarith [abs_nonneg v]

/-- The positive exponent absorbs all logarithms at zero. -/
private theorem small {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Tendsto (fun t : ℝ => |t ^ p| * (1 + |Real.log t| ^ k)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [pow_zero, mul_one, abs_zero, add_zero, abs_mul, abs_pow, mul_add] using
    (tendsto_rpow_mul_log_pow hp 0).abs.add (tendsto_rpow_mul_log_pow hp k).abs

/-- The negative exponent absorbs all logarithms at infinity. -/
private theorem large {p : ℝ} (hp : p < 0) (k : ℕ) :
    Tendsto (fun t : ℝ => |t ^ p| * (1 + |Real.log t| ^ k)) atTop (𝓝 0) := by
  refine ((small (neg_pos.mpr hp) k).comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, Real.log_inv, abs_neg, Real.inv_rpow ht.le,
    Real.rpow_neg ht.le, inv_inv]

/-- Multiply the bound on the weight by a given power. -/
private theorem mul (h : Growth l w a) (pos : ∀ᶠ t in l, 0 < t)
    (hp : ∀ k : ℕ, Tendsto (fun t : ℝ => |t ^ (a + p)| * (1 + |Real.log t| ^ k)) l (𝓝 0)) :
    Tendsto (fun t => w t * t ^ p) l (𝓝 0) := by
  obtain ⟨C, k, hC⟩ := h
  have hu := (hp k).const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [pos, hC] with t ht hh
  rw [Real.norm_eq_abs, abs_mul, Real.rpow_add ht, abs_mul]
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (by ring)

/-- At zero the sum of the exponents must be positive. -/
theorem zero (h : Growth (𝓝[>] 0) w a) (hp : 0 < a + p) :
    Tendsto (fun t => w t * t ^ p) (𝓝[>] 0) (𝓝 0) :=
  h.mul self_mem_nhdsWithin (small hp)

/-- At infinity the weight can grow, but more slowly than the decay of the function. -/
theorem far (h : Growth atTop w a) (hp : a < p) :
    Tendsto (fun t => w t * t ^ (-p)) atTop (𝓝 0) :=
  h.mul (eventually_gt_atTop _) (large (by linarith))

end Growth

end QED.FourLoop.GroupV.OtherFive
