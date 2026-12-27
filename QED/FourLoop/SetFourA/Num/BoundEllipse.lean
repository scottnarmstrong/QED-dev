/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundPoint

/-!
# Points of an ellipse, and the root of the area factor

`ellipse_axes` gives the inequality with the two semiaxes for a point whose distances from the foci
have a bounded sum. `rootC r w` is a holomorphic square root of
`(2 - r (1 - w)) (2 + r (1 + w))`; with a square root of `1 - w²` it gives the root of the area
factor.
-/

@[expose] public section

open Complex Set

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### Ellipses -/

theorem isClosed_ellipse (a b ρ : ℝ) : IsClosed (ellipse a b ρ) :=
  isClosed_le (by fun_prop) continuous_const

/-- The inequality with the semiaxes: center `c`, half distance `h` of the foci, large semiaxis
`A`. -/
theorem ellipse_axes {c h A : ℝ} (hA : 0 < A) {z : ℂ}
    (hz : ‖z - ((c - h : ℝ) : ℂ)‖ + ‖z - ((c + h : ℝ) : ℂ)‖ ≤ 2 * A) :
    (z.re - c) ^ 2 * (A ^ 2 - h ^ 2) + z.im ^ 2 * A ^ 2 ≤ A ^ 2 * (A ^ 2 - h ^ 2) := by
  have sq : ∀ a : ℝ, ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
    intro a
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    ring
  have e₁ := sq (c - h)
  have e₂ := sq (c + h)
  have n₁ := norm_nonneg (z - ((c - h : ℝ) : ℂ))
  have n₂ := norm_nonneg (z - ((c + h : ℝ) : ℂ))
  generalize ‖z - ((c - h : ℝ) : ℂ)‖ = d₁ at *
  generalize ‖z - ((c + h : ℝ) : ℂ)‖ = d₂ at *
  have k : d₂ ^ 2 ≤ (2 * A - d₁) ^ 2 := pow_le_pow_left₀ n₂ (by linarith) 2
  have k' : A * d₁ ≤ A ^ 2 + h * (z.re - c) := by linarith
  have k'' := pow_le_pow_left₀ (mul_nonneg hA.le n₁) k' 2
  rw [mul_pow, e₁] at k''
  linarith

/-- The ellipse of the contract in the form of `ellipse_axes`. -/
theorem ellipse_mem {a b ρ : ℝ} {z : ℂ} (hz : z ∈ ellipse a b ρ) :
    ‖z - (((a + b) / 2 - (b - a) / 2 : ℝ) : ℂ)‖ + ‖z - (((a + b) / 2 + (b - a) / 2 : ℝ) : ℂ)‖ ≤
      2 * ((b - a) / 2 * ((ρ + ρ⁻¹) / 2)) := by
  have e₁ : (a + b) / 2 - (b - a) / 2 = a := by ring
  have e₂ : (a + b) / 2 + (b - a) / 2 = b := by ring
  rw [e₁, e₂]
  refine le_trans hz (le_of_eq ?_)
  ring

/-- Differentiability at the points of a closed set. -/
theorem diffContOnCl_interior {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℂ}
    (h : ∀ z ∈ K, DifferentiableAt ℂ f z) : DiffContOnCl ℂ f (interior K) :=
  ⟨fun z hz ↦ (h z (interior_subset hz)).differentiableWithinAt, fun z hz ↦
    (h z (closure_minimal interior_subset hK hz)).continuousAt.continuousWithinAt⟩

/-! ### The root of the area factor -/

/-- A square root of `(2 - r (1 - w)) (2 + r (1 + w))`. -/
noncomputable def rootC (r w : ℂ) : ℂ :=
  (2 - r * (1 - w)) ^ (1 / 2 : ℂ) * (2 + r * (1 + w)) ^ (1 / 2 : ℂ)

theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← cpow_nat_mul]
  norm_num

theorem rootC_sq (r w : ℂ) : rootC r w ^ 2 = (2 - r * (1 - w)) * (2 + r * (1 + w)) := by
  rw [rootC, mul_pow, cpow_half_sq, cpow_half_sq]

/-- With a square root of `1 - w²` the root of the area factor. -/
theorem isAreaRoot_mul {r w q : ℂ} (hq : q ^ 2 = 1 - w ^ 2) : IsAreaRoot r w (q * rootC r w) := by
  rw [IsAreaRoot, mul_pow, rootC_sq, hq, cosShortMiddle]
  ring

theorem norm_cpow_half_sq (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, cpow_half_sq]

theorem ofReal_cpow_half {a : ℝ} (ha : 0 ≤ a) : (a : ℂ) ^ (1 / 2 : ℂ) = (√a : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow ha]
  push_cast
  rfl

theorem rootC_ofReal {r w : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    rootC r w = (√((2 + r * w) ^ 2 - r ^ 2) : ℂ) := by
  have a : r * (1 - w) ≤ 1 :=
    (mul_le_of_le_one_right hr.1 (by linarith [hw.1])).trans hr.2
  have b : 0 ≤ r * (1 + w) := mul_nonneg hr.1 (by linarith [hw.1])
  have e₁ : (2 - (r : ℂ) * (1 - w)) = ((2 - r * (1 - w) : ℝ) : ℂ) := by push_cast; rfl
  have e₂ : (2 + (r : ℂ) * (1 + w)) = ((2 + r * (1 + w) : ℝ) : ℂ) := by push_cast; rfl
  rw [rootC, e₁, e₂, ofReal_cpow_half (by linarith), ofReal_cpow_half (by linarith), ← ofReal_mul,
    ← Real.sqrt_mul (by linarith)]
  congr 3
  ring

theorem root_areaFactor {r w q : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q)
    (hq' : q ^ 2 = 1 - w ^ 2) : (q : ℂ) * rootC r w = (√(areaFactor r w) : ℂ) := by
  rw [rootC_ofReal hr hw, areaFactor, ← hq', Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq,
    ofReal_mul]

theorem differentiableAt_rootC {r w : ℂ} (h₁ : 0 < (2 - r * (1 - w)).re)
    (h₂ : 0 < (2 + r * (1 + w)).re) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ ↦ rootC v.1 v.2) (r, w) := by
  unfold rootC
  refine DifferentiableAt.mul ?_ ?_
  · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop) (Or.inl h₁)
  · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop) (Or.inl h₂)

end QED.FourLoop.SetFourA.Num.Bound
