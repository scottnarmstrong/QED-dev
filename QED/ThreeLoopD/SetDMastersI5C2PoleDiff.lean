/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Poles
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating the moving poles

We record the pole speeds and the partial-fraction identity that arises when
differentiating an iterated integral in the parameter of its letters.
-/

public section

open Set Complex

namespace QED.ThreeLoopD.I5C2Pole

/-- Velocity of a pole as the parameter varies. -/
@[expose] noncomputable def speed (s : ℝ) : I5C2Pole → ℂ
  | zero | one => 0
  | aboveOne => ((2 * s / (1 - s ^ 2) ^ 2 : ℝ) : ℂ)
  | negInv | negSubInv => ((2 / s ^ 3 : ℝ) : ℂ)
  | posImag => I * ((-(s ^ 2)⁻¹ : ℝ) : ℂ)
  | negImag => I * (((s ^ 2)⁻¹ : ℝ) : ℂ)

theorem hasDerivAt_position {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2Pole) :
    HasDerivAt (fun y => position y a) (speed s a) s := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hsq : 0 < 1 - s ^ 2 := by nlinarith
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id s).fun_pow 2
  have hi : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s :=
    hp.fun_inv (pow_ne_zero _ hs0.ne')
  have hsInv := hasDerivAt_inv hs0.ne'
  cases a
  case zero => exact hasDerivAt_const s 0
  case one => exact hasDerivAt_const s 1
  case aboveOne =>
    unfold position speed
    apply HasDerivAt.ofReal_comp
    have hl : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * s)) s := hp.const_sub 1
    exact (hl.fun_inv hsq.ne').congr_deriv (by rw [neg_neg])
  case negInv =>
    unfold position speed
    apply HasDerivAt.ofReal_comp
    exact (HasDerivAt.neg hi).congr_deriv (by field_simp)
  case negSubInv =>
    unfold position speed
    apply HasDerivAt.ofReal_comp
    have he : (fun y : ℝ => (y ^ 2 - 1) / y ^ 2) =ᶠ[nhds s] fun y => 1 - (y ^ 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hs0] with y hy
      have hy0 : 0 < y := hy
      field_simp
    have hd : HasDerivAt (fun y : ℝ => 1 - (y ^ 2)⁻¹) (-(-(2 * s) / (s ^ 2) ^ 2)) s :=
      hi.const_sub 1
    exact (hd.congr_deriv (by field_simp)).congr_of_eventuallyEq he
  case posImag =>
    exact (hsInv.ofReal_comp.const_mul I).congr_deriv rfl
  case negImag =>
    exact ((HasDerivAt.neg hsInv).ofReal_comp.const_mul I).congr_deriv (by simp [speed])

private theorem position_re_negInv_lt_negSubInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (position s .negInv).re < (position s .negSubInv).re := by
  simp only [position, ofReal_re]
  have hs0 := hs.1
  rw [← one_div (s ^ 2), ← neg_div]
  exact div_lt_div_of_pos_right (by linarith [sq_pos_of_pos hs0]) (by positivity)

private theorem position_re_negSubInv_lt_zero {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (position s .negSubInv).re < 0 := by
  simp only [position, ofReal_re]
  have hs0 := hs.1
  exact div_neg_of_neg_of_pos (by nlinarith [hs.2]) (by positivity)

private theorem position_re_aboveOne_gt_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    1 < (position s .aboveOne).re := by
  simp only [position, ofReal_re]
  have hs0 := hs.1
  have hs1 := hs.2
  rw [← one_div, lt_div_iff₀ (by nlinarith : 0 < 1 - s ^ 2), one_mul]
  nlinarith

theorem position_injective {s : ℝ} (hs : s ∈ Ioo 0 1) : Function.Injective (position s) := by
  have hs0 := hs.1
  have hr1 := position_re_negInv_lt_negSubInv hs
  have hr2 := position_re_negSubInv_lt_zero hs
  have hr3 := position_re_aboveOne_gt_one hs
  have hi : 0 < s⁻¹ := inv_pos.mpr hs0
  intro a b h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  cases a <;> cases b <;> try rfl
  all_goals
    exfalso
    first
    | simp only [position, zero_im, one_im, ofReal_im, mul_im, I_re, I_im, zero_mul,
        one_mul, zero_add, ofReal_re] at him
      linarith only [him, hi]
    | simp only [position, zero_re, one_re, ofReal_re] at hre hr1 hr2 hr3
      linarith only [hre, hr1, hr2, hr3]

theorem position_ne_zero {s : ℝ} (hs : s ∈ Ioo 0 1) {a : I5C2Pole} (ha : a ≠ .zero) :
    position s a ≠ 0 :=
  fun h => ha (position_injective hs h)

theorem position_ne_one {s : ℝ} (hs : s ∈ Ioo 0 1) {a : I5C2Pole} (ha : a ≠ .one) :
    position s a ≠ 1 :=
  fun h => ha (position_injective hs h)

/-- The logarithmic derivative of the difference of successive poles. -/
@[expose] noncomputable def edge (s : ℝ) (a b : I5C2Pole) : ℂ :=
  (speed s a - speed s b) / (position s a - position s b)

/-- The logarithmic derivative of the difference from a fixed endpoint. -/
@[expose] noncomputable def boundary (s : ℝ) (a : I5C2Pole) (v : ℝ) : ℂ :=
  -speed s a * kernel s a v

theorem edge_symm (s : ℝ) (a b : I5C2Pole) : edge s a b = edge s b a := by
  unfold edge
  rw [← neg_sub (speed s a) (speed s b), ← neg_sub (position s a) (position s b), neg_div_neg_eq]

@[simp] theorem boundary_zero_pole (s v : ℝ) : boundary s .zero v = 0 := by
  simp [boundary, speed]

@[simp] theorem boundary_one_pole (s v : ℝ) : boundary s .one v = 0 := by
  simp [boundary, speed]

theorem boundary_at_zero (s : ℝ) (a : I5C2Pole) : boundary s a 0 = edge s a .zero := by
  simp only [boundary, kernel, edge, speed, position, ofReal_zero, zero_sub, sub_zero, inv_neg,
    neg_mul_neg, div_eq_mul_inv]

theorem continuousAt_boundary_zero {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2Pole) :
    ContinuousAt (boundary s a) 0 := by
  by_cases ha : a = .zero
  · subst a
    rw [show boundary s .zero = fun _ => 0 from funext (boundary_zero_pole s)]
    exact continuousAt_const
  · unfold boundary kernel
    refine continuousAt_const.mul ((continuous_ofReal.continuousAt.sub continuousAt_const).inv₀ ?_)
    simpa using position_ne_zero hs ha

theorem hasDerivAt_kernel_param {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2Pole) :
    HasDerivAt (fun y => kernel y a v) (speed s a * kernel s a v ^ 2) s := by
  have hp : HasDerivAt (fun y => (v : ℂ) - position y a) (-speed s a) s :=
    (hasDerivAt_position hs a).const_sub (v : ℂ)
  exact (hp.fun_inv (sub_position_ne_zero hs hv a)).congr_deriv (by simp [kernel, div_eq_mul_inv])

theorem hasDerivAt_boundary_arg {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2Pole) :
    HasDerivAt (boundary s a) (speed s a * kernel s a v ^ 2) v := by
  have hp : HasDerivAt (fun y : ℝ => (y : ℂ) - position s a) 1 v := by
    simpa using (hasDerivAt_id v).ofReal_comp.sub_const (position s a)
  exact ((hp.fun_inv (sub_position_ne_zero hs hv a)).const_mul (-speed s a)).congr_deriv
    (by simp [kernel, div_eq_mul_inv])

theorem boundary_kernel_edge {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a b : I5C2Pole) :
    boundary s a v * kernel s b v + edge s a b * (kernel s a v - kernel s b v) =
      kernel s a v * boundary s b v := by
  by_cases hab : a = b
  · subst b
    simp [mul_comm]
  have hpos : position s a - position s b ≠ 0 :=
    sub_ne_zero.mpr ((position_injective hs).ne hab)
  have ha := sub_position_ne_zero hs hv a
  have hb := sub_position_ne_zero hs hv b
  unfold boundary edge kernel
  field_simp
  ring

end QED.ThreeLoopD.I5C2Pole
