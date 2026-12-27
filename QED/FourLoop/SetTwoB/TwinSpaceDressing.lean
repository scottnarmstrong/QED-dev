/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceFull
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The closed form of the photon with one vacuum polarization

The spectral integral of `dressing` has an elementary antiderivative in the speed `√(1 - u⁴)`. The
result contains one transcendental function of the photon square, `loopLog`. Its derivative, its
value at `4/3` and its size at large squares are given as well.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainPilot.Same.Folded
open QFT.Corner (J μ inside)
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s : ℝ}

/-- The square root `√(1 + 4/s)`. -/
def loopRoot (s : ℝ) : ℝ := √(1 + 4 / s)
/-- The transcendental function `2 √(1 + 4/s) arsinh (√s / 2)` of the one-loop polarization. -/
def loopLog (s : ℝ) : ℝ := 2 * loopRoot s * arsinh (√s / 2)

namespace Dressing

theorem root_sq (hs : 0 < s) : loopRoot s ^ 2 = 1 + 4 / s := sq_sqrt (by positivity)

theorem root_gt (hs : 0 < s) : 1 < loopRoot s := by
  refine lt_sqrt_of_sq_lt ?_
  have : 0 < 4 / s := by positivity
  linarith

/-- The hyperbolic angle as a logarithm. -/
theorem angle (hs : 0 < s) : 2 * arsinh (√s / 2) =
    log s + 2 * log ((1 + loopRoot s) / 2) := by
  have hq := sqrt_pos.mpr hs
  have h₁ := root_gt hs
  have e : √(1 + (√s / 2) ^ 2) = √s / 2 * loopRoot s := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, root_sq hs, div_pow,
      sq_sqrt hs.le]
    field_simp
    ring
  rw [arsinh, e, show √s / 2 + √s / 2 * loopRoot s = √s * ((1 + loopRoot s) / 2) by ring,
    log_mul hq.ne' (by positivity), log_sqrt hs.le]
  ring

/-- The same angle from the speed variable. -/
theorem angle_ratio (hs : 0 < s) :
    log (loopRoot s + 1) - log (loopRoot s - 1) = 2 * arsinh (√s / 2) := by
  have h₁ := root_gt hs
  have hm : 0 < loopRoot s - 1 := by linarith
  have h₂ : loopRoot s - 1 = 4 / (s * (loopRoot s + 1)) := by
    rw [eq_div_iff (by positivity)]
    have := root_sq hs
    calc (loopRoot s - 1) * (s * (loopRoot s + 1)) = s * (loopRoot s ^ 2 - 1) := by ring
      _ = 4 := by rw [this]; field_simp; ring
  rw [angle hs, h₂, log_div (by norm_num) (by positivity), log_mul hs.ne' (by positivity),
    log_div (by positivity) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, add_comm 1]
  push_cast
  ring

/-- The antiderivative in the speed. -/
def primitive (c v : ℝ) : ℝ :=
  v ^ 3 / 9 + (c ^ 2 / 3 - 1) * v + c * (1 - c ^ 2 / 3) / 2 * (log (c + v) - log (c - v))

theorem primitive_deriv {c v : ℝ} (h₀ : 0 ≤ v) (h₁ : v < c) :
    HasDerivAt (primitive c) (v ^ 2 * (1 - v ^ 2 / 3) / (c ^ 2 - v ^ 2)) v := by
  have a : c + v ≠ 0 := by linarith
  have b : c - v ≠ 0 := by linarith
  have h := ((((hasDerivAt_id v).pow 3).div_const 9).add
    ((hasDerivAt_id v).const_mul (c ^ 2 / 3 - 1))).add
      (((((hasDerivAt_id v).const_add c).log a).sub
        (((hasDerivAt_id v).const_sub c).log b)).const_mul
        (c * (1 - c ^ 2 / 3) / 2))
  refine h.congr_deriv ?_
  have e : c ^ 2 - v ^ 2 = (c + v) * (c - v) := by ring
  rw [e]
  simp only [id]
  field_simp
  ring

/-- The speed at a point of the spectral variable. -/
theorem speed_deriv {u : ℝ} (hu : u ∈ J) :
    HasDerivAt (fun u => √(1 - u ^ 4)) (-(2 * u ^ 3) / √(1 - u ^ 4)) u := by
  have hp : 0 < 1 - u ^ 4 := sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by norm_num))
  refine ((((hasDerivAt_pow 4 u).const_sub 1).sqrt hp.ne')).congr_deriv ?_
  have := (sqrt_pos.mpr hp).ne'
  field_simp
  norm_num

theorem row_deriv (hs : 0 < s) {u : ℝ} (hu : u ∈ J) :
    HasDerivAt (fun u => -(primitive (loopRoot s) √(1 - u ^ 4) / (4 * s))) (dressRow s u) u := by
  have hp : 0 < 1 - u ^ 4 := sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by norm_num))
  have hq := sqrt_pos.mpr hp
  have hv : √(1 - u ^ 4) < loopRoot s :=
    (sqrt_le_one.mpr (by have := pow_pos hu.1 4; linarith)).trans_lt (root_gt hs)
  have h := ((primitive_deriv hq.le hv).comp u (speed_deriv hu)).div_const (4 * s)
  refine h.neg.congr_deriv ?_
  have hu₀ := hu.1
  have e₁ : profile 1 u = √(1 - u ^ 4) * (1 - (1 - u ^ 4) / 3) / 2 := by
    rw [profile, slow, speed, one_mul, sq_sqrt hp.le]
  have e₂ : s + mass u = (s * u ^ 4 + 4) / u ^ 4 := by unfold mass; field_simp
  have e₃ : 1 + 4 / s - (1 - u ^ 4) = (s * u ^ 4 + 4) / s := by field_simp; ring
  have h₄ : 0 < s * u ^ 4 + 4 := by positivity
  rw [dressRow, e₁, e₂, root_sq hs, sq_sqrt hp.le, e₃]
  set v := √(1 - u ^ 4) with hv'
  have hv₂ : v ^ 2 = 1 - u ^ 4 := sq_sqrt hp.le
  field_simp
  rw [← hv₂]
  ring
end Dressing

open Dressing

/-- **The photon with one vacuum polarization in closed form.** -/
theorem dressing_closed (hs : 0 < s) :
    dressing s = (-5 / 9 + 4 / (3 * s) + (1 - 2 / s) * loopLog s / 3) / s := by
  have hr := root_gt hs
  have hc : ContinuousOn (fun u : ℝ => -(primitive (loopRoot s) √(1 - u ^ 4) / (4 * s)))
      (Icc 0 1) := by
    unfold primitive
    have hv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : √(1 - u ^ 4) < loopRoot s :=
      (sqrt_le_one.mpr (by have := pow_nonneg hu.1 4; linarith)).trans_lt hr
    have hv₀ (u : ℝ) : 0 ≤ √(1 - u ^ 4) := sqrt_nonneg _
    have c₀ : ContinuousOn (fun u : ℝ => √(1 - u ^ 4)) (Icc 0 1) := by fun_prop
    have c₁ := (continuousOn_const (c := loopRoot s)).add c₀ |>.log fun u hu =>
      (add_pos_of_pos_of_nonneg (by linarith) (hv₀ u)).ne'
    have c₂ := (continuousOn_const (c := loopRoot s)).sub c₀ |>.log fun u hu =>
      (sub_pos.mpr (hv u hu)).ne'
    exact ((((c₀.pow 3).div_const 9).add (continuousOn_const.mul c₀)).add
      (continuousOn_const.mul (c₁.sub c₂))).div_const _ |>.neg
  have hi : IntervalIntegrable (dressRow s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact dressRow_int hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun u hu => row_deriv hs hu) hi
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  have e₀ : primitive (loopRoot s) 0 = 0 := by simp [primitive]
  have e₁ : primitive (loopRoot s) 1 = 1 / 9 + (loopRoot s ^ 2 / 3 - 1) +
      (1 - loopRoot s ^ 2 / 3) / 2 * loopLog s := by
    rw [primitive, angle_ratio hs, loopLog]; ring
  rw [dressing_eq]
  change 4 * ∫ u in Ioo (0 : ℝ) 1, dressRow s u = _
  rw [h]
  norm_num only [one_pow, sub_self, sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, sqrt_one]
  rw [e₀, e₁, root_sq hs]
  field_simp
  ring

/-! ### Derivatives -/

theorem loopRoot_deriv (hs : 0 < s) :
    HasDerivAt loopRoot (-2 * loopRoot s / (s * (s + 4))) s := by
  have hp : 0 < 1 + 4 / s := by positivity
  have hr : 0 < loopRoot s := zero_lt_one.trans (root_gt hs)
  have h := (((hasDerivAt_inv hs.ne').const_mul 4).const_add 1).sqrt
    (by rw [← div_eq_mul_inv]; exact hp.ne')
  simp only [← div_eq_mul_inv] at h
  refine h.congr_deriv ?_
  change _ / (2 * loopRoot s) = _
  have e := root_sq hs
  rw [div_eq_div_iff (by positivity) (by positivity),
    show -2 * loopRoot s * (2 * loopRoot s) = -4 * loopRoot s ^ 2 by ring, e]
  field_simp

theorem loopLog_deriv (hs : 0 < s) :
    HasDerivAt loopLog (1 / s - 2 * loopLog s / (s * (s + 4))) s := by
  have hq := sqrt_pos.mpr hs
  have hr : 0 < loopRoot s := zero_lt_one.trans (root_gt hs)
  have h := ((loopRoot_deriv hs).const_mul 2).mul ((hasDerivAt_sqrt hs.ne').div_const 2).arsinh
  refine h.congr_deriv ?_
  have e : √(1 + (√s / 2) ^ 2) = √s / 2 * loopRoot s := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, root_sq hs, div_pow,
      sq_sqrt hs.le]
    field_simp
    ring
  rw [e, loopLog]
  have e₂ : 2 * loopRoot s * ((√s / 2 * loopRoot s)⁻¹ • (1 / (2 * √s) / 2)) = 1 / s := by
    rw [smul_eq_mul]
    field_simp
    rw [sq_sqrt hs.le]
  rw [e₂]
  ring

/-! ### Values -/

/-- The value at `s = 4/3`. -/
theorem loopLog_start : loopLog (4 / 3) = 2 * log 3 := by
  have hr : loopRoot (4 / 3) = 2 := by
    rw [loopRoot, show (1 : ℝ) + 4 / (4 / 3) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [loopLog, hr, mul_right_comm, ← angle_ratio (by norm_num), hr]
  norm_num
  ring

/-- The value at `s = 4/3` to nine decimals. -/
theorem loopLog_start_mem : loopLog (4 / 3) ∈ Ioo 2.197224577 2.1972245776 := by
  rw [loopLog_start]
  have h₁ := log_three_gt_d9
  have h₂ := log_three_lt_d9
  constructor <;> norm_num at * <;> linarith

/-- The function `loopLog` is the logarithm up to a small positive term. -/
theorem loopLog_large (hs : 1 ≤ s) :
    0 ≤ loopLog s - log s ∧ loopLog s - log s ≤ (4 + 2 * log s) / s := by
  have hs₀ : 0 < s := by linarith
  have hr := root_gt hs₀
  have hl := log_nonneg hs
  have e : loopLog s - log s =
      (loopRoot s - 1) * log s + 2 * loopRoot s * log ((1 + loopRoot s) / 2) := by
    rw [loopLog, mul_right_comm, angle hs₀]; ring
  have h₀ : 0 ≤ log ((1 + loopRoot s) / 2) := log_nonneg (by linarith)
  have h₁ : log ((1 + loopRoot s) / 2) ≤ (loopRoot s - 1) / 2 :=
    (log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
  have h₂ : (loopRoot s - 1) * (loopRoot s + 1) = 4 / s := by
    rw [show (loopRoot s - 1) * (loopRoot s + 1) = loopRoot s ^ 2 - 1 by ring, root_sq hs₀]
    ring
  have h₃ : loopRoot s - 1 ≤ 2 / s := by
    have : 4 / s = 2 * (2 / s) := by ring
    nlinarith
  have h₄ : loopRoot s * (loopRoot s - 1) ≤ 4 / s := by nlinarith
  rw [e]
  refine ⟨add_nonneg (mul_nonneg (by linarith) hl) (mul_nonneg (by linarith) h₀), ?_⟩
  calc _ ≤ 2 / s * log s + 2 * loopRoot s * ((loopRoot s - 1) / 2) := by gcongr
    _ ≤ 2 / s * log s + 4 / s := by linarith
    _ = _ := by ring
end
end QED.ChainPilot.Twin.Space
end
