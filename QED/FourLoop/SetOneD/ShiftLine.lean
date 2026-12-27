/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftLegs
import QED.FourLoop.PowerCounting.PolarResolvent
import QED.FourLoop.SetOneC.PolarizationValueWard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Euclidean electron line at slightly complex external momentum

`lineZ M v z` is the Euclidean propagator of mass `M` at the momentum `v + (0, z, 0, 0)`, with a
complex number `z`. For `|z| < 1/4` and `M ≥ 1` it is analytic in `z` and bounded by a constant
times `decay v = (1 + ‖v‖)⁻¹`. The identities `line_mass`, `line_leg` and `line_sq` express
differences of two propagators, and the square of a propagator, by products.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.PowerCounting QED.PowerCounting.Plane QED.FourLoop.Turn
open QED.ChainProof.RepsIntBB (epC denC numC dotC slashC gammaBound)
open Metric
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.QuenchedLoop

noncomputable section

abbrev Spin4 := Matrix (Fin 4) (Fin 4) ℂ

/-! ### The momentum -/

/-- The Euclidean momentum `v + (0, z, 0, 0)`. -/
def moved (v : Vec) (z : ℂ) : Fin 4 → ℂ :=
  ![Complex.I * v 0, v 1 + z, v 2, v 3]

/-- The Euclidean electron propagator at the momentum `v + (0, z, 0, 0)`. -/
def lineZ (M : ℝ) (v : Vec) (z : ℂ) : Spin4 := epC M 0 (moved v z)

/-- The inverse of its denominator. -/
def poleZ (M : ℝ) (v : Vec) (z : ℂ) : ℂ := (denC M 0 (moved v z))⁻¹

/-- The external momentum. -/
def legVec (κ : ℝ) : Vec := ![0, κ, 0, 0]

theorem lineZ_real (M : ℝ) (v : Vec) (κ : ℝ) : lineZ M v κ = euclidLine M (v + legVec κ) := by
  rw [lineZ, euclidLine]
  congr 1
  rw [turn_point]
  have h : ∀ i, moved v κ i = ChainProof.RepsIntBB.mk (Complex.I * ((v + legVec κ) 0 : ℝ) +
      ((0 : Vec) 0 : ℝ)) (Fin.tail (v + legVec κ) + Fin.tail (0 : Vec)) i := by
    intro i
    match i with
    | 0 => simp [moved, legVec]
    | 1 =>
      simp only [moved, legVec, ChainProof.RepsIntBB.mk_one, Pi.add_apply, Fin.tail]
      change ((v 1 : ℝ) : ℂ) + κ = ((v 1 + κ + 0 : ℝ) : ℂ)
      simp
    | 2 =>
      simp only [moved, legVec, ChainProof.RepsIntBB.mk_two, Pi.add_apply, Fin.tail]
      change ((v 2 : ℝ) : ℂ) = ((v 2 + 0 + 0 : ℝ) : ℂ)
      simp
    | 3 =>
      simp only [moved, legVec, ChainProof.RepsIntBB.mk_three, Pi.add_apply, Fin.tail]
      change ((v 3 : ℝ) : ℂ) = ((v 3 + 0 + 0 : ℝ) : ℂ)
      simp
  exact funext h

theorem den_moved (M : ℝ) (v : Vec) (z : ℂ) :
    denC M 0 (moved v z) = (v 0 : ℂ) ^ 2 + (v 1 + z) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2 +
      (M : ℂ) ^ 2 := by
  simp [denC, dotC, moved, Minkowski.metric, Fin.sum_univ_four]
  linear_combination -(v 0 : ℂ) ^ 2 * Complex.I_sq

/-- The decay of a propagator. -/
def decay (v : Vec) : ℝ := (1 + ‖v‖)⁻¹

theorem decay_pos (v : Vec) : 0 < decay v := inv_pos.mpr (by positivity)

theorem decay_le_one (v : Vec) : decay v ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg v])

theorem continuous_decay : Continuous decay :=
  (continuous_const.add continuous_norm).inv₀ fun v =>
    (by positivity : (0 : ℝ) < 1 + ‖v‖).ne'

theorem decay_mul_add (a b : Vec) : decay a * decay (a + b) ≤ decay b := by
  rw [decay, decay, decay, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have : ‖b‖ ≤ ‖a‖ + ‖a + b‖ := by
    have := norm_sub_le (a + b) a
    rw [add_sub_cancel_left] at this
    linarith
  nlinarith [norm_nonneg a, norm_nonneg (a + b)]

theorem decay_add_le (a b : Vec) : decay (a + b) ≤ (1 + ‖b‖) * decay a := by
  rw [decay, decay, inv_le_iff_one_le_mul₀ (by positivity)]
  have : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    have := norm_sub_le (a + b) b
    rwa [add_sub_cancel_right] at this
  have h : 0 < 1 + ‖a‖ := by positivity
  rw [mul_comm (1 + ‖b‖), mul_assoc, ← div_eq_inv_mul, one_le_div h]
  nlinarith [norm_nonneg b, norm_nonneg (a + b)]

/-! ### Bounds -/

variable {M : ℝ} {z : ℂ}

theorem den_lower (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (v : Vec) :
    (1 + ‖v‖) ^ 2 / 4 ≤ ‖denC M 0 (moved v z)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have hx := (Complex.abs_re_le_norm z).trans hz
  have hy := (Complex.abs_im_le_norm z).trans hz
  obtain ⟨x0, x1⟩ := abs_le.mp hx
  obtain ⟨y0, y1⟩ := abs_le.mp hy
  have hv : ‖v‖ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    have h1 : ‖v‖ ≤ √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      have h0 := sq_nonneg (v 0)
      have h1 := sq_nonneg (v 1)
      have h2 := sq_nonneg (v 2)
      have h3 := sq_nonneg (v 3)
      match i with
      | 0 => linarith
      | 1 => linarith
      | 2 => linarith
      | 3 => linarith
    calc ‖v‖ ^ 2 ≤ √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (by positivity)
  have e : (denC M 0 (moved v z)).re =
      v 0 ^ 2 + ((v 1 + z.re) ^ 2 - z.im ^ 2) + v 2 ^ 2 + v 3 ^ 2 + M ^ 2 := by
    rw [den_moved]
    simp [pow_two]
  rw [e]
  nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (v 1 + 2 * z.re), norm_nonneg v,
    mul_nonneg (sub_nonneg.mpr x0) (sub_nonneg.mpr x1),
    mul_nonneg (sub_nonneg.mpr y0) (sub_nonneg.mpr y1)]

theorem den_ne (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (v : Vec) : denC M 0 (moved v z) ≠ 0 := by
  rw [← norm_pos_iff]
  exact lt_of_lt_of_le (by positivity) (den_lower hM hz v)

theorem den_real (hM : 1 ≤ M) (κ : ℝ) (v : Vec) : denC M 0 (moved v κ) ≠ 0 := by
  have h : (0 : ℝ) < v 0 ^ 2 + (v 1 + κ) ^ 2 + v 2 ^ 2 + v 3 ^ 2 + M ^ 2 := by
    have : 0 < M := by linarith
    positivity
  rw [den_moved]
  exact_mod_cast h.ne'

theorem pole_le (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (v : Vec) : ‖poleZ M v z‖ ≤ 4 * decay v ^ 2 := by
  rw [poleZ, norm_inv, decay, inv_pow, ← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (by positivity) (den_lower hM hz v)

/-- The constant in the bound of the propagator. -/
def lineBound (M : ℝ) : ℝ := 4 * (M + 16 * gammaBound)

theorem lineBound_nonneg (hM : 1 ≤ M) : 0 ≤ lineBound M := by
  have := QED.ChainProof.RepsIntBB.gammaBound_nonneg
  unfold lineBound
  positivity

theorem line_le (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (v : Vec) :
    ‖lineZ M v z‖ ≤ lineBound M * decay v := by
  have hg := QED.ChainProof.RepsIntBB.gammaBound_nonneg
  have hv (i : Fin 4) : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
  have hq : ∀ i, ‖moved v z i‖ ≤ 1 + ‖v‖ := by
    intro i
    fin_cases i
    · simpa [moved] using (hv 0).trans (by linarith)
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hv 1]
    · simpa [moved] using (hv 2).trans (by linarith)
    · simpa [moved] using (hv 3).trans (by linarith)
  have hn : ‖numC M (moved v z)‖ ≤ (M + 16 * gammaBound) * (1 + ‖v‖) := by
    unfold numC
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(M : ℂ) • (1 : Spin4)‖ ≤ M := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_one,
        mul_one]
    have h2 := QED.ChainProof.RepsIntBB.norm_slashC_le hq
    nlinarith [norm_nonneg v]
  have hp := pole_le hM hz v
  rw [poleZ] at hp
  have hd : decay v * (1 + ‖v‖) = 1 := inv_mul_cancel₀ (by positivity)
  calc ‖lineZ M v z‖ = ‖(denC M 0 (moved v z))⁻¹‖ * ‖numC M (moved v z)‖ := norm_smul _ _
    _ ≤ (4 * decay v ^ 2) * ((M + 16 * gammaBound) * (1 + ‖v‖)) :=
        mul_le_mul hp hn (norm_nonneg _) (by positivity)
    _ = lineBound M * decay v * (decay v * (1 + ‖v‖)) := by rw [lineBound]; ring
    _ = lineBound M * decay v := by rw [hd, mul_one]

/-! ### Regularity -/

theorem moved_diff (v : Vec) : Differentiable ℂ (moved v) := by
  refine differentiable_pi.mpr fun i => ?_
  match i with
  | 0 => exact differentiable_const _
  | 1 => exact (differentiable_const _).add differentiable_id
  | 2 => exact differentiable_const _
  | 3 => exact differentiable_const _

theorem line_diff (hM : 1 ≤ M) (v : Vec) : DifferentiableOn ℂ (lineZ M v) (ball 0 (1 / 4)) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  exact QED.ChainProof.RepsIntBB.differentiableAt_epC M 0 (moved_diff v w)
    (den_ne hM (mem_ball_zero_iff.mp hw).le v)

theorem pole_diff (hM : 1 ≤ M) (v : Vec) : DifferentiableOn ℂ (poleZ M v) (ball 0 (1 / 4)) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  exact QED.ChainProof.RepsIntBB.differentiableAt_inv_denC M 0 (moved_diff v w)
    (den_ne hM (mem_ball_zero_iff.mp hw).le v)

theorem moved_cont (z : ℂ) : Continuous fun v : Vec => moved v z := by
  refine continuous_pi fun i => ?_
  match i with
  | 0 => exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))
  | 1 => exact (Complex.continuous_ofReal.comp (continuous_apply 1)).add continuous_const
  | 2 => exact Complex.continuous_ofReal.comp (continuous_apply 2)
  | 3 => exact Complex.continuous_ofReal.comp (continuous_apply 3)

theorem pole_cont (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) : Continuous fun v => poleZ M v z := by
  refine Continuous.inv₀ ?_ fun v => den_ne hM hz v
  simp only [den_moved]
  fun_prop

theorem line_cont (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) : Continuous fun v => lineZ M v z := by
  refine (pole_cont hM hz).smul ?_
  unfold numC slashC
  have h (i : Fin 4) : Continuous fun v : Vec => moved v z i := (continuous_apply i).comp
    (moved_cont z)
  fun_prop

/-! ### Differences and squares -/

open QED.PowerCounting.Polarization (companion companion_prod num_prod)

theorem line_left {v : Vec} (h : denC M 0 (moved v z) ≠ 0) :
    companion M (moved v z) * lineZ M v z = 1 := by
  rw [lineZ, epC, Matrix.mul_smul, companion_prod, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem line_right {v : Vec} (h : denC M 0 (moved v z) ≠ 0) :
    lineZ M v z * companion M (moved v z) = 1 :=
  mul_eq_one_comm.mp (line_left h)

/-- The difference of the propagators of two masses. -/
theorem line_mass {M' : ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M') (hz : ‖z‖ ≤ 1 / 4) (v : Vec) :
    lineZ M v z - lineZ M' v z = ((M' : ℂ) - M) • (lineZ M v z * lineZ M' v z) := by
  have h : companion M' (moved v z) - companion M (moved v z) =
      ((M' : ℂ) - M) • (1 : Spin4) := by
    rw [companion, companion, add_sub_add_right_eq_sub, ← sub_smul]
  calc lineZ M v z - lineZ M' v z =
      lineZ M v z * (companion M' (moved v z) - companion M (moved v z)) * lineZ M' v z := by
        rw [Matrix.mul_sub, Matrix.sub_mul, line_right (den_ne hM hz v), Matrix.mul_assoc,
          line_left (den_ne hM' hz v), Matrix.mul_one, Matrix.one_mul]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **The Ward identity of a line.** The vertex of an external photon polarized along its momentum,
between the lines with and without this momentum. -/
theorem line_leg (hM : 1 ≤ M) {v : Vec} (hz : denC M 0 (moved v z) ≠ 0) :
    z • (lineZ M v z * Dirac.gamma 1 * lineZ M v 0) = lineZ M v 0 - lineZ M v z := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 4 := by norm_num
  have hs : slashC (moved v z) = slashC (moved v 0) + z • Dirac.gamma 1 := by
    simp only [slashC, moved, Minkowski.metric, Fin.sum_univ_four]
    simp
    module
  have h : companion M (moved v z) - companion M (moved v 0) = z • Dirac.gamma 1 := by
    rw [companion, companion, hs]
    abel
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h, Matrix.mul_sub, Matrix.sub_mul,
    line_right hz, Matrix.mul_assoc, line_left (den_ne hM h0 v), Matrix.mul_one, Matrix.one_mul]

/-- The square of a propagator. -/
theorem line_sq {v : Vec} (hz : denC M 0 (moved v z) ≠ 0) :
    lineZ M v z * lineZ M v z = poleZ M v z • ((2 * M : ℂ) • lineZ M v z - 1) := by
  have h : numC M (moved v z) = (2 * M : ℂ) • (1 : Spin4) - companion M (moved v z) := by
    rw [numC, companion]
    module
  have e : lineZ M v z = poleZ M v z • numC M (moved v z) := rfl
  conv_lhs => rw [show lineZ M v z * lineZ M v z =
    lineZ M v z * (poleZ M v z • numC M (moved v z)) from congrArg _ e]
  rw [Matrix.mul_smul, h, Matrix.mul_sub, line_right hz, Matrix.mul_smul, Matrix.mul_one]

theorem pole_mass {M' : ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M') (hz : ‖z‖ ≤ 1 / 4) (v : Vec) :
    poleZ M v z - poleZ M' v z = ((M' : ℂ) ^ 2 - M ^ 2) * (poleZ M v z * poleZ M' v z) := by
  have h : denC M' 0 (moved v z) - denC M 0 (moved v z) = (M' : ℂ) ^ 2 - M ^ 2 := by
    rw [den_moved, den_moved]
    ring
  have a := den_ne hM hz v
  have b := den_ne hM' hz v
  rw [poleZ, poleZ, ← h]
  field_simp

end

end QED.FourLoop.QuenchedLoop
end
