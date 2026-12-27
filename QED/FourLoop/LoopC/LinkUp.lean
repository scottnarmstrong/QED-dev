/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkContr
public import QED.FourLoop.SetFour.OpenLoopSoft

/-!
# Group IV(c): the lines at energies moved up

`up h k` is the momentum `k` with the energy moved by `i h`. The words of the group carry `p + k`,
so the energies are moved up.

* `shellAt_up`, `dotC_up`: the lines of the electron, of a photon and of the closed loop;
* `prop_le`: a propagator of the electron is at most of the size of the inverse line;
* `loopProp_le`: a propagator of the closed loop falls with the momentum;
* `shell_compare`: the lines at real energies are at most a multiple of the moved ones.
-/

@[expose] public section

open Matrix MeasureTheory Complex
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.LoopC

/-- The momentum with the energy moved up by `h`. -/
noncomputable def up (h : ℝ) (k : E4) : Fin 4 → ℂ := fun μ => (k μ : ℂ) + if μ = 0 then h * I else 0

theorem up_zero (k : E4) : up 0 k = castE k := by funext μ; simp [up, castE]

theorem up_add (h h' : ℝ) (k k' : E4) : up h k + up h' k' = up (h + h') (k + k') := by
  funext μ
  simp only [up, Pi.add_apply]
  split_ifs <;> push_cast <;> ring

theorem dotC_up (h : ℝ) (k : E4) : dotC (up h k) (up h k) =
    ((sqE k - h ^ 2 : ℝ) : ℂ) + ((2 * h * k 0 : ℝ) : ℂ) * I := by
  simp only [dotC, up, sqE, Fin.sum_univ_four]
  simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, add_zero, Fin.reduceEq]
  push_cast
  linear_combination (h : ℂ) ^ 2 * I_sq

theorem shellAt_up (h : ℝ) (k : E4) : shellAt (up h k) =
    ((sqE k + 2 * h - h ^ 2 : ℝ) : ℂ) + ((-(2 * k 0 * (1 - h)) : ℝ) : ℂ) * I := by
  rw [shellAt, dotC_up]
  simp only [up, ite_true]
  push_cast
  linear_combination (-2 * (h : ℂ)) * I_sq

theorem dotC_up_re (h : ℝ) (k : E4) : (dotC (up h k) (up h k)).re = sqE k - h ^ 2 := by
  rw [dotC_up]; simp [-ofReal_sub, -ofReal_mul]

theorem shellAt_up_re (h : ℝ) (k : E4) : (shellAt (up h k)).re = sqE k + 2 * h - h ^ 2 := by
  rw [shellAt_up]; simp [-ofReal_sub, -ofReal_mul, -ofReal_neg, -ofReal_add]

theorem shellAt_up_im (h : ℝ) (k : E4) : (shellAt (up h k)).im = -(2 * k 0 * (1 - h)) := by
  rw [shellAt_up]; simp [-ofReal_sub, -ofReal_mul, -ofReal_neg, -ofReal_add]

/-- The line is at least the square of the momentum. -/
theorem sqE_le_shell {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (k : E4) : sqE k ≤ ‖shellAt (up h k)‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [shellAt_up_re]
  nlinarith

/-- **The line at a real energy** against the moved one. -/
theorem shell_compare {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (k : E4) :
    (1 - h) * ‖shellAt (castE k)‖ ≤ 2 * ‖shellAt (up h k)‖ := by
  have a := sqE_le_shell h0 h1.le k
  have b := abs_im_le_norm (shellAt (up h k))
  rw [shellAt_up_im, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos (by linarith : 0 < 1 - h)] at b
  have c : ‖shellAt (castE k)‖ ≤ sqE k + 2 * |k 0| := by
    rw [← up_zero, shellAt_up]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_one, abs_neg, abs_mul, abs_two]
    rw [abs_of_nonneg (sqE_nonneg k)]
  nlinarith [sqE_nonneg k, abs_nonneg (k 0)]

/-! ### Propagators -/

/-- The size of the matrices `γ`. -/
noncomputable def gamS : ℝ := 1 + ‖(1 : Mat)‖ + ∑ μ, ‖gammaE μ‖

theorem gamS_parts : 1 ≤ gamS ∧ ‖(1 : Mat)‖ ≤ gamS ∧ (∑ μ, ‖gammaE μ‖) ≤ gamS ∧
    ∀ μ, ‖gammaE μ‖ ≤ gamS := by
  have a := norm_nonneg (1 : Mat)
  have b : 0 ≤ ∑ μ, ‖gammaE μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨by unfold gamS; linarith, by unfold gamS; linarith, by unfold gamS; linarith,
    fun μ => ?_⟩
  have := Finset.single_le_sum (f := fun μ => ‖gammaE μ‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ μ)
  unfold gamS; linarith

theorem norm_num_le (M : ℂ) (v : Fin 4 → ℂ) :
    ‖M • (1 : Mat) - slashE v‖ ≤ gamS * (‖M‖ + ‖v‖) := by
  obtain ⟨-, h1, h2, -⟩ := gamS_parts
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, mul_add]
  exact add_le_add ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
    ((norm_slashE_le v).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))))

theorem norm_up_le {h : ℝ} (h0 : 0 ≤ h) (k : E4) : ‖up h k‖ ≤ ‖k‖ + h := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_real]; exact norm_le_pi_norm k μ
  · split_ifs
    · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h0]
    · simpa using h0

/-- **A propagator of the electron.** -/
theorem prop_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (k : E4) :
    ‖numE 1 (restE 1 + up h k)‖ * ‖shellAt (up h k)‖⁻¹ ≤
      5 * gamS * (1 + ‖shellAt (up h k)‖⁻¹) := by
  have hg := gamS_parts.1
  have a : ‖numE 1 (restE 1 + up h k)‖ ≤ gamS * (1 + (1 + (‖k‖ + h))) := by
    refine (norm_num_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (by simp) ?_)
      (by linarith))
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_up_le h0 k))
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun μ => ?_
    fin_cases μ <;> simp [restE]
  have b := (sq_norm_le_sqE k).trans (sqE_le_shell h0 h1 k)
  have c : ‖k‖ ≤ 1 + ‖shellAt (up h k)‖ := by nlinarith [norm_nonneg k]
  set D := ‖shellAt (up h k)‖ with hD
  have d : 0 ≤ D := norm_nonneg _
  have e : D * D⁻¹ ≤ 1 := mul_inv_le_one
  have f : 0 ≤ D⁻¹ := inv_nonneg.2 d
  calc _ ≤ gamS * (4 + D) * D⁻¹ := by
        refine mul_le_mul_of_nonneg_right (a.trans ?_) f
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = gamS * (4 * D⁻¹ + D * D⁻¹) := by ring
    _ ≤ gamS * (5 * (1 + D⁻¹)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring

/-- **A propagator of the closed loop.** -/
theorem loopProp_le {M : ℝ} (hM : 1 / 2 < M) : ∃ C, 0 ≤ C ∧ ∀ h k, 0 ≤ h → h ≤ 1 / 2 →
    ‖(M : ℂ) • (1 : Mat) - slashE (up h k)‖ * ‖dotC (up h k) (up h k) + (M : ℂ) ^ 2‖⁻¹ ≤
      C * (1 + ‖k‖)⁻¹ ∧ dotC (up h k) (up h k) + (M : ℂ) ^ 2 ≠ 0 := by
  have hg := gamS_parts.1
  set c := M ^ 2 - 1 / 4 with hc
  have c0 : 0 < c := by rw [hc]; nlinarith
  refine ⟨gamS * (M + 1) * (2 + 2 / c), by positivity, fun h k h0 h1 => ?_⟩
  have a : ‖k‖ ^ 2 + c ≤ ‖dotC (up h k) (up h k) + (M : ℂ) ^ 2‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, dotC_up_re, ← ofReal_pow, ofReal_re]
    have := sq_norm_le_sqE k
    nlinarith
  have n0 := norm_nonneg k
  have hp : 0 < ‖dotC (up h k) (up h k) + (M : ℂ) ^ 2‖ := lt_of_lt_of_le (by positivity) a
  refine ⟨?_, norm_pos_iff.1 hp⟩
  have b : ‖(M : ℂ) • (1 : Mat) - slashE (up h k)‖ ≤ gamS * (M + 1) * (1 + ‖k‖) := by
    refine (norm_num_le _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    have := norm_up_le h0 k
    nlinarith
  have d : (1 + ‖k‖) ^ 2 ≤ (2 + 2 / c) * (‖k‖ ^ 2 + c) := by
    have e : (2 + 2 / c) * (‖k‖ ^ 2 + c) = 2 * ‖k‖ ^ 2 + 2 * c + 2 * (‖k‖ ^ 2 / c) + 2 := by
      field_simp; ring
    have : 0 ≤ ‖k‖ ^ 2 / c := by positivity
    rw [e]
    nlinarith [sq_nonneg (‖k‖ - 1)]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hp (by positivity)]
  have g0 : 0 ≤ gamS * (M + 1) := by nlinarith
  calc _ ≤ gamS * (M + 1) * (1 + ‖k‖) * (1 + ‖k‖) :=
        mul_le_mul_of_nonneg_right b (by positivity)
    _ = gamS * (M + 1) * (1 + ‖k‖) ^ 2 := by ring
    _ ≤ gamS * (M + 1) * ((2 + 2 / c) * ‖dotC (up h k) (up h k) + (M : ℂ) ^ 2‖) :=
        mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left a (by positivity))) g0
    _ = _ := by ring


end QED.FourLoop.LoopC

end
