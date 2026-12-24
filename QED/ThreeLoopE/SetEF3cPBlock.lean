/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEJ2aSharp
import QED.ThreeLoopE.SetEOneFix
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The sharp vertex block `P` of `f3c`

Four electron lines with momenta `k₂`, `k₂ + k₃`, `k₂ + k₃`, `k₃` (the external vertex sits between
the two middle lines) and the photon parameters `a`, `b` of `k₂` and `k₃`. It is the crossed
block of `f2a` (`J2aFix.block`) with the middle line split in two: `pBlock`. The integral of
`U ^ (-s)` converges for `s > 2` (`pU_conv`), so the block serves for `d > 4`.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE.OneFix QED.ThreeLoopE.Sharp QED.ThreeLoopE.J2aFix

namespace QED.ThreeLoopE.F3cP

variable {a b : ℝ}

/-- The parameters of the crossed block: the two middle lines merged. -/
def yOf (x : Fin 4 → ℝ) : Fin 3 → ℝ := ![x 0, x 1 + x 2, x 3]

/-- The line of the crossed block that carries the momentum of each line. -/
def σ : Fin 4 → Fin 3 := ![0, 1, 1, 2]

theorem yOf_update (x : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    yOf (Function.update x k t) = Function.update (yOf x) (σ k) (yOf x (σ k) + (t - x k)) := by
  funext j
  fin_cases k <;> fin_cases j <;> simp [yOf, σ, Function.update]
  ring

theorem yOf_mem {x : Fin 4 → ℝ} (hx : x ∈ orth (Fin 4)) : yOf x ∈ orth (Fin 3) := by
  have hx := mem_orth.1 hx
  refine mem_orth.2 fun j => ?_
  fin_cases j <;> simp [yOf] <;> linarith [hx 0, hx 1, hx 2, hx 3]

theorem le_yOf {x : Fin 4 → ℝ} (hx : x ∈ orth (Fin 4)) (i : Fin 4) : x i ≤ yOf x (σ i) := by
  have hx := mem_orth.1 hx
  fin_cases i <;> simp [yOf, σ] <;> linarith [hx 0, hx 1, hx 2, hx 3]

theorem continuous_yOf : Continuous yOf := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp [yOf] <;> fun_prop

/-- **Convergence** of `U ^ (-s)` for `s > 2`. -/
theorem pU_conv (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : 2 < s) :
    IntegrableOn (fun x => bU a b (yOf x) ^ (-s)) (orth (Fin 4)) := by
  obtain ⟨m, hm, h1, h2, h3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ a ∧ m ≤ b :=
    ⟨min 1 (min a b), by positivity, by simp, by simp, by simp⟩
  have hp : Integrable (fun x : Fin 4 → ℝ => ∏ i, (1 + x i) ^ (-(s / 2)))
      ((volume : Measure (Fin 4 → ℝ)).restrict (orth (Fin 4))) := by
    rw [orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun i => (integral_shift (by linarith) one_pos).1
  refine Integrable.mono' (hp.const_mul ((m ^ 2) ^ (-s))) (ContinuousOn.aestronglyMeasurable
    (ContinuousOn.rpow_const (by unfold bU yOf; fun_prop) fun x hx =>
      .inl (bU_pos ha hb (mem_orth.1 (yOf_mem hx))).ne') measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have hU := bU_pos ha hb (mem_orth.1 (yOf_mem hx))
  have hx := mem_orth.1 hx
  have h4 := hx 0; have h5 := hx 1; have h6 := hx 2; have h7 := hx 3
  set P := (1 + x 0) * (1 + x 1) * (1 + x 2) * (1 + x 3)
  have hP : 0 < P := by positivity
  set e := 1 + x 0 + (x 1 + x 2) + x 3 + x 0 * (x 1 + x 2) + x 0 * x 3 + (x 1 + x 2) * x 3
  have he : 0 < e := by positivity
  have h8 : m ^ 2 * e ≤ bU a b (yOf x) := by
    have k0 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le h1
    have k1 : m ^ 2 ≤ a := by nlinarith
    have k2 : m ^ 2 ≤ b := by nlinarith
    have k3 : m ^ 2 ≤ a * b := by nlinarith
    have h56 : 0 < x 1 + x 2 := by linarith
    simp only [bU, yOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [mul_nonneg (sub_nonneg.2 k1) h7.le, mul_nonneg (sub_nonneg.2 k2) h4.le,
      mul_nonneg (sub_nonneg.2 k1) h56.le, mul_pos hb h56, mul_nonneg (sub_nonneg.2 k0)
      (mul_pos h4 h56).le, mul_nonneg (sub_nonneg.2 k0) (mul_pos h4 h7).le,
      mul_nonneg (sub_nonneg.2 k0) (mul_pos h56 h7).le]
  have h9 : P ≤ e ^ 2 := by
    have : 0 ≤ e ^ 2 - P := by
      have hD : e ^ 2 - P = x 0 ^ 2 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 1 * x 2 + 2 * x 0 ^ 2 * x 1 * x 3 +
          2 * x 0 ^ 2 * x 1 + x 0 ^ 2 * x 2 ^ 2 + 2 * x 0 ^ 2 * x 2 * x 3 + 2 * x 0 ^ 2 * x 2 +
          x 0 ^ 2 * x 3 ^ 2 + 2 * x 0 ^ 2 * x 3 + x 0 ^ 2 + 2 * x 0 * x 1 ^ 2 * x 3 +
          2 * x 0 * x 1 ^ 2 + 3 * x 0 * x 1 * x 2 * x 3 + 3 * x 0 * x 1 * x 2 +
          2 * x 0 * x 1 * x 3 ^ 2 + 5 * x 0 * x 1 * x 3 + 3 * x 0 * x 1 + 2 * x 0 * x 2 ^ 2 * x 3 +
          2 * x 0 * x 2 ^ 2 + 2 * x 0 * x 2 * x 3 ^ 2 + 5 * x 0 * x 2 * x 3 + 3 * x 0 * x 2 +
          2 * x 0 * x 3 ^ 2 + 3 * x 0 * x 3 + x 0 + x 1 ^ 2 * x 3 ^ 2 + 2 * x 1 ^ 2 * x 3 +
          x 1 ^ 2 + 2 * x 1 * x 2 * x 3 ^ 2 + 3 * x 1 * x 2 * x 3 + x 1 * x 2 + 2 * x 1 * x 3 ^ 2 +
          3 * x 1 * x 3 + x 1 + x 2 ^ 2 * x 3 ^ 2 + 2 * x 2 ^ 2 * x 3 + x 2 ^ 2 +
          2 * x 2 * x 3 ^ 2 + 3 * x 2 * x 3 + x 2 + x 3 ^ 2 + x 3 := by
        simp only [e, P]; ring
      rw [hD]; positivity
    linarith
  have h10 : P ^ (1 / 2 : ℝ) ≤ e := by
    refine (rpow_le_rpow hP.le h9 (by norm_num)).trans_eq ?_
    rw [← rpow_natCast, ← rpow_mul he.le]; norm_num
  rw [norm_of_nonneg (by positivity), finsetProd_rpow _ _ fun i _ => by linarith [hx i]]
  rw [show ∏ i, (1 + x i) = P by simp [Fin.prod_univ_four, P],
    show -(s / 2) = 1 / 2 * -s by ring, rpow_mul hP.le,
    ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow_of_nonpos (by positivity)
    ((mul_le_mul_of_nonneg_left h10 (by positivity)).trans h8) (by linarith)

/-- A function of the parameters of the crossed block, along one line of `P`. -/
theorem hasDerivAt_comp {f : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ} {k : Fin 4} {c : ℝ}
    (h : HasDerivAt (fun t => f (Function.update (yOf x) (σ k) t)) c (yOf x (σ k))) :
    HasDerivAt (fun t => f (yOf (Function.update x k t))) c (x k) := by
  have h2 := h.comp_of_eq (x k) (((hasDerivAt_id (x k)).sub_const (x k)).const_add (yOf x (σ k)))
    (by simp)
  simp only [mul_one] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [yOf_update]

/-- **The sharp block `P` of `f3c`.** -/
noncomputable def pBlock (ha : 0 < a) (hb : 0 < b) : Block 4 where
  U x := (block ha hb).U (yOf x)
  R i j x := (block ha hb).R (σ i) (σ j) (yOf x)
  B := (block ha hb).B
  s₀ := 2
  U_pos x hx := (block ha hb).U_pos _ (yOf_mem hx)
  cont_U := (block ha hb).cont_U.comp continuous_yOf.continuousOn fun _ hx => yOf_mem hx
  cont_R i j := ((block ha hb).cont_R _ _).comp continuous_yOf.continuousOn fun _ hx => yOf_mem hx
  deriv_U x hx k := hasDerivAt_comp ((block ha hb).deriv_U _ (yOf_mem hx) (σ k))
  deriv_R x hx i j k := hasDerivAt_comp ((block ha hb).deriv_R _ (yOf_mem hx) _ _ (σ k))
  bound_R x hx i j := (block ha hb).bound_R _ (yOf_mem hx) _ _
  bound_X x hx i j := by
    have h1 := (block ha hb).bound_X _ (yOf_mem hx) (σ i) (σ j)
    have h2 := le_yOf hx i
    have h3 := (mem_orth.1 hx) i
    rw [abs_mul, abs_of_pos h3]
    rw [abs_mul, abs_of_pos (h3.trans_le h2)] at h1
    exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h1
  conv s hs := pU_conv ha hb hs

end QED.ThreeLoopE.F3cP
