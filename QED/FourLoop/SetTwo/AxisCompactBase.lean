/-
Released under Apache 2.0.
-/
module

public import QED.GradedProof.RPi4DecPoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Interpolation entirely inside the spacelike segment
-/

@[expose] public section

open Complex MeasureTheory Set QED.WickModel QED.Graded
open scoped Real
open QED.GradedProof.RPi4 QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section

open Polynomial QED.TwoLoop.PauliZeroLimit QED.Integration.TwoLoop QED.TwoLoop.ClassLimit
open QED.TwoLoop.LimitCovariance
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.TwoLoop.Bridge (IsLoopPoly)
open QED.TwoLoop.PauliZeroExplicit (numQuartic eval_numQuartic)

/-- Evaluating a numerator at the full grid can exit the spacelike segment.
Use the half grid to keep all sample points between the two endpoints. -/
def small (D : ℕ) (k : Fin (D + 1)) : ℝ := node D k / 2

theorem small_le (D : ℕ) (k : Fin (D + 1)) : |small D k| ≤ 1 / 2 := by
  obtain ⟨ha, hb⟩ := node_mem D k
  rw [small, abs_le]
  constructor <;> linarith

theorem small_mem (D : ℕ) (k : Fin (D + 1)) : small D k ∈ Ioo (-1 : ℝ) 1 :=
  dec_Icc_half_mem_Ioo (abs_le.mp (small_le D k))

private theorem extend_grid {ι : Type*} (D : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (f : ι → ℝ → ℂ), IsUPoly D f → ∀ (x : ι) (B : ℝ), 0 ≤ B →
      (∀ k, ‖f x (small D k)‖ ≤ B) → ∀ k, ‖f x (node D k)‖ ≤ H * B := by
  let lb : ℕ → ℝ := fun j => ∑ k : Fin (D + 1), ‖(lbasis D k).coeff j‖
  refine ⟨∑ j ∈ Finset.range (D + 1), lb j * 2 ^ j,
    Finset.sum_nonneg (fun j _ => by dsimp [lb]; positivity), fun f hf x B hB hgrid k => ?_⟩
  obtain ⟨p, hp, hfp⟩ := hf x
  let g : ι → ℝ → ℂ := fun y u => f y (u / 2)
  have hdeg : (p.comp (C (2 : ℂ)⁻¹ * X)).natDegree ≤ D := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp (natDegree_C_mul_le _ _)).trans (by simp)
  have he : p.comp (C (2 : ℂ)⁻¹ * X) = interp D g x :=
    Lagrange.eq_interpolate_of_eval_eq _ (node_injOn D)
      (by rw [Finset.card_univ, Fintype.card_fin]
          exact (degree_le_of_natDegree_le hdeg).trans_lt
            (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self D))) fun j _ => by
        change _ = f x (small D j)
        rw [hfp _ (small_mem D j), eval_comp, eval_mul, eval_C, eval_X, small]
        push_cast
        rw [div_eq_inv_mul]
  have hcoeff : ∀ j, ‖(interp D g x).coeff j‖ ≤ B * lb j :=
    dec_norm_interp_coeff_le (f := g) x hgrid
  have hk : ‖2 * (node D k : ℂ)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hh := abs_le.mpr (show -1 ≤ node D k ∧ node D k ≤ 1 from
      ⟨(node_mem D k).1.le, (node_mem D k).2.le⟩)
    linarith
  have hx : f x (node D k) = (interp D g x).eval (2 * (node D k : ℂ)) := by
    rw [hfp _ (node_mem D k), ← he, eval_comp, eval_mul, eval_C, eval_X,
      inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [hx, eval_interp_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (hcoeff j) (pow_le_pow_left₀ (norm_nonneg _) hk _) (by positivity)
    ((norm_nonneg _).trans (hcoeff j))).trans_eq (by ring)

theorem grid_control {ι : Type*} (D a : ℕ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (f : ι → ℝ → ℂ), IsUPoly D f → ∀ (x : ι) (B : ℝ), 0 ≤ B →
      (∀ k, ‖f x (small D k)‖ ≤ B) →
      DecTwoReg (-(1 / 2)) (1 / 2) (fun u => f x u / wt u ^ a) (Λ * B) (Λ * B) (Λ * B) := by
  obtain ⟨H, hH, hg⟩ := extend_grid (ι := ι) D
  obtain ⟨L, hL, he⟩ := dec_twoReg_div_wt_nodes (ι := ι) D a
  refine ⟨L * H, by positivity, fun f hf x B hB h => ?_⟩
  rw [mul_assoc]
  exact he f hf x _ (mul_nonneg hH hB) (hg f hf x B hB h)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end
