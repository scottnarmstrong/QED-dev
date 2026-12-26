/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit stability of each complex denominator under external variation
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open Metric
variable {w d : CVec} {K B R M ε : ℝ}

theorem dot_bound (x y : CVec) : ‖dotC x y‖ ≤ 16 * (‖x‖ * ‖y‖) := by
  have hm (i j : Fin 4) : ‖(Minkowski.metric i j:ℂ)‖ ≤ 1 := by
    unfold Minkowski.metric
    split_ifs <;> simp
  have hi (i j : Fin 4) :
      ‖(Minkowski.metric i j:ℂ) * x i * y j‖ ≤ ‖x‖ * ‖y‖ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (hm i j)).trans
      (norm_le_pi_norm x i)) (norm_le_pi_norm y j) (norm_nonneg _) (norm_nonneg _)
  unfold dotC
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hi i j)))).trans ?_)
  simp
  exact le_of_eq (by ring)

theorem perturb_eq (M ε : ℝ) (w d : CVec) :
    denC M ε (w+d) - denC M ε w = dotC d (w+d) + dotC w d := by
  simp only [denC,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,dotC,
    Pi.add_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem perturb (hd : ‖d‖ ≤ 1) (M ε : ℝ) (w : CVec) :
    ‖denC M ε (w+d) - denC M ε w‖ ≤ 32*‖d‖*(1+‖w‖) := by
  rw [perturb_eq]
  refine (norm_add_le _ _).trans ((add_le_add (dot_bound _ _) (dot_bound _ _)).trans ?_)
  nlinarith [norm_nonneg d, mul_le_mul_of_nonneg_left
    ((norm_add_le w d).trans (add_le_add_right hd _)) (norm_nonneg d)]

def reach (K B : ℝ) := min 1 (1/(64*K*B))
theorem reach_pos (hK : 0 < K) (hB : 0 < B) : 0 < reach K B := by
  unfold reach
  positivity

theorem shifted_bound (hK : 0 < K) (hB : 0 < B) (hR : 1 ≤ R) (hd : ‖d‖ ≤ reach K B)
    (hw : 1+‖w‖ ≤ B*R) (hh : R^2 ≤ K * ‖denC M ε w‖) :
    R^2 ≤ (2*K) * ‖denC M ε (w+d)‖ := by
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd
  have hi := (le_div_iff₀ (show 0 < 64*K*B by positivity)).mp hd₂
  have ht : 2*K * ‖denC M ε (w+d) - denC M ε w‖ ≤ R^2 := by
    have hr : 0 ≤ R := by linarith
    calc
      _ ≤ 2*K * (32*‖d‖*(B*R)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (perturb hd₁ _ _ _).trans (mul_le_mul_of_nonneg_left hw (by positivity))
      _ = (‖d‖*(64*K*B))*R := by ring
      _ ≤ R := mul_le_of_le_one_left hr hi
      _ ≤ _ := by nlinarith
  have hj := mul_le_mul_of_nonneg_left (norm_sub_norm_le (denC M ε w) (denC M ε (w+d))) hK.le
  rw [norm_sub_rev] at hj
  linarith

end
end QED.PowerCounting
end
