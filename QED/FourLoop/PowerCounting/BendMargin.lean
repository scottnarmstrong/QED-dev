/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict mass inequality implies a quadratic margin on all spatial momenta
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

theorem cauchy (u y : Space) (a m : ℝ) :
    (project u y + a*m)^2 ≤ (sq3 u + a^2)*(sq3 y + m^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (pack a u) (pack m y)
  simpa [Fin.sum_univ_succ,pack,project,sq3,add_comm] using h

theorem spatial_cost (r q : Space) (m : ℝ) (hm : 0 < m) :
    1+‖r‖^2 ≤ (2 + (1 + 2*‖q‖^2)/m^2) * (sq3 (r+q)+m^2) := by
  have ha : ‖r‖ ≤ ‖r+q‖ + ‖q‖ := by
    simpa using norm_sub_le (r+q) q
  have hr : ‖r‖^2 ≤ 2*(sq3 (r+q) + ‖q‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, sq_nonneg (‖r+q‖-‖q‖),
      norm_sq_le_sq3 (r+q)]
  have h : 1 + 2*‖q‖^2 ≤ (1 + 2*‖q‖^2)/m^2 * (sq3 (r+q)+m^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq3_nonneg _)) (by positivity)
  rw [add_mul]
  linarith [sq_nonneg m]

variable {u : Space} {b m : ℝ}

theorem positive_margin (hm : 0 < m) (hb : b^2 < (1-sq3 u)*m^2) :
    0 < 1 - (sq3 u + (b/m)^2) := by
  rw [sub_pos,add_comm,← lt_sub_iff_add_lt,div_pow,div_lt_iff₀ (by positivity)]
  exact hb

theorem spatial_margin (hm : 0 < m) (hb : b^2 < (1-sq3 u)*m^2) (q : Space) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : Space,
      δ*(1+‖r‖^2) ≤ sq3 (r+q) + m^2 - (project u (r+q) + b)^2 := by
  let D := 1 - (sq3 u + (b/m)^2)
  let K := 2 + (1 + 2*‖q‖^2)/m^2
  have hd : 0 < D := positive_margin hm hb
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min 1 (D/K), by positivity, min_le_left _ _,fun r => ?_⟩
  have hh := cauchy u (r+q) (b/m) m
  rw [div_mul_cancel₀ _ hm.ne'] at hh
  calc
    _ ≤ (D/K) * (K * (sq3 (r+q)+m^2)) :=
      mul_le_mul (min_le_right _ _) (spatial_cost r q m hm) (by positivity) (by positivity)
    _ = D * (sq3 (r+q)+m^2) := by rw [← mul_assoc,div_mul_cancel₀ _ hk.ne']
    _ ≤ _ := by unfold D; linarith only [hh]

theorem give_gap {a : Row L} {q : Vec} {θ : Shift L} (hm : 0 < m)
    (hb : b^2 < (1-sq3 u)*m^2)
    (hr : ∀ v, offset a q θ v = project u (reading a v + Fin.tail q) + b) :
    ∃ δ, Gap a q θ m δ := by
  obtain ⟨δ,hδ,hδ',h⟩ := spatial_margin hm hb (Fin.tail q)
  exact ⟨δ,hδ,hδ',fun v => by rw [hr]; exact h _⟩

end
end QED.PowerCounting
end
