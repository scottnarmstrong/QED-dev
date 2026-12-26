/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform line estimates using only masses present on that line
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

theorem list_price (ε : ℝ) (w : CVec) (K : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hK : ∀ M, 0 ≤ K M) (l : List ℝ)
    (h : ∀ M ∈ l, R^2 ≤ K M * ‖denC M ε w‖) :
    ‖dProdC ε l w‖ ≤ (l.map K).prod * (R ^ (2*l.length))⁻¹ := by
  induction l with
  | nil => simp [dProdC]
  | cons M l ih =>
    have hi := inverse_rule hR (h M (by simp))
    have hl := ih (fun m hm => h m (by simp [hm]))
    rw [show dProdC ε (M::l) w = (denC M ε w)⁻¹ * dProdC ε l w by rfl,norm_mul]
    refine (mul_le_mul hi hl (norm_nonneg _) (mul_nonneg (hK _) (by positivity))).trans ?_
    simp only [List.map_cons,List.prod_cons,List.length_cons,mul_add,mul_one,pow_add,mul_inv]
    exact le_of_eq (by ring)

variable {N : CVec → ℂ} {d : ℕ} {C : ℝ} {l : List ℝ}

def prices (C B : ℝ) (d : ℕ) (l : List ℝ) (K : ℝ → ℝ) :=
  C * B^d * (l.map K).prod

theorem price_bound (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1 + ‖w‖)^d)
    (hd : d ≤ 2*l.length) (ε : ℝ) (w : CVec) {R B : ℝ} (hR : 0 < R)
    (hB : 1+‖w‖ ≤ B*R) {K : ℝ → ℝ}
    (hK : ∀ M, 0 ≤ K M) (h : ∀ M ∈ l, R^2 ≤ K M * ‖denC M ε w‖) :
    ‖N w * dProdC ε l w‖ ≤ prices C B d l K * (R^(2*l.length-d))⁻¹ := by
  have hn := (hN w).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hB d) hC)
  rw [norm_mul]
  refine (mul_le_mul hn (list_price ε w K hR hK l h) (norm_nonneg _)
    ((norm_nonneg _).trans hn)).trans (le_of_eq ?_)
  rw [prices,← inv_pow_sub_mul hR hd,mul_pow]
  ring

theorem fixed_space (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1 + ‖w‖)^d)
    (hd : d ≤ 2*l.length) {ε b : ℝ} (hε : 0 < ε) (y : Space)
    (hg : ∀ M ∈ l, b^2 < sq3 y+M^2) :
    ∃ A, ∀ z ∈ rotRect 1, ∀ t : ℝ, ‖N (mk (z*t+b) y) * dProdC ε l (mk (z*t+b) y)‖ ≤
      A * ((1+|t|)^(2*l.length-d))⁻¹ := by
  refine ⟨prices C (4+|b|+‖y‖) d l (fun M => innerCost (sq3 y+M^2) b ε),?_⟩
  intro z hz t
  refine price_bound hC hN hd ε _ (by positivity) ?_
    (fun M => (innerCost_pos (add_nonneg (sq3_nonneg y) (sq_nonneg M)) hε).le) ?_
  · nlinarith [linear_inner hz t b y, abs_nonneg t, abs_nonneg b, norm_nonneg y]
  · intro M hM
    rw [pole_eq]
    exact time_bound hz hε (hg _ hM) t

theorem all_space (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1 + ‖w‖)^d)
    (hd : d ≤ 2*l.length) {m δ ε b : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : ∀ M ∈ l, m^2 ≤ M^2) (r q : Space)
    (hg : δ * (1+‖r‖^2) ≤ sq3 (r+q) + m^2 - b^2) (hε : 0 ≤ ε) (t : ℝ) :
    ‖N (mk (zeta*t+b) (r+q)) * dProdC ε l (mk (zeta*t+b) (r+q))‖ ≤
      prices C (7+|m|+3*‖q‖) d l (fun _ => 18/δ) *
        ((1+‖pack t r‖)^(2*l.length-d))⁻¹ := by
  exact price_bound hC hN hd _ _ (by positivity)
    (linear_outer (show b^2 ≤ sq3 (r+q)+m^2 by
      linarith only [hg,show 0 ≤ δ * (1+‖r‖^2) by positivity]) t)
    (fun _ => by positivity) (fun M hM => space_bound hδ hδ' hg hε (hl M hM) t)

end
end QED.PowerCounting
end
