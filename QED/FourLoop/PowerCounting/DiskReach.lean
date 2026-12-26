/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskPerturb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A certified radius for moving a line by a complex four-vector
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
variable {a : Row L} {q y : Vec} {θ : Shift L} {m δ M : ℝ} {d : CVec}

def growth (m : ℝ) (q : Vec) := 7 + |m| + 3*‖Fin.tail q‖
def room (δ m : ℝ) (q : Vec) := reach (18/δ) (growth m q)

theorem growth_pos (m : ℝ) (q : Vec) : 0 < growth m q := by unfold growth; positivity
theorem room_pos (hδ : 0 < δ) (m : ℝ) (q : Vec) : 0 < room δ m q :=
  reach_pos (by positivity) (growth_pos _ _)

theorem lc_shift (a : Row L) (w : CLoops L) (q y : Vec) :
    lc a y w = lc a q w + (cv y - cv q) := by unfold lc; abel

namespace Gap

variable (h : Gap a q θ m δ)
include h

theorem growth_le (x : Loops L) :
    1+‖lc a q (bent θ x)‖ ≤ growth m q * nu (reading a x) := by
  simp only [bent,move_line,nu,time_space (x:=x)]
  exact linear_outer (h.strict le_rfl _).le _

theorem coercive (hm : m^2 ≤ M^2) (x : Loops L) :
    (nu (reading a x))^2 ≤ (18/δ) * ‖denC M 0 (lc a q (bent θ x))‖ := by
  simp only [bent,move_line,nu,time_space (x:=x)]
  exact space_bound h.positive h.small (h.margin _) le_rfl hm _

theorem nearby (hm : m^2 ≤ M^2) (hd : ‖d‖ ≤ room δ m q) (x : Loops L) :
    (nu (reading a x))^2 ≤ (2*(18/δ)) * ‖denC M 0 (lc a q (bent θ x) + d)‖ :=
  shifted_bound (div_pos (by norm_num) h.positive) (growth_pos _ _) (one_le_nu _)
    hd (h.growth_le x) (h.coercive hm x)

theorem nearby_ne (hm : m^2 ≤ M^2) (hd : ‖d‖ ≤ room δ m q) (x : Loops L) :
    denC M 0 (lc a q (bent θ x) + d) ≠ 0 := by
  intro he
  have ht := h.nearby hm hd x
  rw [he,norm_zero,mul_zero] at ht
  exact (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_nu _))).not_ge ht

theorem nearby_bound {N : CVec → ℂ} {k : ℕ} {C : ℝ} {l : List ℝ}
    (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1 + ‖w‖)^k)
    (hk : k ≤ 2*l.length) (hl : ∀ M ∈ l, m^2 ≤ M^2)
    (hd : ‖d‖ ≤ room δ m q) (x : Loops L) :
    let w := lc a q (bent θ x)+d
    ‖N w * dProdC 0 l w‖ ≤ prices C (growth m q + 1) k l (fun _ => 2*(18/δ)) *
      (nu (reading a x) ^ (2*l.length-k))⁻¹ := by
  have hδ := h.positive
  refine price_bound hC hN hk _ _ (lt_of_lt_of_le one_pos (one_le_nu _)) ?_
    (fun M => by positivity) (fun M hM => h.nearby (hl M hM) hd x)
  rw [add_mul,one_mul]
  have ht : ‖d‖ ≤ 1 := (le_min_iff.mp hd).1
  linarith only [h.growth_le x,one_le_nu (reading a x),ht,norm_add_le (lc a q (bent θ x)) d]

end Gap

end
end QED.PowerCounting
end
