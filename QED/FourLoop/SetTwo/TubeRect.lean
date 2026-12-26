/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeHolomorphic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Control of the real-to-rotated energy deformation below the electron threshold
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Integration.ThreeLoop QED.OneLoop
variable {b : ℝ}

def bill (P : Params) (ε b : ℝ) (y : Space) :=
  4+|b|+‖y‖+∑ f, innerCost (sq3 y + P.mass f ^ 2) b ε

theorem nonnegative (P : Params) (he : 0 < ε) (b : ℝ) (y : Space) :
    0 ≤ ∑ f, innerCost (sq3 y + P.mass f ^ 2) b ε :=
  Finset.sum_nonneg fun _ _ => (innerCost_pos (add_nonneg (sq3_nonneg _) (sq_nonneg _)) he).le

theorem bill_pos (P : Params) (he : 0 < ε) (b : ℝ) (y : Space) :
    0 ≤ bill P ε b y :=
  add_nonneg (by positivity) (nonnegative _ he _ _)

theorem room (hp : Regulated P) (hb : |b| < P.m/2) (y : Space) (f : Fin 3) :
    b^2 < sq3 y + P.mass f ^ 2 := by
  have hm := hp.hm
  have h := pow_lt_pow_left₀ (hb.trans (half_lt_self hm)) (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h
  exact h.trans_le ((pow_le_pow_left₀ hm.le (mass_min hp f) _).trans
    (le_add_of_nonneg_left (sq3_nonneg _)))

theorem rect (hp : Regulated P) (he : 0 < ε) (hb : |b| < P.m/2)
    (y : Space) (hz : z ∈ rotRect 1) (t : ℝ) :
    Charge P ε (1+|t|) (bill P ε b y) (mk (z*t+b) y) := by
  constructor
  · intro f
    rw [pole_eq]
    exact inner_nz hz he (room hp hb y f) _
  · refine (linear_inner hz t b y).trans ?_
    have h₁ : 4+|b|+‖y‖ ≤ bill P ε b y :=
      le_add_of_nonneg_right (nonnegative _ he _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
    linarith [abs_nonneg t,mul_nonneg (abs_nonneg b) (abs_nonneg t),
      mul_nonneg (norm_nonneg y) (abs_nonneg t)]
  intro f
  rw [pole_eq,inv_pow]
  apply inverse_rule (by positivity)
  refine (time_bound hz he (room hp hb y f) t).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold bill
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact Finset.single_le_sum
    (f:=fun i => innerCost (sq3 y + P.mass i ^ 2) b ε)
    (fun _ _ => (innerCost_pos (add_nonneg (sq3_nonneg _) (sq_nonneg _)) he).le) (Finset.mem_univ f)

def expense (P : Params) (ε b : ℝ) (u y : Space) :=
  max (bill P ε b (u+y)) (bill P ε 0 u)

theorem together (hp : Regulated P) (he : 0 < ε) (hb : |b| < P.m/2)
    (u y : Space) (hz : z ∈ rotRect 1) (t : ℝ) :
    let K := expense P ε b u y
    let v := mk (z*t+(0:ℝ)) u
    Charge P ε (1+|t|) K (v+mk b y) ∧ Charge P ε (1+|t|) K v := by
  have h0 : |(0:ℝ)| < P.m/2 := by simpa using half_pos hp.hm
  dsimp only
  conv_lhs => rw [mk_add,ofReal_zero,add_zero]
  exact ⟨(rect hp he hb (u+y) hz t).mono (le_max_left _ _) (by positivity),
    (rect hp he h0 u hz t).mono (le_max_right _ _) (by positivity)⟩
end
end QED.ChainPilot.Marked.Coil.Tube
end
