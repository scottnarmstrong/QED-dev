/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for a line and all its regulator masses on nearby planes
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}

variable {a : Row L} {q : Vec} {m : ℝ}

def Lower (U : Mat) (a : Row L) (q : Vec) (m K : ℝ) :=
  ∀ x : Loops L, (nu (reading a x))^2 ≤ K * ‖denC m 0 (point U q (reading a x))‖

theorem move_point (U V : Mat) (q r : Vec) :
    point V q r = point U q r + (V-U) *ᵥ cv r := by
  unfold point
  rw [Matrix.sub_mulVec]
  abel

theorem point_near (h : ‖V-U‖ ≤ margin K (growthAt U q)) (r : Vec) :
    ‖(V-U) *ᵥ cv r‖ ≤ margin K (growthAt U q) * nu r := by
  have hn := one_le_nu r
  exact (applied (V-U) r).trans (mul_le_mul_of_nonneg_right h (by linarith))

theorem growth_near (h : ‖V-U‖ ≤ margin K (growthAt U q)) (r : Vec) :
    1 + ‖point V q r‖ ≤ (growthAt U q + 1) * nu r := by
  rw [move_point U V,add_mul,one_mul]
  have hm : ‖(V-U) *ᵥ cv r‖ ≤ nu r := (point_near h r).trans
    (mul_le_of_le_one_left (le_trans zero_le_one (one_le_nu r)) (min_le_left _ _))
  linarith only [point_le U q r,hm,norm_add_le (point U q r) ((V-U) *ᵥ cv r)]

theorem Lower.near (hl : Lower U a q m K) (hk : 0 < K)
    (h : ‖V-U‖ ≤ margin K (growthAt U q)) : Lower V a q m (2*K) := by
  intro x
  rw [move_point U V]
  exact relative hk (growth_pos _ _) (one_le_nu _) (point_near h _) (point_le _ _ _) (hl x)

theorem Lower.ne (hl : Lower U a q m K) (x : Loops L) :
    denC m 0 (point U q (reading a x)) ≠ 0 := by
  intro h
  have hh := hl x
  rw [h,norm_zero,mul_zero] at hh
  exact (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_nu _))).not_ge hh

theorem near_price {N : CVec → ℂ} {k : ℕ} {c : ℝ} {l : List ℝ}
    (hc : 0 ≤ c) (hN : ∀ w, ‖N w‖ ≤ c * (1 + ‖w‖)^k)
    (hk : k ≤ 2*l.length) (hl : ∀ m ∈ l, Lower U a q m K)
    (hK : 0 < K) (h : ‖V-U‖ ≤ margin K (growthAt U q)) (x : Loops L) :
    let w := point V q (reading a x)
    ‖N w * dProdC 0 l w‖ ≤ prices c (growthAt U q + 1) k l (fun _ => 2*K) *
      (nu (reading a x) ^ (2*l.length-k))⁻¹ :=
  price_bound hc hN hk _ _ (lt_of_lt_of_le one_pos (one_le_nu _))
    (growth_near h _) (fun m => by positivity) (fun m hm => (hl m hm).near hK h x)

theorem nearby (U : Mat) (q : Vec) (hK : 0 < K) :
    ∀ᶠ V in 𝓝 U, ‖V - U‖ ≤ margin K (growthAt U q) :=
  by
    filter_upwards [Metric.ball_mem_nhds U (margin_pos hK (growth_pos U q))] with V h
    rw [mem_ball,dist_eq_norm] at h
    exact h.le

end
end QED.PowerCounting.Plane
end
