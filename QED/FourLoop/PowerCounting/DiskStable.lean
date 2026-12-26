/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskReach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One contour stays admissible in a real neighborhood of all external data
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

def clearance (a : Row L) (q : Vec) (θ : Shift L) (m : ℝ) (v : Spaces L) :=
  sq3 (reading a v + Fin.tail q) + m^2 - offset a q θ v ^ 2

theorem clearance_eq (a : Row L) (q : Vec) (θ : Shift L) (m : ℝ) (v : Spaces L) :
    clearance a q θ m v = (denC m 0 (lc a q (move θ 0 0 v))).re := by
  simp only [clearance,move_line,zero_mul,zero_add,denC_mk,ofReal_zero,sub_zero,
    ← ofReal_pow,← ofReal_neg,← ofReal_add,ofReal_re]
  ring

theorem room_le (hδ : 0 < δ) (hd : ‖d‖ ≤ room δ m q) : 32*‖d‖*growth m q ≤ δ/36 := by
  have hi := growth_pos m q
  have ht : ‖d‖ * (64 * (18/δ) * growth m q) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hd).2
  field_simp at ht
  linarith

theorem Gap.stable (h : Gap a q θ m δ) (hd : ‖cv y-cv q‖ ≤ room δ m q) :
    Gap a y θ m (δ/2) := by
  have hδ := h.positive
  refine ⟨half_pos hδ,(half_lt_self hδ).le.trans h.small,fun v => ?_⟩
  let w := lc a q (move θ 0 0 v)
  let D := cv y - cv q
  have hw : 1 + ‖w‖ ≤ growth m q * (1+‖pack 0 (reading a v)‖) := by
    simpa only [w,growth,move_line,zero_mul,zero_add,ofReal_zero,mul_zero] using
      linear_outer (h.strict le_rfl v).le 0
  have ht : 1 + ‖pack 0 (reading a v)‖ ≤ 3 * (1+‖reading a v‖^2) := by
    nlinarith [pack_upper 0 (reading a v),norm_nonneg (pack 0 (reading a v))]
  have hv : ‖denC m 0 (w+D) - denC m 0 w‖ ≤ δ/2 * (1+‖reading a v‖^2) := by
    calc
      _ ≤ 32*‖D‖*(1+‖w‖) := perturb (le_min_iff.mp hd).1 _ _ _
      _ ≤ (32*‖D‖*growth m q)*(1+‖pack 0 (reading a v)‖) := by
        rw [mul_assoc (32*‖D‖)]
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (δ/36) * (3*(1+‖reading a v‖^2)) :=
        mul_le_mul (room_le hδ hd) ht (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hδ.le (sq_nonneg ‖reading a v‖)]
  have hb : clearance a q θ m v - clearance a y θ m v ≤ δ/2 * (1+‖reading a v‖^2) := by
    rw [clearance_eq,clearance_eq,lc_shift a _ q y,← sub_re]
    exact (Complex.re_le_norm _).trans ((norm_sub_rev ..).le.trans hv)
  change _ ≤ clearance a y θ m v
  have hx : δ*(1+‖reading a v‖^2) ≤ clearance a q θ m v := h.margin v
  linarith

end
end QED.PowerCounting
end
