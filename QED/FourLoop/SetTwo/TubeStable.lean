/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeStrip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Translation bounds on the rotated four-dimensional variable
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

variable {R : ℝ} {x y : Vec} {b : ℝ}

def cost (m R : ℝ) := (7+|m|)*(1+R) + 18 / margin m * (1+R)^2

theorem pos (hm : 0 < m) (hR : 0 ≤ R) : 0 ≤ cost m R := by
  have hd := margin_pos hm
  unfold cost; positivity

theorem compare (hR : ‖y‖ ≤ R) :
    1+‖x+y‖ ≤ (1+R)*(1+‖x‖) ∧ 1+‖x‖ ≤ (1+R)*(1+‖x+y‖) := by
  have ha := (norm_nonneg y).trans hR
  constructor
  · linarith [norm_add_le x y, mul_nonneg ha (norm_nonneg x)]
  · have hi := norm_sub_le (x+y) y
    rw [add_sub_cancel_right] at hi
    linarith [mul_nonneg ha (norm_nonneg (x+y))]

theorem size (hm : 0 < m) (hb : |b| < m/2) (x : Vec) :
    1+‖turn b x‖ ≤ (7+|m|)*(1+‖x‖) := by
  have hd := margin_pos hm
  have h : b^2 ≤ sq3 (Fin.tail x + 0) + m^2 := by
    linarith only [inner_band hb (Fin.tail x),
      show 0 < margin m * (1+‖Fin.tail x‖^2) by positivity]
  simpa [turn,pack] using linear_outer h (x 0)

theorem denominator (hm : 0 < m) (hb : |b| < m/2) (x : Vec) (he : 0 ≤ ε)
    {M : ℝ} (hM : m ≤ M) :
    (1+‖x‖)^2 ≤ 18 / margin m * ‖denC M ε (turn b x)‖ := by
  simpa [turn,pack] using space_bound (margin_pos hm) (min_le_left _ _)
    (inner_band hb (Fin.tail x)) he (pow_le_pow_left₀ hm.le hM 2) (x 0)

theorem nonzero (hm : 0 < m) (hb : |b| < m/2) (x : Vec) (he : 0 ≤ ε)
    {M : ℝ} (hM : m ≤ M) :
    denC M ε (turn b x) ≠ 0 := by
  intro hu
  have hh := denominator hm hb x he hM
  rw [hu,norm_zero,mul_zero] at hh
  exact not_lt_of_ge hh (by positivity)

theorem shift_cost (hp : Regulated P) (he : 0 ≤ ε) (hb : |b| < P.m/2) (hR : ‖y‖ ≤ R)
    (x : Vec) :
    Charge P ε (1+‖x‖) (cost P.m R) (turn b (x+y)) := by
  have hr := (norm_nonneg _).trans hR
  have hd := margin_pos hp.hm
  have h₁ := compare (x:=x) hR
  constructor
  · exact fun f => nonzero hp.hm hb _ he (mass_min hp f)
  · refine (size hp.hm hb _).trans ?_
    unfold cost
    conv_rhs => rw [add_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁.1 (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · intro f
    rw [inv_pow]
    apply inverse_rule (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h₁.2 2).trans ?_
    rw [mul_pow]
    have h := denominator hp.hm hb (x+y) he (mass_min hp f)
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg (1+R))).trans ?_
    rw [← mul_assoc,mul_comm ((1+R)^2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
end
end QED.ChainPilot.Marked.Coil.Tube
end
