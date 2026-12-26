/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common majorant for compact families of external energies
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

variable {R : ℝ}

def data (P : Params) (ε : ℝ) (y : Space) (a : Duo) (z : ℂ) (x : Vec) :=
  vpC {P with ε} (mk z y) (turn 0 x) a.1 a.2

def totalAt (P : Params) (ε : ℝ) (y : Space) (a : Duo) (z : ℂ) :=
  zeta * ∫ x, data P ε y a z x

def factor (P : Params) (R : ℝ) (y : Space) (a : Duo) :=
  total P (cost P.m (2 * R + ‖y‖)) a

def major (P : Params) (R : ℝ) (y : Space) (a : Duo) (x : Vec) :=
  factor P R y a * jb 5 x

theorem major_int (P : Params) (R : ℝ) (y : Space) (a : Duo) :
    Integrable (major P R y a) :=
  (integrable_jb le_rfl).const_mul _

theorem origin (hp : Regulated P) (he : 0 ≤ ε) (x : Vec) : Safe P ε (turn 0 x) :=
  fun f => nonzero hp.hm (by rw [abs_zero]; exact half_pos hp.hm) _ he (mass_min hp f)

theorem shifted (hp : Regulated P) (he : 0 ≤ ε) (x : Vec) (hz : z ∈ strip P.m) (y : Space) :
    Safe P ε (turn 0 x + mk z y) := by
  rw [turn_add]
  exact fun f => nonzero hp.hm hz _ he (mass_min hp f)

theorem dominates (hp : Regulated P) (he : 0 ≤ ε) (y : Space) (a : Duo)
    (hz : z ∈ strip P.m) (hR : ‖z‖ ≤ R) (x : Vec) :
    ‖data P ε y a z x‖ ≤ major P R y a x := by
  have hr := (norm_nonneg _).trans hR
  have hv : ‖pack (along z) y‖ ≤ 2 * R + ‖y‖ := by
    refine (norm_cons_le _ _).trans (add_le_add_left ?_ _)
    rw [along,abs_mul,abs_two]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hR) zero_le_two
  have h₁ : Charge P ε (1+‖x‖) (cost P.m (2 * R + ‖y‖)) (turn 0 x + mk z y) := by
    rw [turn_add]
    exact shift_cost hp he hz hv x
  have h₂ : Charge P ε (1+‖x‖) (cost P.m (2 * R + ‖y‖)) (turn 0 x) := by
    have h := shift_cost hp he (b:=0) (by rw [abs_zero]; exact half_pos hp.hm)
      (y:=0) (R:=2 * R + ‖y‖) (by rw [norm_zero]; positivity) x
    rwa [add_zero] at h
  exact decay hp a (pos hp.hm (by positivity)) (le_add_of_nonneg_right (norm_nonneg _)) _ _ h₁ h₂
end
end QED.ChainPilot.Marked.Coil.Tube
end
