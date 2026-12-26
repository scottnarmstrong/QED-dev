/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeDecay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An open connected strip containing the real test energies and the host contours
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

def transverse (z : ℂ) := z.re - 2*z.im
def along (z : ℂ) := 2*z.im
def strip (m : ℝ) := {z : ℂ | |transverse z| < m/2}

theorem split (z : ℂ) : z = zeta*along z + transverse z := by
  apply Complex.ext <;> simp [zeta,along,transverse]

theorem in_strip {s t : ℝ} (hs : |s| < m/2) : zeta*t + s ∈ strip m := by
  have h : transverse (zeta*t+s) = s := by simp [transverse,zeta]
  exact show |transverse _| < _ by rw [h]; exact hs

theorem on_real {s : ℝ} (hs : |s| < m/2) : (s:ℂ) ∈ strip m := by
  simpa only [ofReal_zero,mul_zero,zero_add] using in_strip (t:=0) hs

theorem open_strip (m : ℝ) : IsOpen (strip m) := by
  unfold strip transverse
  exact isOpen_lt (by fun_prop) continuous_const

theorem convex_strip (m : ℝ) : Convex ℝ (strip m) := by
  rintro z hz w hw a b ha hb hab
  change |transverse z| < m/2 at hz
  change |transverse w| < m/2 at hw
  change |transverse _| < m/2
  have he : transverse (a • z + b • w) = a * transverse z + b * transverse w := by
    simp only [transverse,add_re,add_im,smul_re,smul_im,smul_eq_mul]
    ring
  rw [he]
  rw [abs_lt]
  exact convex_Ioo (-(m/2)) (m/2) (abs_lt.mp hz) (abs_lt.mp hw) ha hb hab

def turn (b : ℝ) (x : Vec) := mk (zeta * x 0 + b) (Fin.tail x)

theorem turn_add (z : ℂ) (y : Space) (x : Vec) :
    turn 0 x + mk z y = turn (transverse z) (x + pack (along z) y) := by
  have ht : Fin.tail (x + pack (along z) y) = Fin.tail x + y := by
    funext i
    simp [Fin.tail,pack]
  rw [turn,turn,ht,mk_add,Pi.add_apply,pack,Fin.cons_zero,ofReal_add,mul_add,add_assoc]
  simp only [ofReal_zero,zero_add,add_assoc]
  rw [← split z]

def margin (m : ℝ) := min 1 (m^2/2)

theorem margin_pos (hm : 0 < m) : 0 < margin m := lt_min one_pos (by positivity)

theorem inner_band {b : ℝ} (hb : |b| < m/2) (y : Space) :
    margin m * (1+‖y‖^2) ≤ sq3 (y+0) + m^2 - b^2 := by
  have h := pow_lt_pow_left₀ hb (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h
  rw [add_zero,mul_add,mul_one]
  linarith only [h,show margin m ≤ m^2/2 from min_le_right _ _,sq_nonneg m,
    norm_sq_le_sq3 y,
    mul_le_mul_of_nonneg_right (show margin m ≤ 1 from min_le_left _ _) (sq_nonneg ‖y‖)]
end
end QED.ChainPilot.Marked.Coil.Tube
end
