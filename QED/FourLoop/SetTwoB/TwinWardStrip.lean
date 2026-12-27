/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardSafe
public import QED.FourLoop.SetTwo.TubeHolomorphic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integrate on any small parallel shift of the energy contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip transverse along margin)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

/-- A polynomial decay bound uniform on the horizontal translations
of the tilted contour. -/
structure Translates (r B : ℝ) (F : CVec → ℂ) : Prop where
  nonneg : 0 ≤ B
  smooth : ∀ b : ℝ, |b| < r/2 → ∀ x, DifferentiableAt ℂ F (turn b x)
  bound : ∀ b : ℝ, |b| < r/2 → ∀ x, ‖F (turn b x)‖ ≤ B * jb 5 x

theorem Translates.int (h : Translates r B F) (hb : |b| < r/2) :
    Integrable (fun x => F (turn b x)) := by
  have hc : Continuous (fun x => F (turn b x)) := continuous_iff_continuousAt.2
    fun x => (h.smooth b hb x).continuousAt.comp (Tube.turn_cont b).continuousAt
  exact ((integrable_jb le_rfl).const_mul B).mono' hc.aestronglyMeasurable
    (ae_of_all _ (h.bound b hb))

def atShift (F : CVec → ℂ) (z : ℂ) (x : Vec) := F (turn 0 x + mk z 0)
def test (F : CVec → ℂ) (z : ℂ) := ∫ x, atShift F z x

theorem shift_eq (F : CVec → ℂ) (z : ℂ) :
    test F z = ∫ x, F (turn (transverse z) x) := by
  simp only [test,atShift,Tube.turn_add]
  exact integral_add_right_eq_self (fun x => F (turn (transverse z) x)) (pack (along z) 0)

theorem Translates.bound_shift (h : Translates r B F) (hz : z ∈ strip r)
    {R : ℝ} (hR : ‖z‖ ≤ R) (x : Vec) :
    ‖atShift F z x‖ ≤ (B*(1+2*R)^5)*jb 5 x := by
  rw [atShift,Tube.turn_add]
  refine (h.bound _ hz _).trans ?_
  have hB := h.nonneg
  have hv : ‖pack (along z) 0‖ ≤ 2*R := by
    refine (norm_cons_le _ _).trans ?_
    rw [norm_zero,add_zero,Tube.along,abs_mul,abs_two]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hR) zero_le_two
  have hx := pow_le_pow_left₀ (by positivity) (Tube.compare (x:=x) hv).2 5
  rw [mul_pow] at hx
  unfold jb
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hx

theorem analytic (h : Translates r B F) :
    AnalyticOnNhd ℂ (test F) (strip r) := by
  have ho := Tube.open_strip r
  have hd (x : Vec) (z : ℂ) (hz : z ∈ strip r) :
      DifferentiableAt ℂ F (turn 0 x + mk z 0) := by
    rw [Tube.turn_add]
    exact h.smooth _ hz _
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated
    (f := atShift F) ho ?_ (ae_of_all _ fun x => ?_) ?_
  · intro z hz
    have hs : Continuous (atShift F z) := continuous_iff_continuousAt.2
      fun x => (hd x z hz).continuousAt.comp (f := fun x => turn 0 x + mk z 0)
        ((Tube.turn_cont 0).add continuous_const).continuousAt
    exact hs.aestronglyMeasurable
  · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    exact ((hd x z hz).comp z ((Tube.mk_diff 0 z).const_add (turn 0 x))).differentiableWithinAt
  intro z hz
  obtain ⟨d,hp,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine ⟨d,hp,_,(integrable_jb le_rfl).const_mul (B*(1+2*(d+‖z‖))^5),fun w hw => ?_⟩
  refine ae_of_all _ (h.bound_shift (hs hw) ?_)
  rw [Metric.mem_ball,dist_eq_norm_sub] at hw
  exact (norm_le_norm_sub_add w z).trans (add_le_add_left hw.le _)
end
end QED.ChainPilot.Twin.Ward
end
