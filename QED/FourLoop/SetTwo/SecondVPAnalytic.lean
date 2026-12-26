/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPPanel
public import QED.FourLoop.SetTwo.TubeHolomorphic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Analyticity through the inner contours, including zero prescription
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}

variable {z : ℂ}

theorem analytic (hp : Regulated P) (D : Ct) (A : Piece) (a : Duo)
    (he : 0 ≤ e) (u : Space) :
    AnalyticOnNhd ℂ (fun z => value P D e A (mk z u) a) (strip (threshold P)) := by
  have hU := open_strip (threshold P)
  have hh : AnalyticOnNhd ℂ (fun z => ∫ w, entry P D A a e (mk z u) w)
      (strip (threshold P)) := by
    refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated hU
      (fun z hz => (sections (safe_at hp he hz u) D A a).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_) ?_
    · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
      exact ((diff_leg (mk_diff u z) (safe_at hp he hz u) D a A
        (differentiableAt_const (zero _ w)) (w:=w) rfl).const_mul I).differentiableWithinAt
    intro z hz
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    obtain ⟨B,hB,hb⟩ := common hp D A a u (V:=r+‖z‖) (by positivity)
    refine ⟨r,hr,B,hB,fun z' h => ae_of_all _ ?_⟩
    have hh := hs h
    rw [Metric.mem_ball,dist_eq_norm_sub] at h
    exact hb e he _ hh ((norm_le_norm_sub_add z' z).trans (add_le_add_left h.le _))
  exact fun z hz => analyticAt_const.mul (hh z hz)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
