/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeSmooth
public import QED.DimReg.LPLiftAnalytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The deformed one-loop bubble is holomorphic on the energy strip
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

theorem analytic (hp : Regulated P) (he : 0 ≤ ε) (y : Space) (a : Duo) :
    AnalyticOnNhd ℂ (totalAt P ε y a) (strip P.m) := by
  have hU := open_strip P.m
  have hh : AnalyticOnNhd ℂ (fun z => ∫ x, data P ε y a z x) (strip P.m) := by
    refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated hU
      (fun z hz => (sections hp he y a hz).aestronglyMeasurable) (ae_of_all _ fun x => ?_) ?_
    · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
      exact (differential (mk_diff y z) (differentiableAt_const (turn 0 x))
        (shifted hp he x hz y) (origin hp he x) a).differentiableWithinAt
    intro z hz
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    refine ⟨r,hr,_,major_int P (r+‖z‖) y a,fun z' h => ae_of_all _ ?_⟩
    rw [Metric.mem_ball,dist_eq_norm_sub] at h
    exact dominates hp he y a (hs (by rwa [Metric.mem_ball,dist_eq_norm_sub]))
      ((norm_le_norm_sub_add z' z).trans (add_le_add_left h.le _))
  exact fun z hz => analyticAt_const.mul (hh z hz)

theorem zero_limit (hp : Regulated P) (y : Space) (a : Duo) (hz : z ∈ strip P.m) :
    Tendsto (fun ε => totalAt P ε y a z) (𝓝[>] 0) (𝓝 (totalAt P 0 y a z)) := by
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (major P ‖z‖ y a) ?_ ?_ (major_int ..) ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    exact (sections hp h.le y a hz).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    exact ae_of_all _ (dominates hp h.le y a hz le_rfl)
  exact ae_of_all _ fun x => (eta_cont (shifted hp le_rfl x hz y) (origin hp le_rfl x) a).tendsto.mono_left
    nhdsWithin_le_nhds
end
end QED.ChainPilot.Marked.Coil.Tube
end
