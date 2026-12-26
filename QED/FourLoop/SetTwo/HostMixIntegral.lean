/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Analytic superposition with an integrable signed weight
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}

def integral (ν : Measure Ω) (w u : Ω → ℝ) (F : ℝ → ℂ → ℂ) (z : ℂ) :=
  ∫ t, w t • F (u t) z ∂ν

theorem Family.section_meas (h : Family P B F) (hw : Integrable w ν) (hu : Measurable u)
    {z : ℂ} (hz : z ∈ zone P) :
    AEStronglyMeasurable (fun t => w t • F (u t) z) ν :=
  hw.aestronglyMeasurable.smul (((h.varies z hz).measurable.comp hu).aestronglyMeasurable)

omit [MeasurableSpace Ω] in
theorem Family.estimate (h : Family P B F) (w u : Ω → ℝ) (t : Ω) {z : ℂ} (hz : z ∈ zone P) :
    ‖w t • F (u t) z‖ ≤ ‖w t‖ * (B*(1+‖z‖)) := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((h.small _).bound z hz) (norm_nonneg _)

theorem Family.holomorphic (h : Family P B F) (hw : Integrable w ν) (hu : Measurable u) :
    AnalyticOnNhd ℂ (integral ν w u F) (zone P) := by
  have hop : IsOpen (zone P) := Dispersion.Continuation.opened _
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated hop
    (fun z hz => h.section_meas hw hu hz) ?_ ?_
  · refine .of_forall fun t z hz => ?_
    simp only [Complex.real_smul]
    exact analyticAt_const.mul (h.analytic _ _ hz)
  intro z hz
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hz)
  refine ⟨r,hr,_,hw.norm.mul_const (B*(1+(r+‖z‖))),fun y hy => .of_forall fun t => ?_⟩
  have hl := Metric.mem_ball.mp hy
  have hn : ‖y‖ ≤ r + ‖z‖ := by rw [dist_eq_norm] at hl; linarith [norm_sub_norm_le y z]
  exact (h.estimate w u t (he hy)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith) (h.small 0).positive) (norm_nonneg _))

theorem Family.test (h : Family P B F) (hw : Integrable w ν) (hu : Measurable u) :
    Test P ((∫ t, ‖w t‖ ∂ν)*B) (integral ν w u F) := by
  refine ⟨mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (h.small 0).positive,
    (h.holomorphic hw hu).continuousOn,fun z hz => ?_⟩
  unfold integral
  have hh := norm_integral_le_of_norm_le (hw.norm.mul_const (B*(1+‖z‖)))
    (.of_forall fun t => h.estimate w u t hz)
  rw [integral_mul_const,← mul_assoc] at hh
  exact hh
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
