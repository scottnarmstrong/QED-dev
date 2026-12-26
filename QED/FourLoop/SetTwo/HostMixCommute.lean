/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixSimple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Commuting an analytic reading with a signed integral of masses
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

theorem Family.converges (h : Family P B F) (hw : Integrable w ν) (hu : Measurable u) :
    Converges P ((∫ t, ‖w t‖ ∂ν)*B) atTop
      (fun n => integral ν w (hu.stronglyMeasurable.approx n) F) (integral ν w u F) := by
  let q := hu.stronglyMeasurable.approx
  refine ⟨h.test hw hu,.of_forall fun n => h.test hw (q n).measurable,fun z hz => ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun t => ‖w t‖ * (B*(1+‖z‖)))
    (fun n => h.section_meas hw (q n).measurable hz) (hw.norm.mul_const _)
    (fun n => .of_forall fun t => h.estimate w (q n) t hz) ?_
  exact .of_forall fun t => tendsto_const_nhds.smul
    (((h.varies z hz).tendsto _).comp (hu.stronglyMeasurable.tendsto_approx t))

theorem Family.commute (h : Family P B F) (hg : Resolvent.Rule P G)
    (hw : Integrable w ν) (hu : Measurable u) :
    G (integral ν w u F) = ∫ t, w t * G (F (u t)) ∂ν := by
  let q := hu.stronglyMeasurable.approx
  refine tendsto_nhds_unique (hg.closed (h.converges hw hu) (h.holomorphic hw hu)
    (fun n => h.holomorphic hw (q n).measurable)) ?_
  simp_rw [h.step hg hw]
  obtain ⟨C,hC⟩ := h.bounded hg
  have hc := h.continuous hg
  refine tendsto_integral_of_dominated_convergence (fun t => ‖w t‖ * C)
    (fun n => hw.aestronglyMeasurable.mul
      (hc.measurable.comp (q n).measurable).aestronglyMeasurable) (hw.norm.mul_const _)
    (fun n => .of_forall fun t => ?_) ?_
  · simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  exact .of_forall fun t => tendsto_const_nhds.mul
    ((hc.tendsto _).comp (hu.stronglyMeasurable.tendsto_approx t))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
