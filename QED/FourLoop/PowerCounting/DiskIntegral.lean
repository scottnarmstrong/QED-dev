/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendMatrix
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating a uniformly dominated family on a complex disk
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
variable {r : ℝ} {z : ℂ}

def Controlled (G : ℂ → Loops L → ℂ) :=
  ∃ g : Loops L → ℝ, Integrable g ∧ ∀ᶠ z in 𝓝 (0:ℂ),
    Continuous (G z) ∧ ∀ x, DifferentiableAt ℂ (fun w => G w x) z ∧ ‖G z x‖ ≤ g x

def diskDeriv (G : ℂ → Loops L → ℂ) (z : ℂ) (x : Loops L) :=
  deriv (fun w => G w x) z

namespace Controlled

variable {G : ℂ → Loops L → ℂ} {g : Loops L → ℝ}

theorem derivative_measurable (hc : ∀ᶠ w in 𝓝 z, Continuous (G w))
    (hd : ∀ x, DifferentiableAt ℂ (fun w => G w x) z) :
    AEStronglyMeasurable (diskDeriv G z) := by
  let F (w : ℂ) : Loops L → ℂ := if Continuous (G w) then G w else 0
  have hf (w : ℂ) : Continuous (F w) := by unfold F; split <;> first | assumption | exact continuous_zero
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
    (f:=fun w x => slope (fun u => F u x) z w) ?_ (ae_of_all _ ?_)
  · intro w
    simp only [slope_def_field]
    exact ((hf w).sub (hf z)).div_const _ |>.aestronglyMeasurable
  · intro x
    apply Tendsto.congr' _ (hasDerivAt_iff_tendsto_slope.mp (hd x).hasDerivAt)
    filter_upwards [hc.filter_mono (nhdsWithin_le_nhds (s:={z}ᶜ))] with w hw
    simp only [F,ite_eq_left hw,ite_eq_left hc.self_of_nhds,slope_def_field]

theorem interior (hg : Integrable g)
    (hu : ∀ z ∈ ball (0:ℂ) r, Continuous (G z) ∧
      ∀ x, DifferentiableAt ℂ (fun w => G w x) z ∧ ‖G z x‖ ≤ g x)
    (hz : z ∈ ball (0:ℂ) r) :
    Integrable (diskDeriv G z) ∧ HasDerivAt (fun w => ∫ x, G w x)
      (∫ x, diskDeriv G z x) z := by
  have hc : ∀ᶠ w in 𝓝 z, Continuous (G w) :=
    (isOpen_ball.eventually_mem hz).mono (fun w hw => (hu w hw).1)
  let δ := (r - dist z 0) / 3
  have ht := mem_ball.mp hz
  have hδ : 0 < δ := by unfold δ; linarith
  have incl (w) (hw : w ∈ ball z δ) : closedBall w δ ⊆ ball (0:ℂ) r := by
    apply closedBall_subset_ball'
    have hh := mem_ball.mp hw
    unfold δ at *
    linarith [dist_triangle w z 0]
  have inside (w) (hw : w ∈ ball z δ) : w ∈ ball (0:ℂ) r :=
    incl w hw (mem_closedBall_self hδ.le)
  have hi : Integrable (G z) := hg.mono' (hu z hz).1.aestronglyMeasurable
    (ae_of_all _ (fun x => ((hu z hz).2 x).2))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=G) (F':=diskDeriv G)
    (ball_mem_nhds z hδ) (hc.mono fun w hw => hw.aestronglyMeasurable) hi
    (derivative_measurable hc (fun x => ((hu z hz).2 x).1)) (ae_of_all _ ?_)
    (hg.div_const δ) (ae_of_all _ ?_)
  · intro x w hw
    have hd : DifferentiableOn ℂ (fun u => G u x) (ball (0:ℂ) r) :=
      fun u hu' => ((hu u hu').2 x).1.differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (hd.diffContOnCl_ball (incl w hw))
      (fun v hv => ((hu v (incl w hw (sphere_subset_closedBall hv))).2 x).2)
  · intro x w hw
    exact ((hu w (inside w hw)).2 x).1.hasDerivAt

theorem analytic (h : Controlled G) :
    AnalyticAt ℂ (fun w => ∫ x, G w x) 0 ∧ Integrable (diskDeriv G 0) ∧
      HasDerivAt (fun w => ∫ x, G w x) (∫ x, diskDeriv G 0 x) 0 := by
  obtain ⟨g,hg,hu⟩ := h
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hu
  exact ⟨DifferentiableOn.analyticAt (fun z hz =>
    (interior hg hb hz).2.differentiableAt.differentiableWithinAt) (ball_mem_nhds _ hr),
      interior hg hb (mem_ball_self hr)⟩

end Controlled

end
end QED.PowerCounting
end
