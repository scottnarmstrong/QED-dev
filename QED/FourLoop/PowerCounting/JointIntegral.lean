/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the integral in all complex parameters at once
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
variable {G : Z → Loops L → ℂ} {z : Z}

def Domination (G : Z → Loops L → ℂ) :=
  ∃ g : Loops L → ℝ, Integrable g ∧ ∀ᶠ z in 𝓝 (0:Z),
    Continuous (G z) ∧ ∀ x, DifferentiableAt ℂ (fun w => G w x) z ∧ ‖G z x‖ ≤ g x

theorem Domination.hasFDeriv (h : Domination G) :
    HasFDerivAt (fun w => ∫ x, G w x) (∫ x, jac G 0 x) 0 := by
  obtain ⟨g,hg,hu⟩ := h
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hu
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have incl (w : Z) (hw : w ∈ ball 0 δ) : ball w δ ⊆ ball 0 r := by
    apply ball_subset_ball'
    have hh := mem_ball.mp hw
    unfold δ at *
    linarith
  have inside (w) (hw : w ∈ ball 0 δ) : w ∈ ball (0:Z) r := incl w hw (mem_ball_self hδ)
  have hi : Integrable (G 0) := hg.mono' hu.self_of_nhds.1.aestronglyMeasurable
    (ae_of_all _ (fun x => (hu.self_of_nhds.2 x).2))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=G) (F':=jac G)
    (ball_mem_nhds _ hδ) (hu.mono fun _ h => h.1.aestronglyMeasurable) hi
    (jac_measurable (hu.mono fun _ h => h.1) fun x => (hu.self_of_nhds.2 x).1) (ae_of_all _ ?_)
    ((hg.add hg).div_const δ) (ae_of_all _ ?_)
  · intro x w hw
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball (f:=fun v => G v x) ?_ ?_ hδ
    · exact fun v hv => ((hb v (incl w hw hv)).2 x).1.differentiableWithinAt
    · intro v hv
      rw [mem_closedBall,dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (add_le_add ((hb v (incl w hw hv)).2 x).2
        ((hb w (inside w hw)).2 x).2)
  · exact fun x w hw => ((hb w (inside w hw)).2 x).1.hasFDerivAt

end
end QED.PowerCounting.Joint
end
