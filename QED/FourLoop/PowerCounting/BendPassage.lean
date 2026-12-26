/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendDeform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominated convergence on the translated contour, including the Jacobian
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

abbrev Family (L : ℕ) := ℝ → Loops L → ℂ

/-- The real density f is used only for positive prescription. The deformed
density G is controlled down to and including prescription zero. -/
structure Passage (f G : Family L) : Prop where
  bounded : ∃ g : Loops L → ℝ, Integrable g ∧ ∀ ε, 0 ≤ ε → ∀ x, ‖G ε x‖ ≤ g x
  continuous : ∀ ε, 0 ≤ ε → Continuous (G ε)
  approaches : ∀ x, Tendsto (fun ε => G ε x) (𝓝[>] 0) (𝓝 (G 0 x))
  real : ∀ ε, 0 < ε → jointEnergyFirstIntegrable L (f ε) ∧
    jointEnergyFirstIntegral L (f ε) = zeta^L * ∫ x, G ε x

def integralAtZero (G : Family L) := zeta^L * ∫ x, G 0 x

namespace Passage
variable {f G u H : Family L}

theorem integrable (h : Passage f G) {ε : ℝ} (hε : 0 ≤ ε) : Integrable (G ε) := by
  obtain ⟨g,hg,hm⟩ := h.bounded
  exact hg.mono' (h.continuous ε hε).aestronglyMeasurable (ae_of_all _ (hm ε hε))

theorem limit (h : Passage f G) :
    Tendsto (fun ε => jointEnergyFirstIntegral L (f ε)) (𝓝[>] 0) (𝓝 (integralAtZero G)) := by
  obtain ⟨g,hg,hm⟩ := h.bounded
  have hh : Tendsto (fun ε => ∫ x, G ε x) (𝓝[>] 0) (𝓝 (∫ x, G 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg (ae_of_all _ h.approaches)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (h.continuous ε hε.le).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ae_of_all _ (hm ε hε.le)
  refine (hh.const_mul (zeta^L)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (h.real ε hε).2.symm

theorem congr (h : Passage f G) (hu : ∀ ε, 0 < ε → ∀ x, u ε x = f ε x)
    (hH : ∀ ε, 0 ≤ ε → ∀ x, H ε x = G ε x) : Passage u H := by
  obtain ⟨g,hg,hm⟩ := h.bounded
  refine ⟨⟨g,hg,fun ε hε x => by rw [hH _ hε]; exact hm _ hε _⟩,?_,?_,?_⟩
  · intro ε hε
    rw [funext (hH _ hε)]
    exact h.continuous _ hε
  · intro x
    rw [hH _ le_rfl]
    refine (h.approaches x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hH ε hε.le x).symm
  · intro ε hε
    rw [funext (hu _ hε),funext (hH _ hε.le)]
    exact h.real _ hε

theorem zero : Passage (L:=L) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨0,integrable_zero _ _ _,by simp⟩,fun _ _ => continuous_const,
    fun _ => tendsto_const_nhds,fun _ _ => ⟨(Rotates.zero 1).regular,?_⟩⟩
  simp [jointEnergyFirstIntegral]

end Passage

end
end QED.PowerCounting
end
