/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two applications of Cauchy's bound on concentric disks
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

def Covered (r B : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  ∀ w ∈ closedBall z r, AnalyticAt ℂ f w ∧ ‖f w‖ ≤ B

theorem Covered.slope (hr : 0 < r) (h : Covered r B f z) :
    ‖deriv f z‖ ≤ B/r := by
  have hd : DifferentiableOn ℂ f (closedBall z r) :=
    fun w hw => (h w hw).1.differentiableAt.differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (Subset.refl _)) fun w hw => (h w (sphere_subset_closedBall hw)).2

theorem Covered.inner (hr : 0 < r) (h : Covered (2*r) B f z) :
    Covered r (B/r) (deriv f) z := by
  intro w hw
  have he : closedBall w r ⊆ closedBall z (2*r) := by
    intro u hu
    rw [mem_closedBall] at *
    linarith [dist_triangle u w z]
  have hw' : Covered r B f w := fun u hu => h u (he hu)
  exact ⟨(hw' w (mem_closedBall_self hr.le)).1.deriv,hw'.slope hr⟩

theorem Covered.bounds (hr : 0 < r) (h : Covered (2*r) B f z) :
    AnalyticAt ℂ f z ∧ ‖f z‖ ≤ B ∧ ‖deriv f z‖ ≤ B/r ∧
      ‖deriv (deriv f) z‖ ≤ B/r/r := by
  have hh := h z (mem_closedBall_self (by positivity))
  exact ⟨hh.1,hh.2,(h.inner hr z (mem_closedBall_self hr.le)).2,(h.inner hr).slope hr⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
