/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorSlope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fixed-cutoff decay and two derivatives for the physical discrepancy
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

open QED.OrderNine QED.GradedProof QED.ChainProof QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli
open QED.ChainPilot.KS (Physical)

private theorem move_curve {f g : ℝ → ℝ} (hf : Curve C f) (he : EqOn f g (Ioi 0)) :
    Curve C g := by
  have h : ∀ x : ℝ, 0 < x → g =ᶠ[𝓝 x] f := fun x hx =>
    (lt_mem_nhds hx).mono fun z hz => (he hz).symm
  refine ⟨hf.nonneg,fun x hx => (hf.smooth x hx).congr_of_eventuallyEq (h x hx),
    fun x hx => (hf.twice x hx).congr_of_eventuallyEq (h x hx).deriv,?_,?_,?_⟩
  · intro x hx
    rw [← he hx]
    exact hf.bound x hx
  · intro x hx
    rw [(h x hx).deriv_eq]
    exact hf.slope x hx
  · intro x hx
    rw [(h x hx).deriv.deriv_eq]
    exact hf.second x hx

/-- The size of this stronger decay estimate may depend on both photon regulators.
It is used only to justify integration at fixed cutoffs. -/
theorem fixed (hp : Physical P) : ∃ K, Curve K (photonError P) := by
  obtain ⟨f,hf⟩ := exists_valid hp
  have h := hp.toRegulated
  have ht := (valid_fit h hf).add ((eligible_ref h).scale (-1))
  obtain ⟨K,hK⟩ := curve h ht
  refine ⟨K,move_curve hK ?_⟩
  rw [← normalized h, residual, hf.line_eq h]
  intro x hx
  rw [Frame.scale_line h _ hx]
  simp only [Frame.normalize,radial,Pi.sub_apply,neg_one_mul,Complex.add_re,Complex.neg_re]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
