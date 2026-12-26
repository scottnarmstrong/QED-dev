/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorCurve
public import QED.FourLoop.SetTwo.RayErrorShort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common signed radial envelope for the II(a) host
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

/-- `T` indexes the desired accuracy. The fixed-cutoff `Curve` constant is kept
separate from the two uniform bounds. -/
structure Ready (T : ℝ) (R : ℝ → ℝ) : Prop where
  pos : 0 < T
  zero : R 0 = 0
  meas : Measurable R
  decay : ∃ K, Curve K R
  flat : ∀ s : ℝ, 0 < s → |R s| ≤ 1/T ∧ s*|deriv R s| ≤ 3/T
  mild : Mild (1/(2*Real.sqrt T)) R

theorem ready (hp : Fermions P) {T : ℝ} (ht : 0 < T) :
    ∀ᶠ p in photons, Ready T (photonError (atPair P p)) := by
  have h1 : 0 < 1/T := by positivity
  have h2 : 0 < 1/(2*Real.sqrt T) := by positivity
  filter_upwards [hp.physical, rate hp h1, rate hp h2, unit_control hp h1] with p h hA hB hc
  refine ⟨ht,by simp [photonError],?_,fixed h,?_,physical hB⟩
  · rw [insert_eq]
    exact hA.measurable _ _
  intro x hx
  rcases le_total x 1 with h' | h'
  · have hh := hc x hx h'
    exact ⟨hh.1,hh.2.trans (by rw [← mul_div_assoc]; gcongr; norm_num)⟩
  have hm := physical hA
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt h'
  refine ⟨(hm.value x hx).trans (div_le_self h1.le hs), ?_⟩
  refine (mul_le_mul_of_nonneg_left (hm.slope x hx) hx.le).trans ?_
  exact le_trans (le_of_eq (by field_simp : x * (3 * (1 / T) / (x * Real.sqrt x)) =
    3 / T / Real.sqrt x)) (div_le_self (by positivity) hs)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
