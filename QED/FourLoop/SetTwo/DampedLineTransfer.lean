/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DampedLineEstimate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# No loss in the common majorant under either regulator variation
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}


variable {E : ℝ → ℝ}

theorem Estimate.mild (h : Estimate C E) (a b : ℝ) :
    Mild C (insert a b E) := by
  have hc := h.sign
  refine ⟨hc,fun s hs => ?_,fun s hs => ?_⟩
  · rw [insert,ite_eq_left hs,abs_mul]
    have hp := Real.sqrt_pos.mpr hs
    refine (mul_le_mul (h.value _ hs) (bound a b hs).1 (abs_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hs.le]
  rw [(h.derivative a b hs).deriv]
  have hp := Real.sqrt_pos.mpr hs
  obtain ⟨h₀,h₁⟩ := bound a b hs
  have he : |deriv E s| ≤ 2*C*Real.sqrt s / s := by
    rw [le_div_iff₀ hs,mul_comm]
    exact h.slope s hs
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul he h₀ (abs_nonneg _) (by positivity))
    (mul_le_mul (h.value _ hs) h₁ (abs_nonneg _) (by positivity))).trans ?_
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

theorem physical (h : Estimate C (error P)) : Mild C (photonError P) := by
  rw [insert_eq]
  exact h.mild _ _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
end
