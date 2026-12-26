/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A scale-invariant majorant for both crossed placements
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

open Tube.Second (threshold threshold_pos)

open QED.ChainProof.SetCRegDisp (vpPhotonT)
variable {J : (ℝ → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

structure Mild (C : ℝ) (R : ℝ → ℝ) : Prop where
  sign : 0 ≤ C
  value : ∀ s, 0 < s → |R s| ≤ C / Real.sqrt s
  slope : ∀ s, 0 < s → |deriv R s| ≤ 3*C / (s*Real.sqrt s)

theorem Curve.mild (h : Curve C R) : Mild C R := by
  have h₁ (s : ℝ) (hs : 0 < s) : Real.sqrt s ≤ 1+s := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  refine ⟨h.nonneg,fun s hs => (h.bound _ hs).trans ?_,fun s hs => (h.slope _ hs).trans ?_⟩
  · exact div_le_div_of_nonneg_left h.nonneg (by positivity)
      ((h₁ _ hs).trans (by nlinarith))
  · have hc := h.nonneg
    have he := mul_le_mul_of_nonneg_left (h₁ _ hs) hs.le
    refine le_trans (b := C / (s*Real.sqrt s))
      (div_le_div_of_nonneg_left hc (by positivity) ?_) (div_le_div_of_nonneg_right
        (by linarith) (by positivity))
    exact he.trans (by nlinarith [pow_nonneg hs.le 3])
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
