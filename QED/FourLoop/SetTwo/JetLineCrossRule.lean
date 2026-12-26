/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCrossBound
public import QED.FourLoop.SetTwo.JetLineCrossMeas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The crossed response and its common majorant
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

open QED.ChainPilot.Cubic
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit
open QED.TwoLoop.UnitsRegulated
open QED.ChainProof.SetCRegBubble

theorem cross_majorant {z : Fin 4 → ℝ} (hz : ∀ i, 0 < simplexPoint z i)
    (h : Mild C R) (a b : ℝ) : |cross a b R z| ≤ C * crossMajor z := by
  have hsum := QED.Integration.TwoLoop.sum_simplexPoint z
  have h₁ := cross_bound h (sq_nonneg a) hz hsum
  have h₂ := cross_bound h (sq_nonneg b) hz hsum
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by unfold crossMajor;ring))

theorem cross_chart (a b : ℝ) :
    Chart (volume.restrict (simplexSet 4)) (cross a b) := by
  refine ⟨cross_sites a b,fun _ hr => (cross_measurable hr a b).aestronglyMeasurable,
    fun C _ => ⟨_,integrable_crossMajor.const_mul C,?_⟩⟩
  filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
    (by decide : 0 < 4)] with y hy
  exact fun _ h => cross_majorant hy h.mild a b

def crossed (P : Params) (f : ℂ → ℂ) := crossHalf (shape P f) (lo P) (hi P)

theorem cross_rule (hp : Regulated P) : Resolvent.Rule P (crossed P) :=
  (cross_chart (lo P) (hi P)).rule hp

theorem cross_signal (hp : Regulated P) (T : ℝ) :
    crossed P (Single.signal P T) =
      crossHalf (vpPhotonT 1 (lo P) (hi P) T) (lo P) (hi P) :=
  (cross_chart (lo P) (hi P)).signal hp T
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
