/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineRule
public import QED.FourLoop.SetOne.CubicCrossMove
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The crossed simplex as a measurable family of paired sites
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

def cross (a b : ℝ) (R : ℝ → ℝ) (y : Fin 4 → ℝ) :=
  crossAt R (a^2) (simplexPoint y) - crossAt R (b^2) (simplexPoint y)

theorem cross_measurable (hr : Measurable R) (a b : ℝ) : Measurable (cross a b R) := by
  have h (μ : ℝ) : Measurable (fun z => crossAt R μ z) := by
    unfold crossAt
    dsimp only
    apply Measurable.sub <;> apply Measurable.mul
    · unfold gPsi1 psiT1h gXan gXbn gXU
      fun_prop
    · apply (measurable_deriv R).comp
      unfold gXE gXEn gXU
      fun_prop
    · unfold gPsi2 psiT2h gXan gXbn gXU
      fun_prop
    · apply hr.comp
      unfold gXE gXEn gXU
      fun_prop
  exact ((h (a^2)).sub (h (b^2))).comp (continuous_simplexPoint' (m := 4)).measurable

theorem cross_sites (a b : ℝ) :
    ∀ᵐ y ∂volume.restrict (simplexSet 4), Cubic.Sample.Pair fun R => cross a b R y := by
  filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
    (by decide : 0 < 4)] with y hy
  exact (cross_site hy (sq_nonneg a)).diff (cross_site hy (sq_nonneg b))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
