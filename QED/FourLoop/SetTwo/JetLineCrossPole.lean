/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCrossRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Both crossed placements at a noncoincident mass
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

theorem cross_pole (hp : Physical P) {T : ℝ} (ht : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    crossed P (Single.signal P T) + crossed P (Single.signal P T) =
      xKer P P.mγ P.Λ T := by
  have hp' : 0 < lo P := div_pos hp.hγ hp.hm
  have hab : lo P < hi P := div_lt_div_of_pos_right hp.hL hp.hm
  obtain ⟨i₁,e₁⟩ := cross_integral hp' hab ht ha hb _ (sq_nonneg (lo P))
  obtain ⟨i₂,e₂⟩ := cross_integral hp' hab ht ha hb _ (sq_nonneg (hi P))
  rw [cross_signal hp.toRegulated,crossHalf,integral_sub i₁ i₂]
  change _ = 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * (uBDT P 2 P.mγ P.Λ T +
    uBDT P 3 P.mγ P.Λ T)).re
  rw [uBDT_crossed_pair_eq_xExact P hp.he hp.hm hp.hγ hp.hL ht ha hb,xExact]
  change _ = 2 * (crossPF (lo P^2) (lo P^2) (hi P^2) T -
    crossPF (hi P^2) (lo P^2) (hi P^2) T)
  rw [e₁,e₂,two_mul]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
