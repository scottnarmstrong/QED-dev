/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DampedLineDerivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control by the square-root weight on the polarization error and its derivative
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

structure Estimate (C : ℝ) (E : ℝ → ℝ) : Prop where
  sign : 0 ≤ C
  smooth : ∀ s, 0 < s → DifferentiableAt ℝ E s
  value : ∀ s, 0 < s → |E s| ≤ C * Real.sqrt s
  slope : ∀ s, 0 < s → s * |deriv E s| ≤ 2*C * Real.sqrt s

def insert (a b : ℝ) (E : ℝ → ℝ) (s : ℝ) :=
  if 0 < s then E s * transport a b s else 0

theorem insert_eq (P : Params) : photonError P = insert (lo P) (hi P) (error P) := by
  funext s
  simp only [photonError,insert,transport,mul_assoc]

theorem Estimate.derivative (h : Estimate C E) (a b : ℝ) (hs : 0 < s) :
    HasDerivAt (insert a b E)
      (deriv E s * transport a b s + E s * deriv (transport a b) s) s := by
  have ht := (d_transport a b hs).differentiableAt.hasDerivAt
  apply ((h.smooth s hs).hasDerivAt.mul ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact ite_eq_left ht

theorem Estimate.measurable (h : Estimate C E) (a b : ℝ) : Measurable (insert a b E) := by
  classical
  have hc : ContinuousOn (fun q => E q * transport a b q) (Ioi 0) :=
    fun s hs => ((h.smooth s hs).continuousAt.mul
      (d_transport a b hs).continuousAt).continuousWithinAt
  have hm := hc.measurable_piecewise (continuousOn_const (c:=(0:ℝ))) measurableSet_Ioi
  convert hm using 1
  funext s
  simp only [insert,piecewise,mem_Ioi]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
end
