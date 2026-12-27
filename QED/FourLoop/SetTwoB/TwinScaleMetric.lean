/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleCredit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eliminate both longitudinal terms and their charge tails from II(b)
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open QED.OrderNine.Campaign

def metricAlong (P : Params) (T U u : ℝ) :=
  metricAt P T U (curveMomentum P.m u) (restMomentum P.m)

theorem even_metric (P : Params) (T U u : ℝ) :
    evenQuot (metricAlong P T U) u = evenQuot (Axial.along P T U) u +
      evenQuot (negative P T U) u + evenQuot (negative P U T) u := by
  simp only [metricAlong,Axial.along,after,negative,simple,evenQuot]
  ring

theorem metric_limit (hp : Regulated P) (hlt : P.mγ < P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Tendsto (evenQuot (metricAlong P T U)) (𝓝[≠] 0) (𝓝 (normalized P T U)) := by
  have hm : Tendsto (evenQuot (Axial.along P T U)) (𝓝[≠] 0) (𝓝 (mean P T U)) :=
    (goes hp ht hu Source.Reduction.off).congr' (same_even hp ht hu).symm
  refine ((hm.add (credit_limit hp hlt ht hu)).add (credit_limit hp hlt hu ht)).congr ?_
  exact fun u => (even_metric P T U u).symm

/-- A two-metric formula suffices. The full sector, including local terms,
is expressed via the finite reading of its unrenormalized metric part. -/
theorem sufficient (hp : Regulated P) (hlt : P.mγ < P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U)
    {A : ℝ} (h : Tendsto (fun u => Soft.reading P (evenQuot (metricAlong P T U) u))
      (𝓝[≠] 0) (𝓝 A)) :
    Solitary.symmetric P T U = (A + core P T U + core P U T) / 2 := by
  have hc : Continuous (Soft.reading P) := by unfold Soft.reading; fun_prop
  have he := hc.continuousAt.tendsto.comp (metric_limit hp hlt ht hu)
  exact (symmetric hp T U).trans (by rw [tendsto_nhds_unique h he])
end
end QED.ChainPilot.Twin.Ward.Link
end
