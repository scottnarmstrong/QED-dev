/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFinalBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The physical spectral kernel of all six II(b) diagrams
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainPilot.Marked.Coil.Panel
open Line.Axes (scalePair)
variable {P : Params} {T U : ℝ}

/-- **The spectral kernel of the six II(b) diagrams**: eight times `Line.limit` at the squared
masses `mass z.1` and `mass z.2` of the two photons, divided by `z.1 * z.2`. `Line.limit a b` is
the two-loop pairing of two photons of squared masses `a` and `b`, defined as the limit in the two
photon cutoffs; for positive `a` and `b` the limit exists (`Line.box_limit`). -/
def kernel (z : ℝ × ℝ) := 8 * Line.limit (mass z.1) (mass z.2) / (z.1*z.2)

/-- **The value of group II(b)**, in units of `(α/π)⁴`: the integral of `kernel` over the unit
square against the spectral weights `profile 1` of the two vacuum polarizations. That it is the
coefficient of the group is `QED.FourLoop.isOrderNineShareLimit_IIb`. -/
def result := target kernel

theorem inner_limit (he : P.e ≠ 0) (hm : 0 < P.m) (hu : u ∈ J) (hv : v ∈ J) :
    Tendsto (fun p => stage P p (u,v)) photon (𝓝 (kernel (u,v))) := by
  have ht := supported hu
  have hs := supported hv
  have hv' : ∀ᶠ p in photon, Ward.Host.Probe.Setup (aux P p) (mass u) :=
    (live he hm).mono fun _ h => ⟨h.1,h.2,ht⟩
  have ha := Line.Axes.actual ht hs hv' (motion hm)
  apply Tendsto.congr' _ ((ha.const_mul 8).div_const (u*v))
  refine .of_forall fun p => ?_
  change 8*(2*Solitary.symmetric (aux P p) (mass u) (mass v))/(u*v) =
    16*Solitary.symmetric (aux P p) (mass u) (mass v)/(u*v)
  ring

theorem assembled : Pass kernel := by
  intro P he hm
  constructor
  · refine ⟨128*Line.Series.fee,?_⟩
    filter_upwards [live he hm,(motion hm).eventually Line.Axes.range] with p hp hr
    filter_upwards [both] with z hz
    exact Line.Contacts.uniform (P:=aux P p) hp.1 hp.2 hr hz.1 hz.2
  filter_upwards [both] with z hz
  exact inner_limit he hm hz.1 hz.2

theorem integrable : Integrable (test (profile 1) (profile 1) kernel) square :=
  assembled.integrable

theorem block {s : Campaign.Scheme} (hs : Solitary.Sends s) :
    Block (Solitary.contribution s) result :=
  assembled.evaluates hs

theorem interval {s : Campaign.Scheme} (hs : Solitary.Sends s)
    {A r : ℝ} (hr : |result - A| ≤ r) : Band (Solitary.contribution s) A r :=
  assembled.interval hs hr
end
end QED.ChainPilot.Twin
end
