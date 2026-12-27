/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesStage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transfer the common finite-stage limit back to the six diagrams
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Axes
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Difference (Range)
open Nodes (Step approx triple coeff left right center)
variable {D E F G : Track} {f g : Point → ℝ} {l r h : ℝ}

open QED.ChainPilot.Marked.Coil.Panel

def scalePair (P : Params) : Point := (Photon.small P,Photon.large P)

theorem actual {ι : Type*} {L : Filter ι} {X : ι → Params} (ht : 4 ≤ T) (hu : 4 ≤ U)
    (hv : ∀ᶠ i in L, Ward.Host.Probe.Setup (X i) T)
    (hx : Tendsto (fun i => scalePair (X i)) L axes) :
    Tendsto (fun i => 2*Solitary.symmetric (X i) T U) L (𝓝 (limit T U)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨n,he,hk⟩ := ((Series.error_zero T U |>.eventually (gt_mem_nhds h)).and
    ((endpoint_limit T U).eventually (Metric.ball_mem_nhds _ h))).exists
  have hq := (finite ht hu n).comp hx
  filter_upwards [hv,hx.eventually range,hq.eventually (Metric.ball_mem_nhds _ h)] with i hi hr hm
  let Y := Contacts.Q (Photon.small (X i)) (Photon.large (X i)) T U n
  have h₁ : dist (2*Solitary.symmetric (X i) T U) Y < ε/3 := by
    rw [Real.dist_eq]
    exact (Contacts.quantitative hi hr hu n).trans_lt he
  have h₂ : dist Y (endpoint T U n) < ε/3 := hm
  have h₃ : dist (endpoint T U n) (limit T U) < ε/3 := hk
  have h₄ := dist_triangle Y (endpoint T U n) (limit T U)
  apply (dist_triangle _ Y _).trans_lt
  linarith only [h₁,h₂,h₃,h₄]
end
end QED.ChainPilot.Twin.Line.Axes
end
