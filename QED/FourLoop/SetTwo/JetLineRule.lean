/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A closed linear rule for any of the four paired-site charts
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

theorem Chart.rule (h : Chart μ M) (hp : Regulated P) : Resolvent.Rule P (read P μ M) := by
  constructor
  · intro f g hf hg
    obtain ⟨_,h₁⟩ := curve hp hf
    obtain ⟨_,h₂⟩ := curve hp hg
    unfold read
    rw [← integral_add (h.integrate h₁) (h.integrate h₂)]
    exact integral_congr_ae (h.sites.mono fun _ hu => pair_add hp hu hf hg)
  · intro f hf c
    unfold read
    rw [← integral_const_mul]
    exact integral_congr_ae (h.sites.mono fun _ hu => pair_scale hp hu hf c)
  intro Y f B hc ha hb
  obtain ⟨H,hH,hM⟩ := h.major _ (shape_curve hp hc.limit ha).nonneg
  have hu := hc.bounded.mono fun i hi => shape_curve hp hi (hb i)
  refine tendsto_integral_filter_of_dominated_convergence H
    (hu.mono fun _ hi => h.smooth_meas hi) ?_ hH
    (h.sites.mono fun _ hs => pair_limit hp hs hc ha hb)
  filter_upwards [hu] with i hi
  exact hM.mono fun _ hx => (Real.norm_eq_abs _).le.trans (hx _ hi)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
