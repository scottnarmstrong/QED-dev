/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineSamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integrable majorant for the paired sites suffices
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

structure Chart (μ : Measure Ω) (M : (ℝ → ℝ) → Ω → ℝ) : Prop where
  sites : ∀ᵐ u ∂μ, Cubic.Sample.Pair (fun R => M R u)
  meas : ∀ R, Measurable R → AEStronglyMeasurable (M R) μ
  major : ∀ C, 0 ≤ C → ∃ H, Integrable H μ ∧
    ∀ᵐ u ∂μ, ∀ R, Curve C R → |M R u| ≤ H u

theorem pair_congr (hj : Cubic.Sample.Pair J) (he : EqOn R S (Ioi (0:ℝ))) :
    J R = J S := by
  have hd (x : ℝ) (hx : 0 < x) : deriv R x = deriv S x :=
    Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hx).mono fun _ hu => he hu)
  obtain ⟨s,t,A,B,C,D,hs,ht,h⟩ := hj
  rw [h,h,hd s hs,hd t ht,he hs,he ht]

theorem Chart.smooth_meas (h : Chart μ M) (hr : Curve C R) :
    AEStronglyMeasurable (M R) μ := by
  classical
  have hc : ContinuousOn R (Ioi 0) :=
    fun _ hs => (hr.smooth _ hs).continuousAt.continuousWithinAt
  let g := (Ioi (0:ℝ)).piecewise R (fun _ => 0)
  have hm : Measurable g := hc.measurable_piecewise continuousOn_const measurableSet_Ioi
  refine (h.meas g hm).congr ?_
  filter_upwards [h.sites] with u hu
  exact pair_congr hu (fun x hx => piecewise_eq_of_mem _ _ _ hx)

theorem Chart.integrate (h : Chart μ M) (hr : Curve C R) :
    Integrable (M R) μ := by
  obtain ⟨H,hH,hM⟩ := h.major C hr.nonneg
  exact hH.mono' (h.smooth_meas hr) (hM.mono fun _ hu => (Real.norm_eq_abs _).le.trans (hu _ hr))

def read (P : Params) (μ : Measure Ω) (M : (ℝ → ℝ) → Ω → ℝ) (f : ℂ → ℂ) :=
  ∫ u, M (shape P f) u ∂μ

theorem Chart.signal (h : Chart μ M) (hp : Regulated P) (T : ℝ) :
    read P μ M (Single.signal P T) = ∫ u, M (vpPhotonT 1 (lo P) (hi P) T) u ∂μ :=
  integral_congr_ae (h.sites.mono fun _ hu => pair_signal hp hu T)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
