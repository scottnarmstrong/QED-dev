/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineSequence
public import QED.FourLoop.SetOne.CubicSites
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two-site readings transport the analytic approximation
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

theorem pair_add (hp : Regulated P) (hj : Cubic.Sample.Pair J)
    (hf : Resolvent.Fits P f) (hg : Resolvent.Fits P g) :
    J (shape P (fun z => f z + g z)) = J (shape P f) + J (shape P g) := by
  obtain ⟨s,t,A,B,C,D,hs,ht,h⟩ := hj
  obtain ⟨_,h₁⟩ := curve hp hf
  obtain ⟨_,h₂⟩ := curve hp hg
  have hd (x : ℝ) (hx : 0 < x) :
      deriv (fun u => shape P f u + shape P g u) x = deriv (shape P f) x + deriv (shape P g) x :=
    ((h₁.smooth _ hx).hasDerivAt.add (h₂.smooth _ hx).hasDerivAt).deriv
  rw [shape_add,h,h,h,hd s hs,hd t ht]
  ring

theorem pair_scale (hp : Regulated P) (hj : Cubic.Sample.Pair J)
    (hf : Resolvent.Fits P f) (c : ℝ) :
    J (shape P (fun z => c * f z)) = c * J (shape P f) := by
  obtain ⟨s,t,A,B,C,D,hs,ht,h⟩ := hj
  obtain ⟨_,h₁⟩ := curve hp hf
  have hd (x : ℝ) (hx : 0 < x) :=
    ((h₁.smooth _ hx).hasDerivAt.const_mul c).deriv
  rw [shape_scale,h,h,hd s hs,hd t ht]
  ring

theorem pair_limit (hp : Regulated P) (hj : Cubic.Sample.Pair J)
    {Y : ι → ℂ → ℂ} (hc : Converges P B l Y f)
    (ha : AnalyticOnNhd ℂ f (zone P)) (hb : ∀ i, AnalyticOnNhd ℂ (Y i) (zone P)) :
    Tendsto (fun i => J (shape P (Y i))) l (𝓝 (J (shape P f))) := by
  obtain ⟨s,t,A,B,C,D,hs,ht,h⟩ := hj
  simp only [h]
  exact (((slope hp hc ha hb hs).const_mul A).add ((point hp hc hs).const_mul B)).sub
    (((slope hp hc ha hb ht).const_mul C).add ((point hp hc ht).const_mul D))

theorem pair_signal (hp : Regulated P) (hj : Cubic.Sample.Pair J) (T : ℝ) :
    J (shape P (signal P T)) = J (vpPhotonT 1 (lo P) (hi P) T) := by
  obtain ⟨s,t,A,B,C,D,hs,ht,h⟩ := hj
  rw [h,h,slope_signal hp T hs,slope_signal hp T ht,shape_signal hp T hs,shape_signal hp T ht]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
