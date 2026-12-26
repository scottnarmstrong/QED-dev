/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineBound
public import QED.FourLoop.SetTwo.JetLineStability
public import QED.FourLoop.SetTwo.JetLineSignal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Convergence at the radial samples used by a fixed photon host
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

variable {Y : ι → ℂ → ℂ}

theorem point (hp : Regulated P) (h : Converges P B l Y f) (hs : 0 < s) :
    Tendsto (fun i => shape P (Y i) s) l (𝓝 (shape P f s)) := by
  have hh := h.pointwise _ (real_mem hp (show 0 ≤ P.m^2*s by positivity))
  simp only [shape_eq hp hs]
  exact (((Complex.continuous_re.continuousAt.tendsto.comp hh).const_mul
    (units P)).mul_const s).mul_const _

theorem slope (hp : Regulated P) (h : Converges P B l Y f)
    (ha : AnalyticOnNhd ℂ f (zone P)) (hb : ∀ i, AnalyticOnNhd ℂ (Y i) (zone P))
    (hs : 0 < s) :
    Tendsto (fun i => deriv (shape P (Y i)) s) l (𝓝 (deriv (shape P f) s)) :=
  (shape_curve hp h.limit ha).stable
    (h.bounded.mono fun i hi => shape_curve hp hi (hb i)) (fun _ => point hp h) hs

theorem curve (hp : Regulated P) (hf : Resolvent.Fits P f) : ∃ C, Curve C (shape P f) := by
  obtain ⟨B,hb⟩ := hf.1
  exact ⟨_,shape_curve hp hb hf.2⟩

theorem shape_add (P : Params) (f g : ℂ → ℂ) :
    shape P (fun z => f z + g z) = fun s => shape P f s + shape P g s := by
  funext s
  simp only [shape,along,field,mul_add,add_mul,add_re]

theorem shape_scale (P : Params) (f : ℂ → ℂ) (c : ℝ) :
    shape P (fun z => c * f z) = fun s => c * shape P f s := by
  funext s
  simp only [shape,along,field,← re_ofReal_mul]
  congr 1
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
