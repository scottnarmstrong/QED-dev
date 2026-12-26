/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove the auxiliary analytic witness from every sampled variable
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit

def normalize (P : Params) (R : ℝ → ℝ) (s : ℝ) := P.m^2 * R (P.m^2*s)

theorem scaleD (hp : Regulated P) (s : ℝ) :
    photonD (lo P) (hi P) s = P.m^2 * photonD P.mγ P.Λ (P.m^2*s) := by
  have hd (r : ℝ) : 1 / (s+(r/P.m)^2) = P.m^2 * (1/(P.m^2*s+r^2)) := by
    have := hp.hm
    rw [show s+(r/P.m)^2 = (P.m^2*s+r^2)/P.m^2 by field_simp,
      div_div_eq_mul_div]
    ring
  rw [photonD,lo,hi,hd,hd,photonD,mul_sub]

theorem scale_line (hp : Regulated P) (f : ℂ → ℂ) :
    EqOn (shape P f) (normalize P (radial P f)) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  rw [shape_eq hp hs,normalize,radial,scaleD hp,
    max_eq_left (show 0 ≤ P.m^2*s by positivity)]
  ring

theorem on_axis (hp : Regulated P) (hf : Valid P f) :
    EqOn (shape P f) (normalize P (line P)) (Ioi 0) := by
  rw [hf.line_eq hp]
  exact scale_line hp f

theorem transfer (hp : Regulated P) (hf : Valid P f) {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {M : (ℝ → ℝ) → Ω → ℝ} (h : Chart μ M) :
    read P μ M f = ∫ u, M (normalize P (line P)) u ∂μ :=
  integral_congr_ae (h.sites.mono fun _ hM => pair_congr hM (on_axis hp hf))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
