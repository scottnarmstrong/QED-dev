/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardStrip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A free odd momentum integrates to zero on the common contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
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

open Tube (turn strip transverse along margin)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

theorem same (h : Translates r B F) (hb : |b| < r/2) :
    (∫ x, F (turn b x)) = ∫ x, F (turn 0 x) := by
  have h0 : |(0:ℝ)| < r/2 := by rw [abs_zero]; exact (abs_nonneg _).trans_lt hb
  have hz : zeta ≠ 0 := by
    intro he
    simpa [zeta] using congrArg re he
  have ht : Tendsto (fun t : ℝ => zeta*t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hc : Continuous (fun t : ℝ => zeta*t) := by fun_prop
    have hu := hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (x := 0) (s := {(0:ℝ)}ᶜ) (t := {(0:ℂ)}ᶜ)
      (fun x hx => mul_ne_zero hz (ofReal_ne_zero.mpr hx))
    simpa using hu
  have hn : ∃ᶠ z in 𝓝[≠] (0:ℂ), test F z = ∫ x, F (turn 0 x) :=
    ht.frequently (Eventually.frequently (Eventually.of_forall fun t => by
      rw [shift_eq,show transverse (zeta*t) = 0 by simp [Tube.transverse,zeta]]))
  have hu : (0:ℂ) ∈ strip r := by simpa using Tube.on_real h0
  have hv := (analytic h).eqOn_of_preconnected_of_frequently_eq
    (g:=fun _ => ∫ x, F (turn 0 x)) (fun _ _ => analyticAt_const)
    (Tube.convex_strip r).isPreconnected hu hn (Tube.on_real hb)
  simpa only [shift_eq,Tube.transverse,ofReal_re,ofReal_im,mul_zero,sub_zero] using hv

theorem odd (h : Translates r B F) (hb : |b| < r/2) (ho : ∀ k, F (-k) = -F k) :
    (∫ x, F (turn b x)) = 0 := by
  rw [same h hb]
  have he (x : Vec) : turn 0 (-x) = -turn 0 x := by
    funext i
    fin_cases i <;> simp [turn,Fin.tail]
  have h := integral_neg_eq_self (μ := volume) (fun x => F (turn 0 x))
  simp only [he,ho,integral_neg] at h
  exact neg_eq_self.mp h
end
end QED.ChainPilot.Twin.Ward
end
