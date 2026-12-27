/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeSecant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Right derivative at any positive spectator mass including the lower endpoint
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host.Probe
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
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical

variable {n r s L : ℕ} {C : Plate n r s}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

open Ports.Uniform (Cover)
variable {G H : CVec → ℂ} {c : ℝ}

open Photon (small scale)
variable {a y : ℝ}

theorem agree (P : Params) (T : ℝ) (he : ∀ x, F (shifted P x) = G (shifted P x)) :
    apply P T F = apply P T G := by
  have hh (u : ℝ) : form P T u F = form P T u G := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact congrArg (fun w => integrand P T u x * w) (he (x 1))
  simp only [apply,image,hh]

def ordinate (P : Params) (T a : ℝ) := apply P T (sample P a)

def right (g : ℝ → ℝ) (a : ℝ) := derivWithin g (Set.Ioi a) a

theorem quotient (h : Setup P T) (ha : small P ≤ a) (hab : a < b) :
    apply P T (secant P a b) = (ordinate P T b - ordinate P T a)/(b-a) := by
  have hf := sample_bound h.toRegulated (ha.trans hab.le)
  have hg := sample_bound h.toRegulated ha
  have hk : Allowed P (fun v => sample P b v - sample P a v) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.smul (-1))
  rw [agree (G:=fun v => (((b-a)⁻¹:ℝ):ℂ) * (sample P b v - sample P a v))
    P T (secant_value h.toPhysical ha hab),smul h hk,sub h hf hg,div_eq_mul_inv,mul_comm]
  rfl

theorem derivative (h : Setup P T) (ha : small P ≤ a) :
    HasDerivWithinAt (ordinate P T) (apply P T (secant P a a)) (Set.Ioi a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Set.Ioi a from lt_irrefl a),slope_fun_def_field]
  have hb : ∀ᶠ b in 𝓝[>] a, Bounded P (cost P) (secant P a b) := by
    filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    exact secant_bound h.toRegulated ha (ha.trans hb.le)
  refine (stable h (secant_bound h.toRegulated ha ha) hb
    (fun x => (secant_cont h.toRegulated ha x).tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hab : a < b)
  exact quotient h ha hab

theorem right_eq (h : Setup P T) (ha : small P ≤ a) :
    right (ordinate P T) a = apply P T (secant P a a) :=
  (derivative h ha).derivWithin (uniqueDiffWithinAt_Ioi a)
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
