/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Simple and repeated spectator poles as bounded ratios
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

def sample (P : Params) (a : ℝ) (k : CVec) :=
  (((a-small P)/(big P-small P):ℝ):ℂ) * fraction P a (big P) k

def secant (P : Params) (a b : ℝ) (k : CVec) :=
  (((big P-small P)⁻¹:ℝ):ℂ) * (fraction P a (small P) k * fraction P b (big P) k)

def cost (P : Params) := ‖(((big P-small P)⁻¹:ℝ):ℂ)‖ * (price P (small P) * price P (big P))

theorem sample_bound (hp : Regulated P) (ha : small P ≤ a) : Allowed P (sample P a) :=
  ⟨_,(fraction_bound hp ha _).smul _⟩

theorem secant_bound (hp : Regulated P) (ha : small P ≤ a) (hb : small P ≤ b) :
    Bounded P (cost P) (secant P a b) :=
  ((fraction_bound hp ha _).mul (fraction_bound hp hb _)).smul _

theorem secant_cont (hp : Regulated P) (ha : small P ≤ a) (x : Vec) :
    ContinuousAt (fun b => secant P a b (shifted P x)) a := by
  have h := (transfer hp ha x).1
  exact (continuousAt_const.div (continuousAt_const.add continuous_ofReal.continuousAt)
    h).const_mul _
    |>.const_mul _

theorem secant_value (hp : Physical P) (ha : small P ≤ a) (hab : a < b) (x : Vec) :
    secant P a b (shifted P x) = (((b-a)⁻¹:ℝ):ℂ) *
      (sample P b (shifted P x) - sample P a (shifted P x)) := by
  have h₁ := (transfer hp.toRegulated ha x).1
  have h₂ := (transfer hp.toRegulated (ha.trans hab.le) x).1
  have h₃ : (big P:ℂ) - small P ≠ 0 := by exact_mod_cast (sub_pos.mpr (rising hp)).ne'
  have h₄ : (b:ℂ) - a ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  unfold secant sample fraction
  push_cast
  field_simp
  ring
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
