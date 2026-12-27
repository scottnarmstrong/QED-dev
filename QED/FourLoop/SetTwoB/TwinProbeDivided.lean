/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A divided difference that includes the repeated pole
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

def slope (R : ℝ → ℝ) (a y : ℝ) :=
  if y = a then right R a else (R y - R a)/(y-a)

def bend (R : ℝ → ℝ) (a y : ℝ) := -slope (slope R a) a y

def contract (a b u : ℝ) (R : ℝ → ℝ) :=
  a^2 * bend R a u + b^2 * bend R b u -
    2*a*b/(b-a) * (slope R a u - slope R b u)

theorem swap_secant (h : Setup P T) (ha : small P ≤ a) (hb : small P ≤ b) :
    apply P T (secant P a b) = apply P T (secant P b a) := by
  apply agree
  intro x
  have h₁ := (transfer h.toRegulated ha x).1
  have h₂ := (transfer h.toRegulated hb x).1
  unfold secant fraction
  field_simp

theorem slope_eq (h : Setup P T) (ha : small P ≤ a) (hb : small P ≤ b) :
    slope (realSample P T) a b = apply P T (secant P a b) := by
  rcases lt_trichotomy a b with h'|rfl|h'
  · rw [slope,ite_eq_right h'.ne',quotient h ha h',ordinate_eq h hb,ordinate_eq h ha]
  · rw [slope,ite_eq_left rfl,repeated h ha]
  rw [slope,ite_eq_right h'.ne,swap_secant h ha hb,quotient h hb h',
    ordinate_eq h ha,ordinate_eq h hb,← neg_div_neg_eq]
  simp only [neg_sub]

def triple (P : Params) (a b : ℝ) (k : CVec) :=
  secant P a b k * (scale P k + a)⁻¹

theorem triple_bound (hp : Regulated P) (ha : small P ≤ a) (hb : small P ≤ b) :
    Bounded P (cost P * (8/small P)) (triple P a b) :=
  (secant_bound hp ha hb).mul
    ⟨((continuous_scale P).add continuous_const).inv₀ (fun x => (transfer hp ha x).1),
      upper hp ha⟩

theorem triple_cont (hp : Regulated P) (ha : small P ≤ a) (x : Vec) :
    ContinuousAt (fun b => triple P a b (shifted P x)) a :=
  (secant_cont hp ha x).mul_const _
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
