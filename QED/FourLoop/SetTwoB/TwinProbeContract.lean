/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeTriple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A compensated spectator that represents the second marked metric line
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

def combine (P : Params) (a b U : ℝ) (k : CVec) :=
  ((a^2:ℝ):ℂ) * triple P a U k + ((b^2:ℝ):ℂ) * triple P b U k -
    ((2*a*b/(b-a):ℝ):ℂ) * (secant P a U k - secant P b U k)

theorem Allowed.sub (hf : Allowed P F) (hg : Allowed P G) :
    Allowed P (fun v => F v - G v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem combined (h : Setup P T) (ha : small P ≤ a) (hb : small P ≤ b) (hu : small P ≤ U) :
    Allowed P (combine P a b U) ∧
    apply P T (combine P a b U) = contract a b U (realSample P T) := by
  have ht {c : ℝ} (hc : small P ≤ c) : Allowed P (triple P c U) :=
    ⟨_,triple_bound h.toRegulated hc hu⟩
  have hs {c : ℝ} (hc : small P ≤ c) : Allowed P (secant P c U) :=
    ⟨_,secant_bound h.toRegulated hc hu⟩
  have h₁ := (ht ha).smul ((a^2:ℝ):ℂ)
  have h₂ := (ht hb).smul ((b^2:ℝ):ℂ)
  have h₃ := (hs ha).sub (hs hb)
  have h₄ := h₃.smul ((2*a*b/(b-a):ℝ):ℂ)
  refine ⟨(h₁.add h₂).sub h₄,?_⟩
  unfold combine contract
  rw [sub h (h₁.add h₂) h₄,add h h₁ h₂,smul h (ht ha),smul h (ht hb),smul h h₃,
    sub h (hs ha) (hs hb),bend_eq h ha hu,bend_eq h hb hu,slope_eq h ha hu,slope_eq h hb hu]

theorem multiply (h : Physical P) (ha : small P ≤ a) (hb : small P ≤ b) (x : Vec) :
    let q := scale P (shifted P x)
    jump (small P) (big P) q * secant P a b (shifted P x) = (q + a)⁻¹ * (q + b)⁻¹ := by
  dsimp only
  have h₁ := (transfer h.toRegulated le_rfl x).1
  have h₂ := (transfer h.toRegulated (rising h).le x).1
  have h₃ := (transfer h.toRegulated ha x).1
  have h₄ := (transfer h.toRegulated hb x).1
  have hg : (big P:ℂ) - small P ≠ 0 := by exact_mod_cast (sub_pos.mpr (rising h)).ne'
  unfold jump secant fraction
  push_cast
  field_simp
  ring
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
