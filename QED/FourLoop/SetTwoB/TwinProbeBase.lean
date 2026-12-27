/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Spectator multipliers on the common contour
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

structure Bounded (P : Params) (B : ℝ) (F : CVec → ℂ) : Prop where
  cont : Continuous (fun x => F (shifted P x))
  bound : ∀ x, ‖F (shifted P x)‖ ≤ B

def Allowed (P : Params) (F : CVec → ℂ) := ∃ B, Bounded P B F

theorem Bounded.add (h : Bounded P B F) (j : Bounded P b G) :
    Bounded P (B+b) (fun v => F v + G v) :=
  ⟨h.cont.add j.cont,fun x => (norm_add_le _ _).trans (add_le_add (h.bound x) (j.bound x))⟩

theorem Bounded.smul (a : ℂ) (h : Bounded P B F) : Bounded P (‖a‖*B) (fun v => a * F v) :=
  ⟨h.cont.const_mul _,fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x) (norm_nonneg _)⟩

theorem Bounded.mul (h : Bounded P B F) (j : Bounded P b G) :
    Bounded P (B*b) (fun v => F v * G v) :=
  ⟨h.cont.mul j.cont,fun x => by
    rw [norm_mul]
    exact mul_le_mul (h.bound x) (j.bound x) (norm_nonneg _) ((norm_nonneg _).trans (h.bound x))⟩

theorem Bounded.through (h : Bounded P B F) (j : Fin L) :
    Continuous (fun x => F (mainLine P L x j)) ∧ ∀ x, ‖F (mainLine P L x j)‖ ≤ B :=
  ⟨h.cont.comp (continuous_apply j),fun x => h.bound (x j)⟩

theorem Allowed.add (h : Allowed P F) (j : Allowed P G) :
    Allowed P (fun v => F v + G v) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,j⟩ := j
  exact ⟨_,h.add j⟩

theorem Allowed.smul (a : ℂ) (h : Allowed P F) : Allowed P (fun v => a * F v) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.smul a⟩

theorem Allowed.mul (h : Allowed P F) (j : Allowed P G) : Allowed P (fun v => F v * G v) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,j⟩ := j
  exact ⟨_,h.mul j⟩

theorem Allowed.const (P : Params) (a : ℂ) : Allowed P (fun _ => a) :=
  ⟨‖a‖,continuous_const,fun _ => le_rfl⟩
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
