/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reciprocal estimates on the common Wick contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

def lawDen (q : CVec) (M : ℝ) (P : Params) (x : Vec) :=
  denC M 0 (q + shifted P x)

structure Apart (f : Vec → ℂ) : Prop where
  cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1+‖x‖)^2 ≤ C * ‖f x‖

theorem Apart.ne (h : Apart f) (x : Vec) : f x ≠ 0 := by
  obtain ⟨C,_,hc⟩ := h.cost
  intro he
  have hb := hc x
  rw [he,norm_zero,mul_zero] at hb
  exact (not_le_of_gt (by positivity)) hb

theorem Apart.inv (h : Apart f) (hc : Continuous f) :
    Order (-2) (fun x => (f x)⁻¹) := by
  obtain ⟨C,hC,hh⟩ := h.cost
  refine ⟨hc.inv₀ h.ne,C,hC,fun x => ?_⟩
  rw [zpow_neg,zpow_ofNat]
  exact inverse_rule (by positivity) (hh x)

theorem light (hp : Regulated P) {M : ℝ} (hM : radius P ≤ M) :
    Apart (lawDen 0 M P) := by
  have h := room hp
  have hδ := Tube.margin_pos h.1
  refine ⟨⟨18/Tube.margin (radius P), by positivity, fun x => ?_⟩⟩
  simpa only [lawDen,zero_add,shifted] using Tube.denominator h.1 (in_room hp) x (le_refl 0) hM

theorem heavy (hp : Regulated P) (hv : |p 0-P.m| < Marked.Coil.delta P / 2) :
    Apart (lawDen (cv p) P.m P) := ⟨mass_cost hp hv⟩

theorem denom_cont (P : Params) (q : CVec) (M : ℝ) : Continuous (lawDen q M P) := by
  unfold lawDen denC
  exact ((differentiable_dotC.continuous.comp (continuous_const.add (Tube.turn_cont _))).add
    continuous_const).sub continuous_const
end
end QED.ChainPilot.Twin.Ward.Axial
end
