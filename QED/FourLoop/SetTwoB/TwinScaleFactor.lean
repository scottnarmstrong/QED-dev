/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleTail
public import QED.FourLoop.SetTwoB.TwinScaleMark
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.LinearCombination
/-!
# The signs, factors of i and loop measures in the mixed correction
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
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

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

def factor (P : Params) (T : ℝ) :=
  -I * Photon.alpha P ^ 2 / 4 * tailValue P T

theorem constants (P : Params) :
    (1/I) * currentFactor P * (I * (π:ℂ)^2) =
      (-I * Photon.alpha P ^ 2 / 4) * coupling P := by
  unfold currentFactor vertexFactor coupling Local.normal QED.ChainPilot.Mixed.norm Photon.alpha
  push_cast
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem overall (hp : Regulated P) (hlt : P.mγ < P.Λ) (ht : 4 ≤ T) :
    (constant P) * Axial.tail P T = factor P T * (zeta * coupling P) := by
  calc
    _ = zeta * ((1/I) * currentFactor P * (zeta * Axial.tail P T)) := by rw [constant];ring
    _ = _ := by rw [tail_eq hp hlt ht,← mul_assoc _ (I * _),constants,factor];ring

open QED.OrderNine.Campaign

theorem reading (hp : Regulated P) (T U : ℝ) :
    Soft.reading P (factor P T * (Unity.divisor P * Local.cg P U)) =
      tailValue P T * Solitary.chargeKernel P U / 4 := by
  have he := ofReal_ne_zero.mpr hp.he
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  have h : Unity.divisor P ≠ 0 := by
    unfold Unity.divisor
    exact mul_ne_zero (mul_ne_zero (by norm_num) he) (pow_ne_zero _ hm)
  rw [Soft.reading,mul_left_comm, mul_div_cancel_left₀ _ h]
  have e : factor P T * Local.cg P U =
      Photon.alpha P^4 * (tailValue P T:ℂ) * Solitary.chargeKernel P U / 4 := by
    unfold factor Local.cg Solitary.chargeKernel
    linear_combination (norm:=ring) -(Photon.alpha P ^ 4 * (tailValue P T:ℂ) *
      (QED.ChainPilot.Cubic.charge (P.mγ/P.m) (P.Λ/P.m) U:ℂ)/4) * I_sq
  rw [e,Photon.alpha,← ofReal_pow,← ofReal_mul,← ofReal_mul,← ofReal_ofNat,← ofReal_div,
    ofReal_re]
  have hπ := Real.pi_ne_zero
  have ha := hp.he
  field_simp
  ring
end
end QED.ChainPilot.Twin.Ward.Link
end
