/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorChange
public import QED.FourLoop.SetOne.CubicShellMove
public import QED.FourLoop.SetOne.CubicJoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Evaluate the shell term by the physical slope and value functionals
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.OrderNine QED.OrderNine.Campaign QED.OrderNine.Campaign.Soft
open QED.ChainPilot.KS (Physical)
open QFT.Corner (square J)
open QED.ChainPilot.Same.Folded (mass)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
noncomputable section
variable {P X : Params} {D : Ct} {T : ℝ} {v : ℝ × ℝ}
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCK
open QED.ChainPilot.Same.Folded (supported)
open Donor (linearForm)
open scoped Real

def derivative (P : Params) (R : ℝ → ℝ) := seShellSlope R P.m + photonTail R 0 / 2

def sites (P : Params) (R : ℝ → ℝ) :=
  linearForm P (derivative P R) (derivative P R) (derivative P R - seShellVal R P.m)

def single (P : Params) (T : ℝ) := vpPhotonT P.m P.mγ P.Λ T
def triple (P : Params) (T : ℝ) := Cubic.line3 P.m P.mγ P.Λ T

theorem factors (P : Params) :
    sCoefLine P = Donor.unit P ∧
    sCoefVtx P P.mγ P.Λ = Donor.unit P * (Donor.c P:ℂ) := by
  simp only [Donor.unit,Donor.c,sCoefLine,sCoefVtx]
  push_cast
  constructor <;> ring

def size (P : Params) := P.e^4 / (32 * π^4)

theorem correction (hp : Regulated P) :
    massKer P (shellKer₀ P) (shellKer₁C P) P.mγ P.Λ T =
    ((size P * (derivative P (single P T) - seShellVal (single P T) P.m):ℝ):ℂ) := by
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  simp only [massKer,shellKer₁C,shellKer₀,size,derivative,single]
  push_cast
  field_simp
  ring

theorem assemble (hp : Regulated P) :
    Local.shell P T = ((P.e^2/(4*π^2)*size P*sites P (single P T) : ℝ):ℂ) := by
  have h : shellKer₁C P P.mγ P.Λ T =
      ((size P * derivative P (single P T):ℝ):ℂ) := rfl
  rw [Local.shell,uSC,sum_uShare,correction hp,h,(factors P).1,(factors P).2]
  unfold sites linearForm Donor.unit Donor.a Donor.b
  rw [one_div]
  have hi := I_ne_zero
  simp only [ofReal_mul,ofReal_add,ofReal_sub,ofReal_ofNat]
  field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
