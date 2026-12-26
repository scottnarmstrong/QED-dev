/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalanceBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The on-shell charge, kinetic and mass shares for the doubled insertion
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

def slopeCoeff (P : Params) := Donor.a P + Donor.b P + 3 / 2 * Donor.c P

def integrated (P : Params) (f : ℝ → ℝ) := ∫ v, band P f v ∂square

theorem integrated_eq (hp : Physical P) :
    missing P = slopeCoeff P * integrated P (slope P) - Donor.b P * integrated P (shift P) := by
  obtain ⟨hs,hv⟩ := integrable hp
  unfold missing integrated
  rw [←integral_const_mul,←integral_const_mul,←integral_sub (hs.const_mul _) (hv.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [Uniform.regular hp.toRegulated] with v h
  rw [shell_eval hp h]
  unfold slopeCoeff band slope shift sites linearForm
  ring

/-- The longitudinal correction is included in `slope`.
The mass coefficient is the kinetic coefficient plus the shell value divided by m. -/
def portion (P : Params) : Donor.Slice :=
  let x := integrated P (slope P)
  let y := integrated P (shift P)
  let r := 128*π^6
  ⟨x/r,x/r,(x-y)/r⟩

theorem portion_eq (hp : Physical P) :
    64*π^6 * (portion P).apply P = missing P := by
  rw [integrated_eq hp]
  have hπ := Real.pi_ne_zero
  simp only [portion,Donor.Slice.apply,linearForm,slopeCoeff]
  field_simp
  ring

theorem exact (hp : Physical P) (D : Ct) :
    openValue P D - openValue P (Donor.remove (portion P) D) = (missing P:ℂ) := by
  rw [Donor.subtract_share hp,portion_eq hp]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
