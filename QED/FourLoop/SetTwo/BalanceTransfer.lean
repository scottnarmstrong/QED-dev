/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalanceShares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Move the grade-two share from V to II(c) without changing the summed amplitude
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

open Campaign.Ledger

def deduct (f : Change) : Change := fun P D => Donor.remove (portion P) (f P D)

def Sends (s : Scheme) := s.afterC = deduct s.afterA

/-- A concrete scheme with just this transfer, leaving every later subtraction for V. -/
def scheme : Scheme where
  afterC := deduct Campaign.keep
  afterIII := deduct Campaign.keep
  afterBox := deduct Campaign.keep
  pure := deduct Campaign.keep

theorem sends : Sends scheme := rfl

theorem change_at (Y : Amplitude) (f : Change) {z : ℂ} {η : ℝ}
    (h : OrderNine.At Y z η P (f P D)) : OrderNine.At (alter Y f) z η P D := h

theorem transfer (hp : Physical P) (D : Ct) (s : Scheme) (hs : Sends s)
    {η : ℝ} (hη : 0 < η) :
    OrderNine.At (alter (Campaign.raw (lookup roster) .V) s.afterA - alter (Campaign.raw (lookup roster) .V) s.afterC)
      (missing P) η P D := by
  have hw (f : Change) : OrderNine.At (alter openSector f) (openValue P (f P D)) (η/2) P D :=
    change_at openSector f (open_at hp.toRegulated (f P D) (half_pos hη))
  have h := (hw s.afterA).add (hw s.afterC).neg
  have he : openValue P (s.afterA P D) - openValue P (s.afterC P D) = (missing P:ℂ) := by
    rw [show s.afterC = _ from hs]
    exact Balance.exact hp _
  rw [←sub_eq_add_neg,←sub_eq_add_neg,he,add_halves] at h
  rw [open_job]
  exact h

theorem at_fixed (hp : Physical P) (hd : lower P D) (s : Scheme) (hs : Sends s)
    {η : ℝ} (hη : 0 < η) :
    OrderNine.At (routed (lookup roster) s .IIc) ((rawIIc P + missing P : ℝ):ℂ) η P D := by
  have h := (Soft.physical hp hd (half_pos hη)).add (transfer hp D s hs (half_pos hη))
  rw [add_halves,←ofReal_add] at h
  rw [same_line]
  exact h
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
