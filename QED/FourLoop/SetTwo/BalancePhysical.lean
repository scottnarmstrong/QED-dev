/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalanceTransfer
public import QED.FourLoop.SetTwo.SameClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Physical order-nine result for the twelve diagrams of II(c)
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

def contribution (s : Scheme) := routed (lookup roster) s .IIc

theorem tested {s : Scheme} (hs : Sends s) : Cubic.Check (contribution s) := by
  intro P he hm η hη
  obtain ⟨R,hR⟩ := relation_at he hm
  refine ⟨R,?_⟩
  intro M N a b hM hN hM' hN' ha hb
  obtain ⟨δ,hδ,U,hU⟩ := hR M N a b hM hN hM' hN' ha hb
  refine ⟨δ,hδ,U,?_⟩
  intro m L hg hL hδ' hu D hd
  obtain ⟨hp,_,heq⟩ := hU m L hg hL hδ' hu
  have h := at_fixed hp hd.lower s hs hη
  rw [heq] at h
  exact h

theorem physical {s : Scheme} (hs : Sends s) : Block (contribution s) Same.value :=
  Cubic.physical_of_check (tested hs)

theorem twelve : Block (contribution scheme) Same.value ∧
    -0.07345215351888869 < Same.value ∧ Same.value < -0.07345215351888816 :=
  ⟨physical sends,Same.enclosure⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
