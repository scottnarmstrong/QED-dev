/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.MirrorPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reversal of the 8-vertex terms
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Mirror
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}

private theorem part0 : closed joined8 rows8_0 = true := by decide +kernel

private theorem part1 : closed joined8 rows8_1 = true := by decide +kernel

private theorem part2 : closed joined8 rows8_2 = true := by decide +kernel

private theorem part3 : closed joined8 rows8_3 = true := by decide +kernel

private theorem part4 : closed joined8 rows8_4 = true := by decide +kernel

private theorem part5 : closed joined8 rows8_5 = true := by decide +kernel

private theorem part6 : closed joined8 rows8_6 = true := by decide +kernel

private theorem part7 : closed joined8 rows8_7 = true := by decide +kernel

private theorem part8 : closed joined8 rows8_8 = true := by decide +kernel

private theorem part9 : closed joined8 rows8_9 = true := by decide +kernel

private theorem part10 : closed joined8 rows8_10 = true := by decide +kernel

private theorem part11 : closed joined8 rows8_11 = true := by decide +kernel

private theorem part12 : closed joined8 rows8_12 = true := by decide +kernel

private theorem part13 : closed joined8 rows8_13 = true := by decide +kernel

private theorem part14 : closed joined8 rows8_14 = true := by decide +kernel

private theorem part15 : closed joined8 rows8_15 = true := by decide +kernel

theorem check8 : closed joined8 joined8 = true :=
  (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both part0 part1) part2) part3) part4) part5) part6) part7) part8) part9) part10) part11) part12) part13) part14) part15)
end
end QED.OrderNine.Campaign.Mirror
end
