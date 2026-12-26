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
# Reversal of the 9-vertex terms
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Mirror
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}

private theorem part0 : closed joined9 rows9_0 = true := by decide +kernel

private theorem part1 : closed joined9 rows9_1 = true := by decide +kernel

private theorem part2 : closed joined9 rows9_2 = true := by decide +kernel

private theorem part3 : closed joined9 rows9_3 = true := by decide +kernel

private theorem part4 : closed joined9 rows9_4 = true := by decide +kernel

private theorem part5 : closed joined9 rows9_5 = true := by decide +kernel

private theorem part6 : closed joined9 rows9_6 = true := by decide +kernel

private theorem part7 : closed joined9 rows9_7 = true := by decide +kernel

private theorem part8 : closed joined9 rows9_8 = true := by decide +kernel

private theorem part9 : closed joined9 rows9_9 = true := by decide +kernel

private theorem part10 : closed joined9 rows9_10 = true := by decide +kernel

theorem check9 : closed joined9 joined9 = true :=
  (both (both (both (both (both (both (both (both (both (both part0 part1) part2) part3) part4) part5) part6) part7) part8) part9) part10)
end
end QED.OrderNine.Campaign.Mirror
end
