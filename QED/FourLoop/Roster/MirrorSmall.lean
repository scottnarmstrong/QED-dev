/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.MirrorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Verify the small representative tables
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Mirror
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}

theorem check4 : closed joined4 joined4 = true := by decide +kernel
theorem check5 : closed joined5 joined5 = true := by decide +kernel
theorem check6 : closed joined6 joined6 = true := by decide +kernel
end
end QED.OrderNine.Campaign.Mirror
end
