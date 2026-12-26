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
# Joining reversal checks
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Mirror
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}

theorem both {a b c : List (Entry N)} (ha : closed a b = true) (hb : closed a c = true) :
    closed a (b ++ c) = true := by
  simp only [closed,List.all_append] at *
  rw [ha,hb]
  rfl
end
end QED.OrderNine.Campaign.Mirror
end
