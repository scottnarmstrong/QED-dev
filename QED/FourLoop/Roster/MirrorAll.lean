/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.MirrorSmall
public import QED.FourLoop.Roster.MirrorTable7
public import QED.FourLoop.Roster.MirrorTable8
public import QED.FourLoop.Roster.MirrorTable9
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every roster entry keeps its assignment under charge conjugation
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Mirror
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}

theorem checked : ∀ N, closed (roster.rows N) (roster.rows N) = true
  | 4 => check4
  | 5 => check5
  | 6 => check6
  | 7 => check7
  | 8 => check8
  | 9 => check9
  | 0 | 1 | 2 | 3 | _ + 10 => rfl

theorem invariant {j : Job} {g : Graded.Grading κ} (h : selects (only roster j) C g) :
    selects (only roster j) (ccC C) g :=
  grade checked h
end
end QED.OrderNine.Campaign.Mirror
end
