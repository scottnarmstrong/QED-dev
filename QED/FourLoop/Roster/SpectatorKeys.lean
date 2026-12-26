/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SpectatorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact matching of the fifteen affected rows with the high-grade set C placements
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.GradedProof.VP2 QED.OrderNine.VertexReduction
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Spectator
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open Ledger QED.Graded

def confirmed (n : ℕ) := ((picked n).map code).Perm ((bills n).map Core.key)

instance (n : ℕ) : Decidable (confirmed n) := by
  letI : DecidableEq (List (ℕ × ℕ) × List (ℕ × ℕ)) := inferInstance
  letI : DecidableEq Digit := inferInstance
  unfold confirmed
  infer_instance

theorem key0 : confirmed 0 := by decide +kernel

theorem key1 : confirmed 1 := by decide +kernel

theorem key2 : confirmed 2 := by decide +kernel

theorem key3 : confirmed 3 := by decide +kernel

theorem key4 : confirmed 4 := by decide +kernel

theorem key5 : confirmed 5 := by decide +kernel

theorem key6 : confirmed 6 := by decide +kernel

theorem match_key (n : ℕ) : confirmed n := by
  by_cases h : n < 7
  · interval_cases n
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5
    · exact key6
  have ha : ∀ c ∈ targets, c.size ≤ 6 := by decide +kernel
  have hb : bills n = [] := by
    refine List.filter_eq_nil_iff.mpr fun c hc hn => ?_
    have hx := ha c hc
    have := beq_iff_eq.mp hn
    omega
  rw [confirmed,large (by omega),hb]
  exact List.Perm.refl _
end
end QED.OrderNine.Campaign.Spectator
end
