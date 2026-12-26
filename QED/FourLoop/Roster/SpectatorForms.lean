/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SpectatorSplit
public import QED.FourLoop.Roster.SpectatorReplace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Read back both types of counterterm as the original Set C matrices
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

variable (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4)

theorem bubble_read (C : Contraction 1 1 κ) (h : fermionSign C = -1) :
    term P D p' p μ i j ⟨κ,C,up _⟩ =
      -clsVal P (flavors P) (offset P D) C 0 p' p μ i j := by
  rw [lower_row,term,h,clsVal,Matrix.of_apply]
  simp

theorem bubble_eq (k : Fin 5) :
    price P p' p μ i j D (bubble k) =
    -cbVal P (flavors P) (offset P D) p' p μ k i j := by
  fin_cases k
  · exact bubble_read P D p' p μ i j _ fermionSign_repCB0
  · exact bubble_read P D p' p μ i j _ fermionSign_repCB1
  · exact bubble_read P D p' p μ i j _ fermionSign_repCB2
  · exact bubble_read P D p' p μ i j _ fermionSign_repCB3
  · exact bubble_read P D p' p μ i j _ fermionSign_repCB4

theorem slot_read (C : Contraction 1 1 κ) (h : fermionSign C = 1) :
    term P D p' p μ i j ⟨κ,C,up _⟩ =
      clsVal P (flavors P) (offset P D) C 0 p' p μ i j := by
  rw [lower_row,term,h,clsVal,Matrix.of_apply]
  simp

theorem slot_eq (k : Fin 5) (s : Fin 2) :
    price P p' p μ i j D (slot s k) =
    cdVal P (flavors P) (offset P D) p' p μ s k i j := by
  fin_cases k
  · exact slot_read P D p' p μ i j _ (fermionSign_repCD0 s)
  · exact slot_read P D p' p μ i j _ (fermionSign_repCD1 s)
  · exact slot_read P D p' p μ i j _ (fermionSign_repCD2 s)
  · exact slot_read P D p' p μ i j _ (fermionSign_repCD3 s)
  · exact slot_read P D p' p μ i j _ (fermionSign_repCD4 s)
end
end QED.OrderNine.Campaign.Spectator
end
