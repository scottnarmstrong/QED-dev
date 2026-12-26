/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SpectatorTerms
public import QED.FourLoop.SetTwo.DistinctRaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One marked photon on each of the five counterterm sites
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}

def original (e : Entry N) : Core := ⟨N,e.row,e.irreducible⟩

structure Path (c : Core) (H : Host) : Prop where
  grade : c.row.grad = up _
  count : gradedOrder c.row.kinds 0 ≤ 9
  tidy : Tidy H
  first : Tube.First H
  matchRows : ∃ X : Data c.row.rep H, Valid X 0 ∧ Wired H ∧ Conserved X ∧ Invertible X

def single (u : Fin 3) : Fin 1 → Piece := ![Mixed.first u]

theorem gives (U : Device) : Gives U single (low U) := by
  intro k a
  simp [single,low]
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
