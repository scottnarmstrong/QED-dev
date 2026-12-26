/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilCriteria
public import QED.FourLoop.SetTwo.MarkedCheck7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Energy checks for every marked entry with 7 vertices
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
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

theorem bandIIc_7 : (listIIc_7.all fun H => decide (Tidy H)) = true := by
  decide +kernel

theorem bandIIa_7 : (listIIa_7.all fun H => decide (Tidy H)) = true := by
  decide +kernel

theorem bandIIb_7 : (listIIb_7.all fun H => decide (Tidy H)) = true := by
  decide +kernel
end
end QED.ChainPilot.Marked.Coil
end
