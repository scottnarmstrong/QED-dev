/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PanelIIa
public import QED.FourLoop.SetTwo.PanelIIb
public import QED.FourLoop.SetTwo.PanelIIc
public import QED.FourLoop.SetTwo.PanelSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The seventeen same-line and six split-line terms with complete polarization factors
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel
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

/-- Both factors retain the two counterterm orientations. Covers all
153 signed II(c) and all 54 signed II(b) entries, without an input
assumption on any scalar master integral. -/
theorem pair (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Result .IIc shapesIIc P D p' p (low (oneLoop P D)) ∧
    Result .IIb shapesIIb P D p' p (low (oneLoop P D)) := by
  obtain ⟨hc,hs⟩ := Tube.insertions hp hd hb
  exact ⟨checkedIIc.combine (low_gives _) hc.1 hc.2, checkedIIb.combine (low_gives _) hs.1 hs.2⟩

/-- A reusable version for the nine second-order insertions. -/
theorem second {U : Device} (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p)
    (hu : ∀ n, ∀ H ∈ hostsIIa n, Many P D H p' p U) :
    Result .IIa shapesIIa P D p' p (high U) := by
  obtain ⟨hi,hv⟩ := reduce routedIIa (nested_setII hp hd hb).2.1 hu
  exact checkedIIa.combine (high_gives _) hi hv
end
end QED.ChainPilot.Marked.Coil.Panel
end
