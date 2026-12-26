/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Custom contours for the lowered grade and arbitrarily shifted charge and mass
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

open QED.ChainProof.SetANest

theorem Path.works (h : Path c H) (hp : Regulated P) (hd : Uniform (flavors P) D 2)
    (hb : band P p' p) : Works P D p' p H := by
  intro t
  have hs := h.tidy.fits hp hb
  obtain ⟨X,hv,hw,hc,hi⟩ := h.matchRows
  have he (ε : ℝ) (x : PowerCounting.Loops H.l) :=
    hv.integrand hw {P with ε} D p' p t x
  have hu : Shared (flavors P) D (0 : Grading c.row.kinds) c.row.rep :=
    sufficient _ _ hd c.valid (.inl ⟨by decide,lt_of_le_of_lt h.count (by decide)⟩)
  have hL := custom hp (.of_one c.valid (by decide))
    hu hv.loops (tags t) hi.unit (hv.mom p' p) (hv.conserved hc p' p)
    (r:=offset X p' p) (hv.map p' p) (hs.on_graph hv) he (full_test hs hp D t)
  refine ⟨hL.1,hL.2.congr' (Eventually.of_forall fun ε => ?_)⟩
  exact hv.value hw hc hi {P with ε} D p' p t

theorem Path.read (h : Path c H) (P : Params) (D : Ct) (p' p : Vec) (t : Ends) :
    price P p' p t.2.2 t.1 t.2.1 D c = term P (Spectator.offset P D) p' p t H := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h.matchRows
  have hg : c.row = ⟨c.row.kinds,c.row.rep,up c.row.kinds⟩ :=
    congrArg (fun g => RepC.mk c.row.kinds c.row.rep g) h.grade
  rw [price,hg,Spectator.lower_row]
  exact hv.value hw hc hi P (Spectator.offset P D) p' p t
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
