/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilFull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Prescription-free representation of any routed entry with admissible shifts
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

open OrderNine.Campaign QED.ChainProof.SetANest
variable {b : Times H.l} {e : Entry N}

def tags (t : Ends) : Pins 1 1 := (fun _ => t.1,fun _ => t.2.1,fun _ => t.2.2)

def atZero (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (b : Times H.l) :=
  zeta^H.l * ∫ x, full P D H p' p t (point b x)

theorem graph (h : Routed e H) (hs : Fits P H p' p b) (hp : Regulated P)
    (hd : OrderNine.lower P D) (t : Ends) :
    Integrable (full P D H p' p t ∘ point b) ∧
    Tendsto (fun ε => term {P with ε} D p' p t H) (𝓝[>] 0) (𝓝 (atZero P D H p' p t b)) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have he (ε : ℝ) (x : PowerCounting.Loops H.l) :=
    hv.integrand hw {P with ε} D p' p t x
  have hL := custom hp (.of_one e.irreducible (by decide))
    (ninth hd e.irreducible (by decide) e.degree.le _) hv.loops (tags t)
    hi.unit (hv.mom p' p) (hv.conserved hc p' p)
    (r:=offset X p' p) (hv.map p' p) (hs.on_graph hv) he (full_test hs hp D t)
  refine ⟨hL.1,hL.2.congr' (Eventually.of_forall fun ε => ?_)⟩
  exact hv.value hw hc hi {P with ε} D p' p t
end
end QED.ChainPilot.Marked.Coil
end
