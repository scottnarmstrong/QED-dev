/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilBand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integer-only certificate for the common host shift and the independent fibers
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

def outerRow (H : Host) (a : Linear H.l) :=
  ∀ i j, a (.inl (H.localLoop i j)) = 0

instance (H : Host) (a : Linear H.l) : Decidable (outerRow H a) := by
  unfold outerRow; infer_instance

def Tidy (H : Host) : Prop :=
  (∀ i, supported H.s (H.electron i) ∧ outerRow H (H.electron i)) ∧
  (∀ i, floating H.s (H.light i) ∧ outerRow H (H.light i)) ∧
  (∀ i, outerRow H (H.feed i) ∧
    (∀ j, floating H.s (pF (H:=H) (.inr ⟨i,j⟩))) ∧
    (∀ j, floating H.s (pG (H:=H) (.inr ⟨i,j⟩)))) ∧
  (∀ i, (H.mainLoop i).val < H.s) ∧
  (∀ i j, H.s ≤ (H.localLoop i j).val)

instance (H : Host) : Decidable (Tidy H) := by
  unfold Tidy; infer_instance

theorem Tidy.fits (h : Tidy H) (hp : Regulated P) (hb : band P p' p) :
    Fits P H p' p (shift P H) := by
  constructor
  · rintro (i|⟨i,j⟩)
    · exact strong hp hb (h.1 i).1
    exact (weak (H:=H) hp p' p ((h.2.2.1 i).2.1 j)).trans_le (min_le_left _ _)
  · rintro (i|⟨i,j⟩)
    · exact (weak (H:=H) hp p' p (h.2.1 i).1).trans_le (min_le_right _ _)
    exact (weak (H:=H) hp p' p ((h.2.2.1 i).2.2 j)).trans_le (min_le_right _ _)

def Works (P : Params) (D : Ct) (p' p : Vec) (H : Host) :=
  ∀ t, Integrable (full P D H p' p t ∘ point (shift P H)) ∧
    Tendsto (fun ε => term {P with ε} D p' p t H) (𝓝[>] 0)
      (𝓝 (atZero P D H p' p t (shift P H)))

open OrderNine.Campaign

theorem Tidy.works {e : Entry N} (h : Tidy H) (he : Routed e H)
    (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Works P D p' p H :=
  graph he (h.fits hp hb) hp hd
end
end QED.ChainPilot.Marked.Coil
end
