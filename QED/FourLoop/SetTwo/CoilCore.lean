/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilSeparate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A dimension-independent outer tensor, with an arbitrary inner factor at each mark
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

def mainLine (P : Params) (s : ℕ) (x : E s) := point (fun _ => -delta P) x

def line (P : Params) (H : Host) (p' p : Vec) (x : E H.s) (a : Linear H.l) :=
  onMain H p' p (mainLine P H.s x) a

def source (P : Params) (H : Host) (p' p : Vec) (x : E H.s) : Fin (H.m+1) → CVec :=
  Fin.cons (cv p) (fun j => line P H p' p x (H.electron j))

def core (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (x : E H.s) (d : Keys H) :=
  Mixed.norm H.s * ∑ y : Spin H,
    (∏ i, event P D (.inl 0) (fun a => a.elim t.2.2 d.1) (source P H p' p x i)
      ((Fin.snoc y.1 t.1 : Fin (H.m+1) → Id) i) ((Fin.cons t.2.1 y.2 : Fin (H.m+1) → Id) i)
        (H.rule i)) *
    (∏ i, electron P.m (line P H p' p x (H.electron i)) (y.2 i) (y.1 i)) *
      ∏ i, wire P (line P H p' p x (H.light i)) (atTip d (H.start i)) (atTip d (H.stop i))

def mark (P : Params) (H : Host) (p' p : Vec) (x : E H.s) (i : Fin H.r) :=
  line P H p' p x (H.feed i)

def bead (P : Params) (D : Ct) (A : Piece) (k : CVec) (a : Duo) (y : E A.d) :=
  I * insert P D A k (zero A.d y) a

def separate (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (y : Bundle H) :=
  ∑ d, core P D H p' p t y.1 d *
    ∏ i, bead P D (H.A i) (mark P H p' p y.1 i) (d.2 i) (y.2 i)

variable (s : Function.Bijective (branches H)) (h : Tidy H) (P : Params) (D : Ct)
    (p' p : Vec) (t : Ends) (y : Bundle H)
include h

theorem core_eq (d : Keys H) :
    body P D H p' p (w P H (scatter s y)) t d = core P D H p' p t y.1 d := by
  have e (i) := reduce_row s P h p' p y (h.1 i).2
  have g (i) := reduce_row s P h p' p y (h.2.1 i).2
  simp only [body,chain,arrives,e,g,core,source,line,mainLine]

theorem split :
    full P D H p' p t (w P H (scatter s y)) = separate P D H p' p t y := by
  have e (i) := reduce_row s P h p' p y (h.2.2.1 i).1
  simp only [full,core_eq s h,carry,e,inner_loop s P h,separate,mark,line,mainLine,bead]
end
end QED.ChainPilot.Marked.Coil
end
