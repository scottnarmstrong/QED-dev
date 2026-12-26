/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeResult
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The open tensor and mark labels determine every substituted integrand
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

/-- Retain the exterior electron chain and all ports but drop the
polarization loop variables. The number of insertions is fixed. -/
structure Outer (r : ℕ) where
  m : ℕ
  b : ℕ
  w : ℕ
  s : ℕ
  rule : Fin (m+1) → Rule b
  probe : Fin (m+1)
  start : Fin w → Tip b r
  stop : Fin w → Tip b r
  electron : Fin m → Linear s
  light : Fin w → Linear s
  feed : Fin r → Linear s
  deriving DecidableEq

structure Picture where
  r : ℕ
  outside : Outer r
  parts : Fin r → Piece
  deriving DecidableEq

def restrict (H : Host) (a : Linear H.l) : Linear H.s :=
  fun j => a (Sum.map H.mainLoop id j)

abbrev outside (H : Host) : Outer H.r :=
  ⟨H.m,H.b,H.w,H.s,H.rule,H.probe,H.start,H.stop,
    restrict H ∘ H.electron,restrict H ∘ H.light,restrict H ∘ H.feed⟩

def picture (H : Host) : Picture := ⟨H.r,outside H,H.A⟩

abbrev Outer.plain (S : Outer r) : Host :=
  ⟨S.m,S.b,S.w,r,S.s,S.s,fun _ => .tree 0 0,S.rule,S.probe,S.start,S.stop,
    S.electron,S.light,S.feed,id,fun _ i => i.elim0⟩

def draw (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (U : Device)
    (S : Outer r) (a : Fin r → Piece) (x : E S.s) :=
  ∑ d : Keys S.plain, core P D S.plain p' p t x d *
    ∏ i, U (a i) (mark P S.plain p' p x i) (d.2 i)

theorem exterior (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (U : Device) :
    placed P D H p' p t U = draw P D p' p t U (outside H) H.A := by
  have he (d : Keys H) (i : Tip H.b H.r) :
      atTip d i = atTip (H:=(outside H).plain) d i := by
    cases i <;> rfl
  funext x
  simp only [placed,draw,core,he]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel
end
