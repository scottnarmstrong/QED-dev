/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryJoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Single-port contraction and exact match to the one-mass kernel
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
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}

def expand (C : Plate n a 0) : Outer 1 where
  m := n
  b := a
  w := 2
  s := 1
  rule := C.rule
  probe := C.probe
  start := ![.inl C.a,.inr (0,1)]
  stop := ![.inr (0,0),.inl C.b]
  electron := C.row
  light := ![-basis (.inl C.j),-basis (.inl C.j)]
  feed := ![basis (.inl C.j)]

def singlePort : Duo ≃ (Fin 1 → Duo) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext i;fin_cases i;rfl

variable (C : Plate n a 0) (P : Params) (D : Ct) (p' p : Vec) (t : Ends)

theorem join (x : E 1) (l : Fin a → Mixed.Id) :
    let w := mainLine P 1 x
    (∑ d, linkVal P p' p (expand C) x (l,d) *
      ∏ i, Photon.plain P (mark P (expand C).plain p' p x i) (d i)) =
      singly P 0 (w C.j) (l C.a) (l C.b) := by
  intro w
  have h₀ : mark P (expand C).plain p' p x 0 = w C.j :=
    Photon.feed_eq (S:=expand C) (j:=C.j) P p' p x 0 rfl
  rw [← once_eq,once,← singlePort.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_unique,show (default : Fin 1) = 0 from rfl,h₀]
  unfold linkVal expand
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Plate.photon_row,connect]
  rfl

theorem compress (x : E 1) :
    body P D p' p t (expand C) (Photon.plain P) x =
      C.first P D p' p t 0 (mainLine P 1 x) := by
  rw [separate_body P D p' p t (expand C) (Photon.plain P) x,Plate.first]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => ?_)
  erw [Plate.spectators,Fintype.prod_empty,one_mul]
  exact congrArg (C.spin P D p' p t 0 (mainLine P 1 x) l * ·) (join C P p' p x l)
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
