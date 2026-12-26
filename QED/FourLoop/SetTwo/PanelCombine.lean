/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PanelLabels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Collect both orientations before forming products of renormalized insertions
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

abbrev Link := CVec → Duo → ℂ
def low (U : Device) : Link := fun k a => ∑ i, U (Mixed.first i) k a
def high (U : Device) : Link := fun k a => ∑ i, U (Mixed.second i) k a

def body (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (S : Outer r) (W : Link) (x : E S.s) :=
  ∑ d : Keys S.plain, core P D S.plain p' p t x d *
    ∏ i : Fin r, W (mark P S.plain p' p x i) (d.2 i)

def Gives {β : Type} [Fintype β] (U : Device) (A : β → Fin r → Piece) (W : Link) :=
  ∀ (k : Fin r → CVec) (a : Fin r → Duo),
    (∑ j, ∏ i, U (A j i) (k i) (a i)) = ∏ i, W (k i) (a i)

theorem low_gives (U : Device) : Gives U both (low U) := by
  intro k a
  simp only [both,Fintype.sum_prod_type,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,low,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem high_gives (U : Device) : Gives U single (high U) := by
  intro k a
  simp [single,high]

theorem Gives.body_eq {β : Type} [Fintype β] {U : Device}
    {A : β → Fin r → Piece} {W : Link} (h : Gives U A W)
    (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer r) :
    (fun x => ∑ a, draw P D p' p t U S (A a) x) = body P D p' p t S W := by
  funext x
  unfold draw body
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (_ * ·) (h _ _)
end
end QED.ChainPilot.Marked.Coil.Panel
end
