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
# Expose finite momentum coordinates for definitional equality of tables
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

def tab {α : Type} : {n : ℕ} → (Fin n → α) → Fin n → α
  | 0, _ => Fin.elim0
  | _+1, f => Fin.cons (f 0) (tab (Fin.tail f))

theorem tab_eq {α : Type} {n : ℕ} (f : Fin n → α) : tab f = f := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    rw [tab,ih]
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]

def literal {s : ℕ} (a : Linear s) : Linear s :=
  Sum.elim (tab (fun i => a (.inl i))) (fun b => if b then a (.inr true) else a (.inr false))

theorem literal_eq {s : ℕ} (a : Linear s) : literal a = a := by
  funext i
  rcases i with i|(_|_) <;> simp [literal,tab_eq]

def normalize (e : Picture) : Picture :=
  let S := e.outside
  ⟨e.r,{S with electron := tab (fun i => literal (S.electron i))
               light := tab (fun i => literal (S.light i))
               feed := tab (fun i => literal (S.feed i))},tab e.parts⟩

theorem normalized (e : Picture) : normalize e = e := by
  simp only [normalize,tab_eq,literal_eq]

theorem confirm {s t : List Picture} (h : s.map normalize = t.map normalize) :
    s = t := by
  simpa only [show normalize = id from funext normalized,List.map_id_fun,id_eq] using h
end
end QED.ChainPilot.Marked.Coil.Panel
end
