/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PanelTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Preserve absolute integrability and exact values through the table equality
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
variable {j : Job} {f : ℕ → List Host}
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
variable {S : ι → Outer r} {A : β → Fin r → Piece} {g : ℕ → List (ι × β)}
variable {U : Device} {t : Ends}

def finite (P : Params) (D : Ct) (p' p : Vec) (U : Device) (t : Ends) (e : Picture) :=
  Integrable (draw P D p' p t U e.outside e.parts)

def value (P : Params) (D : Ct) (p' p : Vec) (U : Device) (t : Ends) (e : Picture) :=
  zeta^e.outside.s * ∫ x, draw P D p' p t U e.outside e.parts x

def sorted (S : ι → Outer r) (A : β → Fin r → Piece)
    (P : Params) (D : Ct) (p' p : Vec) (U : Device) : Vertex :=
  fun μ => Matrix.of fun i j => (1/I) *
    ∑ k, ∑ a, value P D p' p U (i,j,μ) (entry S A (k,a))

theorem Layout.integrable (h : Layout f S A g)
    (hi : ∀ n, ∀ H ∈ f n, ∀ t, Integrable (placed P D H p' p t U))
    (t : Ends) (i : ι) (a : β) : Integrable (draw P D p' p t U (S i) (A a)) := by
  obtain ⟨n,H,hh,he⟩ := h.covers i a
  change finite P D p' p U t (entry S A (i,a))
  rw [← he]
  have hH := hi n H hh t
  rw [exterior] at hH
  exact hH

theorem Layout.exact (h : Layout f S A g) (P : Params) (D : Ct) (p' p : Vec) (U : Device) :
    substituted U f P D p' p = sorted S A P D p' p U := by
  funext μ
  ext i k
  simp only [substituted,sorted,Matrix.of_apply,exterior]
  exact congrArg ((1/I) * ·) (h.sum (value P D p' p U (i,k,μ)))
end
end QED.ChainPilot.Marked.Coil.Panel
end
