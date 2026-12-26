/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PanelCombine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integrate each complete product as one function of the outer loop variables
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

variable {W : Link}

def assembledBody (S : ι → Outer r) (P : Params) (D : Ct) (p' p : Vec) (W : Link) :
    Vertex :=
  fun μ => Matrix.of fun i j => (1/I) *
    ∑ k, zeta^(S k).s * ∫ x, body P D p' p (i,j,μ) (S k) W x

def Result (j : Job) (S : ι → Outer r) (P : Params) (D : Ct) (p' p : Vec) (W : Link) :=
  (∀ t i, Integrable (body P D p' p t (S i) W)) ∧
    Approaches (Campaign.raw (lookup roster) j P D p' p) (assembledBody S P D p' p W)

theorem Layout.combine (h : Layout f S A g) (hw : Gives U A W)
    (hi : ∀ n, ∀ H ∈ f n, ∀ t, Integrable (placed P D H p' p t U))
    (hv : Approaches (Campaign.raw (lookup roster) j P D p' p) (substituted U f P D p' p)) :
    Result j S P D p' p W := by
  have hint := h.integrable hi
  constructor
  · intro t i
    rw [← hw.body_eq]
    exact integrable_finsetSum _ (fun a _ => hint t i a)
  · have he : sorted S A P D p' p U = assembledBody S P D p' p W := by
      funext μ
      ext i l
      simp only [sorted,assembledBody,Matrix.of_apply]
      refine congrArg ((1/I) * ·) (Finset.sum_congr rfl fun k _ => ?_)
      rw [← hw.body_eq,integral_finsetSum _ (fun a _ => hint (i,l,μ) k a),Finset.mul_sum]
      rfl
    rwa [h.exact,he] at hv
end
end QED.ChainPilot.Marked.Coil.Panel
end
