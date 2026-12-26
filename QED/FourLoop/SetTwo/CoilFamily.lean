/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilCriteria
public import QED.FourLoop.PowerCounting.BendList
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite certificate and absolute-integral formula for a whole signed block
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

open OrderNine.Campaign

theorem packed {es : List (Entry N)} {hs : List Host} (h : List.Forall₂ Routed es hs)
    {H : Host} (he : H ∈ hs) : ∃ e, Routed (N:=N) e H := by
  induction h with
  | nil => cases he
  | cons a _ ih =>
    rcases List.mem_cons.mp he with rfl|k
    · exact ⟨_,a⟩
    exact ih k

def signed (f : ℕ → List Host) (P : Params) (D : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => (1/I) * ∑ n ∈ Finset.range 10,
    ((f n).map (fun H => atZero P D H p' p (i,j,μ) (shift P H))).sum

def Done (j : Job) (T : Roster) (f : ℕ → List Host) (P : Params) (D : Ct) (p' p : Vec) :=
  (∀ n, ∀ H ∈ f n, Tidy H ∧ Works P D p' p H) ∧
  Approaches (Campaign.raw (lookup T) j P D p' p) (signed f P D p' p)

theorem all {j : Job} {T : Roster} {f : ℕ → List Host}
    (hr : ∀ n, Pack j (T.rows n) (f n))
    (he : Campaign.raw (lookup T) j = family f)
    (ht : ∀ n, ((f n).all fun H => decide (Tidy H)) = true)
    (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Done j T f P D p' p := by
  have hh (n) (H : Host) (h : H ∈ f n) : Tidy H ∧ Works P D p' p H := by
    have ht' : Tidy H := of_decide_eq_true (List.all_eq_true.mp (ht n) H h)
    obtain ⟨e,he'⟩ := packed (hr n) h
    exact ⟨ht',ht'.works he' hp hd hb⟩
  refine ⟨hh,?_⟩
  rw [he]
  intro μ i j
  simp only [family,signed,Matrix.of_apply]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun n _ => ?_)
  exact tendsto_list _ _ _ (fun H h => ((hh n H h).2 (i,j,μ)).2)
end
end QED.ChainPilot.Marked.Coil
end
