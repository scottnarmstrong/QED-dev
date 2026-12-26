/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryLayout
public import QED.FourLoop.SetTwo.SolitaryContour
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The single-photon panels sum to the actual signed share at positive prescription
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

local instance digit_equality : DecidableEq Digit := by
  letI : DecidableEq (List (ℕ × ℕ) × List (ℕ × ℕ)) := inferInstance
  infer_instance

theorem keys_match (n : ℕ) :
    ((bills n).map Core.key).Perm ((items n).map Core.key) := by
  by_cases h : n < 7
  · interval_cases n <;> decide +kernel
  have he : items n = [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [Nat.add_comm]
    rfl
  have ha : ∀ c ∈ Spectator.targets, c.size ≤ 6 := by decide +kernel
  have hb : bills n = [] := by
    refine List.filter_eq_nil_iff.mpr fun c hc hn => ?_
    have hx := ha c hc
    have := beq_iff_eq.mp hn
    omega
  rw [he,hb]

theorem find (n : ℕ) (h : H ∈ hosts n) : ∃ c, Path c H := by
  have hb {cs : List Core} {hs : List Host} (hr : List.Forall₂ Path cs hs)
      (hh : H ∈ hs) : ∃ c, Path c H := by
    induction hr with
    | nil => cases hh
    | cons a _ ih =>
      rcases List.mem_cons.mp hh with rfl|k
      · exact ⟨_,a⟩
      exact ih k
  exact hb (ready n) h

variable (P : Params) (D : Ct) (p' p : Vec) (t : Ends)

theorem match_price (n : ℕ) :
    ((bills n).map (price P p' p t.2.2 t.1 t.2.1 D)).sum =
      ((hosts n).map (term P (Spectator.offset P D) p' p t)).sum := by
  rw [Source.Reduction.total_key (f:=price P p' p t.2.2 t.1 t.2.1 D)
    (fun a b he => VertexReduction.same P D _ _ _ _ _ a.valid b he) (keys_match n)]
  suffices ∀ {cs hs}, List.Forall₂ Path cs hs →
      cs.map (price P p' p t.2.2 t.1 t.2.1 D) =
        hs.map (term P (Spectator.offset P D) p' p t) by rw [this (ready n)]
  intro cs hs hr
  induction hr with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.map_cons,a.read,ih]

theorem positive (ε : ℝ) :
    Spectator.borrowed P D p' p ε t.2.2 t.1 t.2.1 =
    (1/I) * ∑ n ∈ Finset.range 10,
      ((hosts n).map (term {P with ε} (Spectator.offset P D) p' p t)).sum := by
  change Spectator.atPoint {P with ε} (Spectator.offset {P with ε} D) p' p _ _ _ = _
  rw [← Spectator.chunk_eq,Spectator.chunk,← Spectator.sum]
  exact congrArg ((1/I)*·) (Finset.sum_congr rfl fun n _ => match_price _ D p' p t n)
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
