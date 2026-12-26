/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripScope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Route the shared lower graphs by their original family
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


abbrev Ticket := Job × Request

def flagged (n : ℕ) := (roster.rows n).filter (fun e => marked e.row)

def Tracks (n : ℕ) (s : List Ticket) :=
  (flagged n).map Campaign.Entry.job = s.map Prod.fst ∧
    s.map Prod.snd = (requests n).drop ((requests n).length - s.length)

instance (n : ℕ) (s : List Ticket) : Decidable (Tracks n s) := by unfold Tracks; infer_instance

theorem tracks_large (n : ℕ) (h : 8 ≤ n) (ht : n < 10) : Tracks n [] := by
  have he : flagged n = [] := by
    rw [flagged,List.filter_eq_nil_iff]
    intro e _ hc
    obtain ⟨i,hi⟩ := (marked_iff e.row).mp hc
    have hp := space e.row.grad hi
    rw [e.degree] at hp
    omega
  simp [Tracks,he]

def invoice (s : List Ticket) (j : Job) :=
  (s.filter (fun t => decide (t.1 = j))).map Prod.snd

theorem sublist {α β γ : Type} {a : List α} {b : List β}
    {u : α → Job} {v : β → Job} {f : α → γ} {g : β → γ}
    (h : a.map u = b.map v) (he : a.map f = b.map g) (j : Job) :
    (a.filter fun e => decide (u e = j)).map f =
    (b.filter fun e => decide (v e = j)).map g := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hx,hy⟩ := List.cons.inj h
      obtain ⟨hf,hg⟩ := List.cons.inj he
      by_cases hq : v y = j <;> simp [hx,hf,hq,ih hy hg]

def byJob (j : Job) (n : ℕ) := ((only roster j).rows n).map Campaign.Entry.row

theorem tracked {s : List Ticket} (hn : N < 10) (hs : Tracks N s) (j : Job) :
    ((byJob j N).filter marked).map identify = (invoice s j).map (ref basisAt) := by
  have hx := verified N hn
  let l := (OpenCatalogue.entries 9 N ++ pairRows N).filter marked
  have hf : (survivors roster N).filter marked = l ++ (flagged N).map Campaign.Entry.row := by
    simp only [l,survivors,closedRows,flagged,List.filter_append,List.append_assoc,List.filter_map,
      Function.comp_def]
  rw [hf,List.map_append,List.map_map] at hx
  have hsize := congrArg List.length hx
  have hlen := congrArg List.length hs.1
  simp only [List.length_append,List.length_map] at hsize hlen
  have he : (flagged N).map (identify ∘ Campaign.Entry.row) =
      s.map (ref basisAt ∘ Prod.snd) := by
    conv_rhs => rw [← List.map_map,hs.2,List.map_drop,←hx]
    rw [
      show (requests N).length - s.length = (l.map identify).length by
        rw [List.length_map]; omega,List.drop_left]
  have ht := sublist hs.1 he j
  simpa only [byJob,only,invoice,flagged,List.filter_map,List.map_map,List.filter_filter,
    Bool.and_comm,Function.comp_def] using ht

end
end QED.OrderNine.Campaign.Charge
end
