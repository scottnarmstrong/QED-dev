/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checked assembly of independently computed search subtrees
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink
namespace Search


def child (s : State) (i : ℕ) : State := ((branch s)[i]?).getD initial

/-- Paths are written in reverse so taking a child is a constructor. -/
def fromStart (nf na t : ℕ) : List ℕ → State
  | [] => start nf na t
  | i::p => child (fromStart nf na t p) i

abbrev node := fromStart 1 1 9

def SectionAt (nf na t : ℕ) (p : List ℕ) (i k a : ℕ) := Room
  (fun c => ∃ j, i ≤ j ∧ j < k ∧ Possible nf na (fromStart nf na t (j::p)) c) a

variable {nf na t : ℕ} {p : List ℕ} {i k a b : ℕ}

theorem done (p : List ℕ) (k : ℕ) : SectionAt nf na t p k k 0 :=
  Room.empty fun _ ⟨_,hi,hj,_⟩ => (not_lt_of_ge hi hj)

theorem combine (hi : Span nf na (fromStart nf na t (i::p)) a) (hj : SectionAt nf na t p (i+1) k b) :
    SectionAt nf na t p i k (a+b) := by
  refine Room.join hi hj ?_
  rintro c ⟨j,h₁,h₂,h⟩
  rcases h₁.eq_or_lt with rfl|hlt
  · exact .inl h
  · exact .inr ⟨_,hlt,h₂,h⟩

theorem glue [Rooted nf na] (k : ℕ) (hlen : (branch (fromStart nf na t p)).length = k) (hw : SectionAt nf na t p 0 k a) :
    Span nf na (fromStart nf na t p) a := by
  refine Room.weaken hw ?_
  intro c hc
  obtain ⟨t,ht,h'⟩ := hc.branch_mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
  refine ⟨j,Nat.zero_le _,hlen ▸ hj,?_⟩
  rw [fromStart,child,List.getElem?_eq_getElem hj]
  exact h'

theorem list_bound {k : ℕ} (ht : t ≤ 9) (hw : Span nf na (fromStart nf na t []) k) :
    ∃ l : List Code, l.length ≤ k ∧
      ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Graded.Grading κ),
      IsOnePI C → Graded.gradedOrder κ g = t → signature C g ∈ l := by
  obtain ⟨l,h,hl⟩ := hw
  exact ⟨l,h,fun {N} {κ} C g hc hg =>
    hl _ ⟨N,κ,C,g,_,hc,hg.trans_le ht,by rw [fromStart,← hg]; exact begin_fit C g,rfl⟩⟩

theorem upper {k : ℕ} (hw : Width (node []) k) :
    ∃ l : List Code, l.length ≤ k ∧
      ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      IsOnePI C → Graded.gradedOrder κ g = 9 → signature C g ∈ l :=
  list_bound le_rfl hw

end Search
end Campaign

end
end QED.OrderNine
end
