/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchSame
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition of upper bounds and finite certificates for the search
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


def Possible (nf na : ℕ) (s : State) (c : Code) : Prop :=
  ∃ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction nf na κ)
    (g : Graded.Grading κ) (u : ℕ → Site N), IsOnePI C ∧ Graded.gradedOrder κ g ≤ 9 ∧
      Fits C g s u ∧ signature C g = c

def Room (P : Code → Prop) (k : ℕ) :=
  ∃ l : List Code, l.length ≤ k ∧ ∀ c, P c → c ∈ l

def Span (nf na : ℕ) (s : State) := Room (Possible nf na s)

abbrev Width := Span 1 1

variable {s : State} {c d : Code} {a b : ℕ} {P Q R : Code → Prop}

variable {nf na : ℕ} [Rooted nf na]

theorem Possible.advance (h : Possible nf na s c) {x : Port} (hx : x ∈ s.todo) :
    ∃ s' ∈ branchAt s x, Possible nf na s' c := by
  obtain ⟨N,κ,C,g,u,hc,hg,h,rfl⟩ := h
  obtain ⟨s',hs',u',h'⟩ := h.step hc.1 hg hx
  exact ⟨s',hs',N,κ,C,g,u',hc,hg,h',rfl⟩

theorem Possible.branch_mem (h : Possible nf na s c) : ∃ t ∈ branch s, Possible nf na t c := by
  rw [branch]
  cases hs : s.todo with
  | nil => exact ⟨s,List.mem_singleton_self _,h⟩
  | cons x xs => exact h.advance (by rw [hs]; exact List.mem_cons_self)

theorem Possible.exhaust (h : Possible nf na s c) (m : ℕ) :
    ∃ t ∈ leaves m s, Possible nf na t c := by
  induction m generalizing s with
  | zero => exact ⟨s,List.mem_singleton_self _,h⟩
  | succ m ih =>
    rw [leaves]
    cases hs : s.todo with
    | nil =>
      have he : s.remaining = 0 := by
        obtain ⟨N,κ,C,g,u,hc,hg,hf,_⟩ := h
        exact hf.spent hs hc
      rw [ite_eq_left he]
      exact ⟨s,List.mem_singleton_self _,h⟩
    | cons x xs =>
      obtain ⟨t,ht,h'⟩ := h.advance (x:=x) (by rw [hs]; exact List.mem_cons_self)
      obtain ⟨l,hl,hl'⟩ := ih h'
      exact ⟨l,List.mem_flatMap.mpr ⟨t,ht,hl⟩,hl'⟩

theorem Possible.only (h : Possible nf na s c) (h' : Possible nf na s d) (hz : s.todo = []) :
    c = d := by
  obtain ⟨N,κ,C,g,u,hc,_,hf,rfl⟩ := h
  obtain ⟨M,κ',D,g',u',hd,_,hf',rfl⟩ := h'
  have ee : N = M := (hf.count hz hc).symm.trans (hf'.count hz hd)
  subst M
  exact hf.same hf' hz hc

theorem Room.empty (h : ∀ c, ¬P c) : Room P a :=
  ⟨[],Nat.zero_le _,fun c hc => (h c hc).elim⟩

theorem Room.join (hp : Room P a) (hq : Room Q b) (h : ∀ c, R c → P c ∨ Q c) :
    Room R (a+b) := by
  obtain ⟨l,hl,hl'⟩ := hp
  obtain ⟨k,hk,hk'⟩ := hq
  exact ⟨l++k,by rw [List.length_append]; exact Nat.add_le_add hl hk,
    fun c hc => List.mem_append.mpr ((h c hc).imp (hl' c) (hk' c))⟩

theorem Room.weaken (hp : Room P a) (h : ∀ c, Q c → P c) : Room Q a := by
  obtain ⟨l,hl,hl'⟩ := hp
  exact ⟨l,hl,fun c hc => hl' c (h c hc)⟩

theorem leaf {m : ℕ} (h : pointCost s m < 4265) : Span nf na s (pointCost s m) := by
  by_cases hx : ∃ c, Possible nf na s c
  · obtain ⟨c,hc⟩ := hx
    have hz : s.todo = [] := by
      by_contra hn
      simp [pointCost,hn] at h
    refine ⟨[c],?_,fun d hd => List.mem_singleton.mpr (hd.only hc hz)⟩
    obtain ⟨N,κ,C,g,u,hw,_,hf,_⟩ := hc
    simp [pointCost,hz,hf.no_cut hz hw m]
  · exact Room.empty (not_exists.mp hx)

theorem bill_bound {ss : List State} {ms : List ℕ} (h : bill ss ms < 4265) :
    Room (fun c => ∃ s ∈ ss, Possible nf na s c) (bill ss ms) := by
  induction ss generalizing ms with
  | nil => exact Room.empty (by simp)
  | cons s ss ih =>
    cases ms with
    | nil => simp [bill] at h
    | cons m ms =>
      rw [bill] at h ⊢
      refine Room.join (leaf (nf:=nf) (na:=na) (s:=s) (m:=m) (by omega)) (ih (ms:=ms) (by omega)) ?_
      rintro c ⟨t,ht,h'⟩
      rcases List.mem_cons.mp ht with rfl|ht
      · exact .inl h'
      · exact .inr ⟨_,ht,h'⟩

theorem from_bill (m : ℕ) (masks : List ℕ)
    (h : bill (leaves m s) masks = a ∧ a < 4265) : Span nf na s a := by
  rw [← h.1]
  exact (bill_bound (nf:=nf) (na:=na) (h.1.symm ▸ h.2)).weaken fun _ hc => hc.exhaust m

end Search
end Campaign

end
end QED.OrderNine
end
