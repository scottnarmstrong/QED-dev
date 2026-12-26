/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SearchFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every actual pairing can be exposed by one step of the search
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

variable {nf na N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}
variable {s : State} {u : ℕ → Site N} {x y : Port}

def nextMap (s : State) (u : ℕ → Site N) (t : Site N) (i : ℕ) :=
  if i = s.n+1 then t else u i

variable {t : Site N}

theorem next_old {i : ℕ} (h : i ≤ s.n) : nextMap s u t i = u i :=
  ite_eq_right (by omega)

theorem next_new : nextMap s u t (s.n+1) = t := ite_eq_left rfl

theorem next_pin (hx : x.1 ≤ s.n) : pin (nextMap s u t) x = pin u x :=
  Prod.ext (next_old hx) rfl

theorem next_seen (k : SortKey) :
    seen (extend s k) (nextMap s u t) = insert t (seen s u) := by
  ext a
  rw [seen_iff,Finset.mem_insert,seen_iff]
  change (∃ i ≤ s.n+1, nextMap s u t i = a) ↔ _
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hi' : i = s.n+1
    · exact .inl (hi' ▸ next_new)
    · exact .inr ⟨i,by omega,(next_old (by omega)).symm⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨s.n+1,le_rfl,next_new⟩
    · exact ⟨i,by omega,next_old hi⟩

namespace Fits
variable (h : Fits C g s u)
include h

theorem open_at (hx : x.1 = s.n+1) : ¬fixed s x := by
  rintro ⟨e,he,h'⟩
  obtain ⟨h₁,h₂,_⟩ := h.sound e he
  rcases h' with rfl|rfl <;> omega

theorem extend_fit (hg : Graded.gradedOrder κ g ≤ 9) (ht : t ∉ seen s u) :
    Fits C g (extend s (tag g t)) (nextMap s u t) := by
  have old_ne (i) (hi : i ≤ s.n) : u i ≠ t := fun e => ht (seen_iff.mpr ⟨i,hi,e⟩)
  constructor
  · exact (next_old (Nat.zero_le _)).trans h.base
  · intro i hi j hj he
    change i ≤ s.n+1 at hi
    change j ≤ s.n+1 at hj
    rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
    · rfl
    · rw [next_new,next_old (Nat.le_of_lt_succ hj)] at he
      exact (old_ne j (by omega) he.symm).elim
    · rw [next_new,next_old (Nat.le_of_lt_succ hi)] at he
      exact (old_ne i (by omega) he).elim
    · rw [next_old (Nat.le_of_lt_succ hi),next_old (Nat.le_of_lt_succ hj)] at he
      exact h.inj _ (by omega) _ (by omega) he
  · intro i hi
    change i ≤ s.n+1 at hi
    simp only [extend,nextMap]
    split
    · rfl
    · exact h.tags _ (by omega)
  · rw [next_seen,Finset.sum_insert ht]
    change _ + (s.remaining - cost g t) = 1 + Graded.gradedOrder κ g
    have hh := h.money
    have hc := (h.capacity hg ht).1
    omega
  · rintro ⟨i,j⟩
    have hh := h.free (i,j)
    change (i,j) ∈ (List.map _ _ ++ s.todo) ↔ i ≤ s.n+1 ∧ _ ∧ ¬fixed s (i,j)
    simp only [List.mem_append,List.mem_map,Prod.mk.injEq,hh]
    by_cases hi : i = s.n+1
    · subst i
      have no := h.open_at (x:=(s.n+1,j)) rfl
      have hn : t ≠ none := by rintro rfl; exact ht h.exterior
      simp [pin,next_new,Live,tag,no,hn]
    · have hm : nextMap s u t i = u i := ite_eq_right hi
      simp [pin,hm,Ne.symm hi]
      omega
  · intro e he
    obtain ⟨h₁,h₂,hw⟩ := h.sound e he
    rw [next_pin h₁,next_pin h₂]
    exact ⟨Nat.le_succ_of_le h₁,Nat.le_succ_of_le h₂,hw⟩

theorem step [Rooted nf na] (ha : ExternalsAttached C) (hg : Graded.gradedOrder κ g ≤ 9)
    (hx : x ∈ s.todo) : ∃ s' ∈ branchAt s x, ∃ u', Fits C g s' u' := by
  obtain ⟨hi,hl,hf⟩ := (h.free x).mp hx
  obtain ⟨⟨t,b⟩,hw⟩ := pair_up C hl
  by_cases ht : t ∈ seen s u
  · obtain ⟨i,hi',rfl⟩ := seen_iff.mp ht
    have hy := h.discover (y:=(i,b)) hx hi' hw
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨(i,b),List.mem_filter.mpr
      ⟨hy,h.old_ok ha hx hy hw⟩,rfl⟩),u,h.pair hx hy hw⟩
  · have h' := h.extend_fit hg ht
    have hx' : x ∈ (extend s (tag g t)).todo := List.mem_append_right _ hx
    have hw' : Wire C (pin (nextMap s u t) x) (pin (nextMap s u t) (s.n+1,b)) := by
      rw [next_pin hi]
      simpa only [pin,next_new] using hw
    have hy := h'.discover (y:=(s.n+1,b)) hx' le_rfl hw'
    have hc := h.capacity hg ht
    have hb : (tag g t,b) ∈ fresh x.2 s.remaining := by
      apply List.mem_flatMap.mpr
      refine ⟨tag g t,candidate (hc.1.trans hc.2),?_⟩
      rw [ite_eq_left (show (tag g t).2 ≤ s.remaining from hc.1)]
      have hn : t ≠ none := by rintro rfl; exact ht h.exterior
      refine List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨?_,hw.kind_ok⟩,rfl⟩
      simpa [Live,hn,tag] using hw.valid
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,hb,rfl⟩),_,h'.pair hx' hy hw'⟩

end Fits

end Search
end Campaign

end
end QED.OrderNine
end
