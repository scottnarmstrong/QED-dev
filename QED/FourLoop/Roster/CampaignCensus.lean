/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignLive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching a verified lower count to an independent search bound proves completeness
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- The lower count depends only on genuine, distinct graph witnesses.
In particular the program producing those rows need not be exhaustive. -/
structure Witnesses where
  ledger : Roster
  oddRows : ∀ N, List (Reversed N)
  old : ∀ N, N < 10 → (earlier N).Nodup
  distinct : ∀ N, (((oddRows N).map Reversed.row).map code).Nodup

namespace Witnesses

variable (W : Witnesses) {R : RepC N} {g : Graded.Grading κ}

def rows (N : ℕ) := survivors W.ledger N ++ (W.oddRows N).map Reversed.row
def keys (N : ℕ) := (W.rows N).map code
def allKeys := (List.range 10).flatMap W.keys

theorem genuine (hn : N < 10) (hr : R ∈ W.rows N) : Genuine R := by
  rcases List.mem_append.mp hr with h|h
  · exact (surviving _ hn h).1
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact ⟨e.irreducible,e.degree⟩

theorem sound (hn : N < 10) {c : Code} (hc : c ∈ W.keys N) :
    c.length = N ∧ ∃ r : RepC N, Genuine r ∧ c = code r := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  have hg := W.genuine hn hr
  exact ⟨by rw [code,signature,List.length_map,full hg.1],r,hg,rfl⟩

theorem rejected (hi : IsOnePI C)
    (hm : signature C g ∈ ((W.oddRows N).map Reversed.row).map code) : HasOddCycle C := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨π,hκ,hh,_⟩ := (identifies e.irreducible hi).mp he
  rw [hh]
  exact odd_relabel π hκ (odd_iff.mpr e.discarded)

theorem by_size (hn : N < 10) : (W.keys N).Nodup := by
  rw [keys,rows,List.map_append,List.nodup_append]
  refine ⟨live_distinct W.ledger hn (W.old _ hn),W.distinct _,?_⟩
  intro a ha b hb hab
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  rw [hab] at ha
  exact even_live W.ledger hn e.irreducible ha (odd_iff.mpr e.discarded)

theorem nodup : W.allKeys.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ hn => W.by_size (List.mem_range.mp hn),?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  rw [List.length_range] at hi hj
  change List.Disjoint (W.keys _) (W.keys _)
  rw [List.getElem_range,List.getElem_range]
  intro c hc hd
  exact (Nat.ne_of_lt h) ((W.sound hi hc).1.symm.trans (W.sound hj hd).1)

def AllIn (l : List Code) := ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (g : Graded.Grading κ),
    IsOnePI C → Graded.gradedOrder κ g = 9 → signature C g ∈ l

theorem covers {l : List Code} (h : AllIn l) (hl : l.length ≤ W.allKeys.length) :
    AllIn W.allKeys := by
  have hs : W.allKeys ⊆ l := by
    intro a ha
    obtain ⟨n,hn,hc⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,r,hr,rfl⟩ := W.sound (List.mem_range.mp hn) hc
    exact h _ _ hr.1 hr.2
  have hp := (W.nodup.subperm hs).perm_of_length_le hl
  exact fun {_ _} _ _ hi hg => hp.symm.subset (h _ _ hi hg)

theorem locate (hw : AllIn W.allKeys) (hi : IsOnePI C) (hg : Graded.gradedOrder κ g = 9) :
    N < 10 ∧ signature C g ∈ W.keys N := by
  obtain ⟨m,hm,hh⟩ := List.mem_flatMap.mp (hw C g hi hg)
  have ht := List.mem_range.mp hm
  have he : N = m := by
    have he := (W.sound ht hh).1
    rwa [signature,List.length_map,full hi] at he
  subst m
  exact ⟨ht,hh⟩

theorem survives_iff (hw : AllIn W.allKeys) (hi : IsOnePI C)
    (hg : Graded.gradedOrder κ g = 9) :
    ¬ HasOddCycle C ↔ signature C g ∈ (survivors W.ledger N).map code := by
  obtain ⟨hn,hm⟩ := W.locate hw hi hg
  rw [keys,rows,List.map_append,List.mem_append] at hm
  exact ⟨fun h => hm.resolve_right fun ht => h (W.rejected hi ht),even_live _ hn hi⟩

theorem exhaustive (hw : AllIn W.allKeys) : Exhaustive (lookup W.ledger) := by
  apply (covered_iff W.ledger).mpr
  intro n k D d hd hc
  exact covered_live _ hc ((W.survives_iff hw hc.1.1.1.1 hd).mp hc.1.1.1.2)

end Witnesses

end Campaign

end
end QED.OrderNine
end
