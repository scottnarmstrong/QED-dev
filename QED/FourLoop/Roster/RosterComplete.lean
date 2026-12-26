/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RosterLive
public import QED.FourLoop.Roster.OddMain
public import QED.FourLoop.Roster.SearchTotal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exhaustive enumeration and signed finite decomposition of the regulated four-loop vertex
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Ledger



/-- The graph count uses an upper certificate computed directly from free
fields, independently of the rows used for the lower bound. -/
def witnesses : Witnesses where
  ledger := roster
  oddRows := cancelled
  old := earlier_nodup
  distinct := odd_nodup

theorem size_rule (W : Witnesses) (l : ℕ → List Code)
    (hl : l = fun n => (survivors W.ledger n).map code)
    (ha : (l 9).length = 891 ∧ ((List.range 10).flatMap l).length = 3098)
    (hb : (W.oddRows 9).length = 432 ∧
      ((List.range 10).map fun n => (W.oddRows n).length).sum = 1166) :
    (W.keys 9).length = 1323 ∧ W.allKeys.length = 4264 := by
  have he (N : ℕ) : (W.keys N).length = (l N).length + (W.oddRows N).length := by
    simp only [Witnesses.keys,Witnesses.rows,hl,List.length_map,List.length_append]
  constructor
  · rw [he,ha.1,hb.1]
  · have hh := ha.2
    rw [List.length_flatMap] at hh
    rw [Witnesses.allKeys,List.length_flatMap]
    simp only [he,List.sum_map_add]
    rw [hh,hb.2]

theorem all_length : (witnesses.keys 9).length = 1323 ∧ witnesses.allKeys.length = 4264 :=
  size_rule witnesses kept rfl live_length odd_count

theorem complete : Witnesses.AllIn witnesses.allKeys := by
  obtain ⟨l,hl,h⟩ := Search.upper Search.count_bound
  exact witnesses.covers h (hl.trans_eq all_length.2.symm)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}

/-- For arbitrary full-grade, 1PI input, membership in the enumerated
surviving signatures is exactly the absence of an odd closed cycle. -/
theorem keeps (hi : IsOnePI C) (hg : Graded.gradedOrder κ g = 9) :
    signature C g ∈ kept N ↔ ¬ HasOddCycle C :=
  (witnesses.survives_iff complete hi hg).symm

theorem dropped (hi : IsOnePI C) (hg : Graded.gradedOrder κ g = 9) :
    signature C g ∈ ((cancelled N).map Reversed.row).map code ↔ HasOddCycle C := by
  refine ⟨witnesses.rejected hi,fun ho => ?_⟩
  have hm := (witnesses.locate complete hi hg).2
  rw [Witnesses.keys,Witnesses.rows,List.map_append,List.mem_append] at hm
  exact hm.resolve_left fun hk => (keeps hi hg).mp hk ho

theorem exhaustive : Exhaustive (lookup roster) := witnesses.exhaustive complete

theorem assigned_iff (hg : Graded.gradedOrder κ g = 9) :
    complement C g ↔ selects roster C g := by
  refine ⟨fun hc => ?_,included roster⟩
  obtain ⟨e,he,h⟩ := (covered_iff roster).mp exhaustive C g hg hc
  exact ⟨e,he,(identifies e.irreducible hc.1.1.1.1).mp h.symm⟩

theorem clears : pending roster = 0 := unassigned_zero exhaustive

theorem decomposition : total =
    knownPart + (openSector + ∑ j ∈ fresh.toFinset,signed roster j) :=
  cleared_total roster exhaustive

theorem four_loop_census :
    witnesses.allKeys.Nodup ∧ witnesses.allKeys.length = 4264 ∧
    (witnesses.keys 9).Nodup ∧ (witnesses.keys 9).length = 1323 ∧
    liveKeys.Nodup ∧ liveKeys.length = 3098 ∧
    (kept 9).Nodup ∧ (kept 9).length = 891 ∧
    Witnesses.AllIn witnesses.allKeys ∧ Exhaustive (lookup roster) ∧
    total = knownPart + (openSector + ∑ j ∈ fresh.toFinset,signed roster j) :=
  ⟨witnesses.nodup,all_length.2,witnesses.by_size (by decide),all_length.1,
    live_nodup,live_length.2,kept_nodup (by decide),live_length.1,
    complete,exhaustive,decomposition⟩

end Campaign.Ledger

end
end QED.OrderNine
end
