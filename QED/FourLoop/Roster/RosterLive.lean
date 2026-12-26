/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignCensus
public import QED.FourLoop.Roster.RosterCensus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact sizes and distinctness of the surviving signature list
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Ledger



theorem earlier_nodup : ∀ N, N < 10 → (earlier N).Nodup
  | 0 | 1 | 2 | 3 => by decide +kernel
  | 4 => fun _ => previous4.1.nodup_iff.mpr previous4.2
  | 5 => fun _ => previous5.1.nodup_iff.mpr previous5.2
  | 6 => fun _ => previous6.1.nodup_iff.mpr previous6.2
  | 7 => fun _ => previous7.1.nodup_iff.mpr previous7.2
  | 8 => fun _ => previous8.1.nodup_iff.mpr previous8.2
  | 9 => fun _ => previous9.1.nodup_iff.mpr previous9.2
  | _ + 10 => by omega

def kept (N : ℕ) := (survivors roster N).map code
def liveKeys := (List.range 10).flatMap kept

theorem kept_nodup {N : ℕ} (hn : N < 10) : (kept N).Nodup :=
  live_distinct roster hn (earlier_nodup _ hn)

theorem kept_size {N : ℕ} {c : Code} (hn : N < 10) (hc : c ∈ kept N) : c.length = N := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  rw [code,signature,List.length_map,full (surviving roster hn hr).1.1]

theorem live_nodup : liveKeys.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ hn => kept_nodup (List.mem_range.mp hn),?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  rw [List.length_range] at hi hj
  change List.Disjoint (kept _) (kept _)
  rw [List.getElem_range,List.getElem_range]
  intro c hc hd
  exact (Nat.ne_of_lt h) ((kept_size hi hc).symm.trans (kept_size hj hd))

theorem closed_length :
    (closedRows roster 9).length = 373 ∧
    ((List.range 10).map fun n => (closedRows roster n).length).sum = 1586 := by
  decide +kernel

theorem live_length : (kept 9).length = 891 ∧ liveKeys.length = 3098 := by
  constructor
  · rw [kept,List.length_map,survivors,List.length_append,OpenCatalogue.size.2,closed_length.1]
  · rw [liveKeys,List.length_flatMap]
    simp only [kept,List.length_map,survivors,List.length_append,List.sum_map_add]
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,OpenCatalogue.size.1,
      closed_length.2]

end Campaign.Ledger

end
end QED.OrderNine
end
