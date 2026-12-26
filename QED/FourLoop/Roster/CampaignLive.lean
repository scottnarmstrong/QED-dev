/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignKnown
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The open and closed lists combine without overlaps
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

open SetEEnum
variable {R S : RepC N} {g : Graded.Grading κ}

def closedRows (T : Roster) (N : ℕ) := pairRows N ++ (T.rows N).map Entry.row

def survivors (T : Roster) (N : ℕ) := OpenCatalogue.entries 9 N ++ closedRows T N

variable (T : Roster)

theorem closed_good (hn : N < 10) (hr : R ∈ closedRows T N) : Survives R ∧ Extra R.rep := by
  rcases List.mem_append.mp hr with h|h
  · exact ⟨pair_good h,pair_extra hn h⟩
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨⟨r.irreducible,r.degree⟩,r.even⟩,r.external⟩

theorem closed_distinct (he : (earlier N).Nodup) : ((closedRows T N).map code).Nodup := by
  rw [closedRows,List.map_append,List.nodup_append]
  refine ⟨pair_distinct he,(T.checked N).distinct,?_⟩
  intro a ha b hb hab
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  apply (T.checked N).2 t ht
  rw [← t.computed,← hab,← earlier_eq]
  exact List.mem_map_of_mem hr

theorem surviving (hn : N < 10) (hr : R ∈ survivors T N) : Survives R := by
  rcases List.mem_append.mp hr with h|h
  · exact (open_good h).1
  · exact (closed_good T hn h).1

theorem live_distinct (hn : N < 10) (he : (earlier N).Nodup) :
    ((survivors T N).map code).Nodup := by
  rw [survivors,List.map_append,List.nodup_append]
  refine ⟨open_distinct,closed_distinct T he,?_⟩
  intro a ha b hb hab
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨h₁,h₂⟩ := open_good hr
  obtain ⟨h₃,h₄⟩ := closed_good T hn hs
  obtain ⟨π,hκ,hh,_⟩ := (identifies h₁.1.1 h₃.1.1).mp hab
  apply extra_no_open h₄
  rw [hh]
  exact isOpenLineOnly_relabelK π hκ h₂

theorem covered_live (hc : complement C g) (hm : signature C g ∈ (survivors T N).map code) :
    ∃ r ∈ T.rows N, signature C g = code r.row := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with h|h
  · exact (open_not_complement h hc he.symm).elim
  rcases List.mem_append.mp h with hp|hp
  · exact (pair_not_complement hp hc he.symm).elim
  obtain ⟨e,he',rfl⟩ := List.mem_map.mp hp
  exact ⟨e,he',he.symm⟩

theorem even_live (hn : N < 10) (hi : IsOnePI C)
    (hm : signature C g ∈ (survivors T N).map code) : ¬ HasOddCycle C := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  obtain ⟨ha,hb⟩ := surviving T hn hr
  obtain ⟨π,hκ,hh,_⟩ := (identifies ha.1 hi).mp he
  rw [hh]
  exact no_odd (even_relabel π hκ hb)


end Campaign

end
end QED.OrderNine
end
