/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignOdd
public import QED.FourLoop.Roster.CampaignTally
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two evaluated classes and the open-line list give distinct, genuine signatures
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

def Genuine (R : RepC N) :=
  IsOnePI R.rep ∧ Graded.gradedOrder R.kinds R.grad = 9

def Survives (R : RepC N) := Genuine R ∧ Mixed.EvenCycles R.rep

def pairRows (n : ℕ) : List (RepC n) :=
  (Eight.table.entries n).map (fun E => ⟨E.kinds,E.rep,0⟩) ++
    (Mixed.table.rows n).map Mixed.Entry.row

theorem earlier_eq : (pairRows N).map (number ∘ code) = earlier N := by
  simp only [pairRows,List.map_append,List.map_map]
  rfl

theorem pair_distinct (h : (earlier N).Nodup) : ((pairRows N).map code).Nodup := by
  apply List.Nodup.of_map number
  rwa [List.map_map,earlier_eq]

theorem pair_good (hr : R ∈ pairRows N) : Survives R := by
  rcases List.mem_append.mp hr with ha | hb
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    have hx := Mixed.normal ((isVPChain_iff _ _).mpr ⟨_,e.body⟩)
    refine ⟨⟨e.onePI,?_⟩,?_⟩
    · change Graded.gradedOrder e.kinds 0 = 9
      simp only [Graded.gradedOrder,hx.1,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
        add_zero]
    · intro v hv
      rw [(hx.2 v hv).2]
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨⟨e.irreducible,e.degree⟩,e.even⟩

theorem pair_not_complement (hr : R ∈ pairRows N) (hc : complement C g) :
    signature C g ≠ code R := by
  intro he
  obtain ⟨π,hκ,h₁,h₂⟩ := (identifies (pair_good hr).1.1 hc.1.1.1.1).mp he.symm
  rcases List.mem_append.mp hr with ha | hb
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    apply hc.1.1.2
    rw [h₁]
    exact isVPChain_relabelK π hκ ((isVPChain_iff _ _).mpr ⟨_,e.body⟩)
  · obtain ⟨e,he',rfl⟩ := List.mem_map.mp hb
    exact hc.1.2 ⟨e,he',π,hκ,h₁,h₂⟩

theorem pair_extra (hn : N < 10) (hr : R ∈ pairRows N) : Extra R.rep := by
  have he : ∀ n : Fin 10, ∀ r ∈ pairRows n.val, Extra r.rep := by decide +kernel
  exact he ⟨N,hn⟩ R hr

theorem open_good (hr : R ∈ OpenCatalogue.entries 9 N) :
    Survives R ∧ ThreeLoop.IsOpenLineOnly R.rep := by
  obtain ⟨hi,hs,hg,_⟩ := OpenCatalogue.entry_props (by decide : 0 < 9) R hr
  have ho := isOpenLineOnly_of_seLine hs
  refine ⟨⟨⟨hi,hg⟩,?_⟩,ho⟩
  intro v hv
  obtain ⟨w,hw,hh⟩ := ho v.val
  exact (hv ((Subtype.ext hw : w = v) ▸ hh)).elim

theorem open_distinct : ((OpenCatalogue.entries 9 N).map code).Nodup := by
  refine (List.nodup_map_iff_inj_on (OpenCatalogue.nodup_entries 9 N)).mpr ?_
  intro R hr S hs he
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
  obtain ⟨π,hκ,hh,hg⟩ := (identifies
    (open_good (List.get_mem _ i)).1.1.1 (open_good (List.get_mem _ j)).1.1.1).mp he
  have hid (t) : ((OpenCatalogue.entries 9 N).get j).kinds ((1 : Equiv.Perm (Fin N)) t) =
      ((OpenCatalogue.entries 9 N).get j).kinds t := rfl
  have ha : i = j := (OpenCatalogue.unique (by decide : 0 < 9) (i:=i) (j:=j)
    (π':=1) hκ hid (hh.symm.trans (relabelK_self _ (fun _ => rfl) _ _).symm)
    (hg.symm.trans (by
      apply OpenCatalogue.determined
      funext t
      exact (OpenCatalogue.cost_map 1 hid _ t).symm))).1
  rw [ha]

theorem open_not_complement (hr : R ∈ OpenCatalogue.entries 9 N) (hc : complement C g) :
    signature C g ≠ code R := by
  intro he
  obtain ⟨π,hκ,hh,_⟩ := (identifies (open_good hr).1.1.1 hc.1.1.1.1).mp he.symm
  apply hc.2
  rw [hh]
  exact isOpenLineOnly_relabelK π hκ (open_good hr).2


end Campaign

end
end QED.OrderNine
end
