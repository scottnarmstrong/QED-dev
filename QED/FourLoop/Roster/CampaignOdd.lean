/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified witnesses for contractions deleted by the closed-cycle involution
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

variable {g : Graded.Grading κ}

theorem odd_iff : HasOddCycle C ↔ ¬ Mixed.EvenCycles C := by
  constructor
  · intro ho he
    exact no_odd he ho
  · intro ho
    unfold Mixed.EvenCycles at ho
    push Not at ho
    obtain ⟨v,hv,h⟩ := ho
    refine ⟨v,fun i => ?_,?_⟩
    · rw [Subsingleton.elim i 0]
      exact hv
    · rw [← Mixed.counted]
      exact ⟨Mixed.count C v / 2,by omega⟩

theorem odd_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (h : HasOddCycle C) : HasOddCycle (relabelK π hκ C) := by
  rw [odd_iff] at h ⊢
  intro he
  apply h
  intro v hv
  have hh := he _ ((Mixed.closed_rel π hκ C v).mpr hv)
  rwa [Mixed.cycle_rel] at hh

structure Reversed (N : ℕ) where
  serial : ℕ
  stamp : ℕ
  row : RepC N
  irreducible : IsOnePI row.rep
  discarded : ¬ Mixed.EvenCycles row.rep
  degree : Graded.gradedOrder row.kinds row.grad = 9
  computed : number (code row) = stamp

theorem discard_distinct {l : List (Reversed N)}
    (h : (l.map Reversed.stamp).IsChain (· < ·)) :
    ((l.map Reversed.row).map code).Nodup := by
  apply List.Nodup.of_map number
  have he : ((l.map Reversed.row).map code).map number = l.map Reversed.stamp := by
    rw [List.map_map,List.map_map]
    exact List.map_inj_left.mpr fun r _ => r.computed
  rw [he]
  exact h.pairwise.nodup


end Campaign

end
end QED.OrderNine
end
