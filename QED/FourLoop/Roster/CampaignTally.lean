/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignIntegrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Count the signed residual selections by job and vertex count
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

abbrev fresh : List Job := [.Ic,.Id,.IIa,.IIb,.IIc,.III,.IVa,.IVb,.IVc,.IVd]

def gradedCount (T : Roster) (j : Job) :=
  ((List.range 10).map fun n => ((only T j).rows n).length).sum

def childCounts (T : Roster) : List (ℕ × ℕ) :=
  fresh.map fun j => (((only T j).rows 9).length,gradedCount T j)

def bare (R : RepC N) := ∀ v, R.kinds v = .gauge

theorem nine_iff {R : RepC N} (h : Graded.gradedOrder R.kinds R.grad = 9) :
    N = 9 ↔ bare R := by
  rw [← OpenCatalogue.sum_cost] at h
  have hu : (∑ _ : Fin N, (1:ℕ)) = N := by simp
  constructor
  · intro he i
    by_contra hh
    have hi : 1 < OpenCatalogue.cost R.grad i := by
      rw [OpenCatalogue.cost,dite_eq_left hh]
      have hl : 1 < (R.kinds i).order := by
        revert hh
        cases R.kinds i <;> simp [Wick.VertexKind.order]
      omega
    have hf : ∑ _ : Fin N, (1:ℕ) < ∑ j, OpenCatalogue.cost R.grad j :=
      Finset.sum_lt_sum (fun j _ => OpenCatalogue.positive R.grad j)
        ⟨i,Finset.mem_univ _,hi⟩
    omega
  · intro he
    have hv (i : Fin N) : OpenCatalogue.cost R.grad i = 1 := by
      rw [OpenCatalogue.cost,dite_eq_right (not_not.mpr (he i)),he i]
      rfl
    simp only [hv,hu] at h
    exact h

/-- A gauge-only representative is precisely an entry in the upper layer. -/
theorem Entry.is_bare (E : Entry N) : bare E.row ↔ N = 9 := (nine_iff E.degree).symm

noncomputable def pending (T : Roster) : Amplitude := raw (lookup T) .unassigned

theorem accounted (T : Roster) :
    total = knownPart + (openSector + (∑ j ∈ fresh.toFinset,signed T j) + pending T) := by
  have hj : (Finset.univ : Finset Job) = insert .unassigned (insert .V fresh.toFinset) := by
    decide +kernel
  rw [all_terms (lookup T),hj,Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),open_job,add_comm (raw _ .unassigned),pending]
  congr 3
  refine Finset.sum_congr rfl fun j h => by_rows T ?_ ?_
  all_goals
    have he : ∀ j ∈ fresh.toFinset, j ≠ Job.unassigned ∧ j ≠ Job.V := by decide +kernel
    first | exact (he j h).1 | exact (he j h).2

theorem cleared_total (T : Roster) (he : Exhaustive (lookup T)) :
    total = knownPart + (openSector + ∑ j ∈ fresh.toFinset, signed T j) := by
  rw [accounted T,pending,unassigned_zero he,add_zero]


end Campaign

end
end QED.OrderNine
end
