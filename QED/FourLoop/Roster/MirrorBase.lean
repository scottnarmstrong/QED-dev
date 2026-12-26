/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RosterMain
public import QED.FourLoop.Roster.CampaignIndex
public import QED.ChainProof.GradedMirrorConj
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Charge-conjugation closure from complete graded incidence codes
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Mirror
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}

def reverse (r : Entry N) := signature (ccC r.row.rep) r.row.grad

def closed (pool test : List (Entry N)) : Bool :=
  test.all fun r => pool.any fun s => decide (s.job = r.job) && hit (reverse r) s

theorem commutes (π : Equiv.Perm (Fin N)) (h : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ) :
    ccC (relabelK π h C) = relabelK π h (ccC C) := rfl

theorem rows_iff {l : List (Entry N)} :
    closed l l = true ↔ ∀ r ∈ l, ∃ s ∈ l, s.job = r.job ∧ reverse r = code s.row := by
  simp only [closed,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,hit_iff]

theorem grade {T : Roster} (h : ∀ N, closed (T.rows N) (T.rows N) = true)
    {j : Job} {g : Graded.Grading κ} (hc : selects (only T j) C g) :
    selects (only T j) (ccC C) g := by
  obtain ⟨r,hr,π,hπ,rfl,rfl⟩ := hc
  obtain ⟨hr,hj⟩ := List.mem_filter.mp hr
  obtain ⟨s,hs,he,hcode⟩ := rows_iff.mp (h N) r hr
  refine ⟨s,List.mem_filter.mpr ⟨hs,decide_eq_true (he.trans (of_decide_eq_true hj))⟩,?_⟩
  have hC := (isOnePI_relabelK_iff π hπ _).mpr r.irreducible
  apply (identifies s.irreducible (GradedMirror.isOnePI_ccC hC)).mp
  rw [commutes,signature_relabel]
  exact hcode.symm
end
end QED.OrderNine.Campaign.Mirror
end
