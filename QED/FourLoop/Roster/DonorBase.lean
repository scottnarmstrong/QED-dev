/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftPhysical
public import QED.FourLoop.Roster.CampaignShares
public import QED.FourLoop.SetTwo.BalanceCutoff
public import QED.ChainProof.SetCLimCtS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Isolate the grade-two counterterm placements on the open line
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}

def high (w : Fin N → ℕ) : Bool := decide (∃ t, w t = 6 ∨ w t = 7)

def keep (N : ℕ) := (codes N 9).filter high

def group (w : Fin N → ℕ) := (standard (kinds w)).map (pack w)

def chosen (N : ℕ) := (keep N).flatMap group

theorem large {n : ℕ} (hn : 5 ≤ n) : chosen n = [] := by
  suffices keep n = [] by rw [chosen,this,List.flatMap_nil]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨hw,h⟩ := List.mem_filter.mp hw
  obtain ⟨hp,hs⟩ := (mem_codes _).mp hw
  obtain ⟨t,ht⟩ := of_decide_eq_true h
  cases n with
  | zero => omega
  | succ n =>
  rw [Fin.sum_univ_succAbove w t] at hs
  have hl : n ≤ ∑ i, w (t.succAbove i) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ => 1)
      (g:=fun i => w (t.succAbove i)) (fun i _ => hp _)
  omega

theorem small : chosen 1 = [] ∧ chosen 2 = [] := by
  constructor <;> apply List.length_eq_zero_iff.mp <;> decide +kernel

theorem single {w : Fin N → ℕ} (C : Contraction 1 1 κ)
    (hk : kinds w = κ) (he : ∀ t, grad w t = 2) (hh : standard κ = [C]) :
    group w = [⟨κ,C,fun _ => 2⟩] := by
  have hg : grad w = fun _ => 2 := funext he
  unfold group
  conv => lhs; arg 1; ext c; unfold pack; rw [hg]
  rw [hk,hh]
  rfl
end
end QED.OrderNine.Campaign.Donor
end
