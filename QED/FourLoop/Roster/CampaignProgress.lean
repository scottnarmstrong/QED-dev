/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignShares
public import QED.FourLoop.Results.Seven
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A theorem for every intermediate stage of the four-loop calculation
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section

namespace Campaign



open QFT

variable (index : Classifier Job) (s : Scheme) (done : Finset Job) (v : Job → ℝ)

def balance : Amplitude := ∑ j ∈ doneᶜ, routed index s j
def subtotal := knownValue + ∑ j ∈ done, v j

theorem account : total =
    (knownPart + ∑ j ∈ done, routed index s j) + balance index s done := by
  rw [balance,add_assoc,Finset.sum_add_sum_compl,original index s]

def Resolved : Prop := ∀ j ∈ done, Block (routed index s j) (v j)

theorem add_closed (h : Resolved index s done v) :
    Block (knownPart + ∑ j ∈ done, routed index s j) (subtotal done v) :=
  known_block.add (Block.sum done (routed index s) v h)

/-- Subtract exactly the proved blocks. The complement may cancel as a unit. -/
theorem window_iff_balance (h : Resolved index s done v) {A r : ℝ} :
    Window A r ↔ Supply ∧ Band (balance index s done) (A-subtotal done v) r := by
  have hg := add_closed index s done v h
  rw [← available_iff_supply]
  constructor
  · intro he
    have hb := he.total_band.add hg.neg
    rw [account index s done,add_comm _ (balance _ _ _),add_neg_cancel_right,← sub_eq_add_neg] at hb
    exact ⟨he.availability,hb⟩
  · rintro ⟨hd,he⟩
    have hh := he.add hg
    rw [sub_add_cancel,add_comm (balance _ _ _),← account] at hh
    exact window_of_total hh hd

theorem target_iff_balance (h : Resolved index s done v) {A : ℝ} :
    Target A ↔ Supply ∧ Block (balance index s done) (A-subtotal done v) := by
  rw [Target,window_iff_balance index s done v h,Band.exact_iff]

theorem finish (hs : Supply) (h : ∀ j, Block (routed index s j) (v j)) :
    Target (knownValue + ∑ j, v j) := by
  have hh := known_block.add (Block.sum Finset.univ _ _ fun j _ => h j)
  rw [← original] at hh
  exact hh.target (available_iff_supply.mpr hs)

theorem unassigned_block (he : Exhaustive index) :
    Block (routed index s .unassigned) 0 := by
  rw [retained,unassigned_zero he]
  exact Block.zero

end Campaign

end
end QED.OrderNine
end
