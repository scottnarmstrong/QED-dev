/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalancePhysical
public import QED.FourLoop.Roster.CampaignProgress
public import QED.FourLoop.Roster.RosterCensus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniqueness and rigorous enclosure for the first nineteen bare representatives
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainPilot QED.ChainPilot.KS
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
namespace QED.OrderNine.Nineteen
noncomputable section
open Campaign Campaign.Ledger
variable {s : Scheme} {P : Params} {A r : ℝ}

def amplitude (s : Scheme) := knownPart + contribution s
def coefficient := knownValue + Same.value

theorem counts :
    ((only roster .IIc).rows 9).length = 12 ∧ gradedCount roster .IIc = 153 ∧
    (Seven.ia ++ Seven.ib).length + ((only roster .IIc).rows 9).length = 19 ∧
    891 - ((Seven.ia ++ Seven.ib).length + ((only roster .IIc).rows 9).length) = 872 := by
  have h : (((only roster .IIc).rows 9).length,gradedCount roster .IIc) = (12,153) :=
    congrArg (fun x : List (ℕ × ℕ) => x[4]?.getD (0,0)) Ledger.counts
  obtain ⟨he,hg⟩ := Prod.mk.inj h
  rw [List.length_append,Seven.counts.1,Seven.counts.2.1,he,hg]
  decide

theorem closed (hs : Sends s) : Block (amplitude s) coefficient :=
  known_block.add (physical hs)

theorem lower_bound (hs : Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded (contribution s) Same.value P := by
  intro η hη
  apply Cutoffs.zip (relation_at he hm) (Cubic.predicted he hm (half_pos hη))
  intro X _ _ hx h D hd
  have hf := at_fixed hx.1 hd s hs (half_pos hη)
  rw [hx.2.2] at hf
  apply close_iff.mpr
  refine hf.recenter ?_
  rw [←ofReal_sub,norm_real,Real.norm_eq_abs]
  linarith only [h.2.2]

theorem value (hs : Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue (amplitude s) P A ↔ A = coefficient := by
  have h := (lower_iff he hm).mp ((known_lower he hm).plus (lower_bound hs he hm))
  exact ⟨fun k => k.unique hm h,fun e => e.symm ▸ h⟩

theorem unique (hs : Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    ∃! z : ℝ, VertexValue (amplitude s) P z := by
  have h := (lower_iff he hm).mp ((known_lower he hm).plus (lower_bound hs he hm))
  exact ⟨_,h,fun _ hz => hz.unique hm h⟩

theorem interval :
    -0.057250004757986 < coefficient ∧ coefficient < -0.057250004757984 := by
  unfold coefficient
  constructor <;> linarith only [known_bounds.1,known_bounds.2,Same.enclosure.1,Same.enclosure.2]
end
end QED.OrderNine.Nineteen
end
