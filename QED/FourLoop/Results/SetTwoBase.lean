/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFinalLimit
public import QED.FourLoop.Results.FiftyFiveResidual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The six-diagram vertex and all fifty-four diagrams of Set II
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainPilot QED.ChainPilot.KS
namespace QED.OrderNine.SetTwo
noncomputable section
open Campaign Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {s : Scheme} {P : Params} {A r : ℝ}

def amplitude (s : Scheme) :=
  Balance.contribution s + Single.contribution s + Solitary.contribution s
def coefficient := Same.value + QFT.Corner.result + Twin.result

theorem counts :
    ((only roster .IIa).rows 9).length + ((only roster .IIb).rows 9).length +
      ((only roster .IIc).rows 9).length = 54 ∧
    gradedCount roster .IIa + gradedCount roster .IIb + gradedCount roster .IIc = 360 := by
  rw [Single.counts.1,Solitary.counts.1,Nineteen.counts.1,
    Single.counts.2,Solitary.counts.2.1,Nineteen.counts.2.1]
  decide

theorem closed (hs : SixtyOne.planned s) : Block (amplitude s) coefficient :=
  ((Balance.physical hs.2.2).add (Centered.physical hs.1)).add (Twin.block hs.2.1)

theorem lower_b (hs : Solitary.Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded (Solitary.contribution s) Twin.result P := by
  intro η hη
  have hv := (Solitary.exact hs).mp (Twin.block hs)
  apply Cutoffs.zip (Balance.reference he hm) (hv P he hm _ (half_pos hη))
  intro X _ _ hx h D hd
  apply close_iff.mpr
  refine (Solitary.at_fixed hx.1 hd hs (half_pos hη)).recenter ?_
  rw [←ofReal_sub,norm_real,Real.norm_eq_abs]
  linarith only [h]

theorem vertex_b (hs : Solitary.Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue (Solitary.contribution s) P A ↔ A = Twin.result := by
  have h := (lower_iff he hm).mp (lower_b hs he hm)
  exact ⟨fun k => k.unique hm h,fun e => e.symm ▸ h⟩

theorem lower_all (hs : SixtyOne.planned s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded (amplitude s) coefficient P :=
  ((Nineteen.lower_bound hs.2.2 he hm).plus (FiftyFive.lower_at hs.1 he hm)).plus
    (lower_b hs.2.1 he hm)

theorem value (hs : SixtyOne.planned s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue (amplitude s) P A ↔ A = coefficient := by
  have h := (lower_iff he hm).mp (lower_all hs he hm)
  exact ⟨fun k => k.unique hm h,fun e => e.symm ▸ h⟩
end
end QED.OrderNine.SetTwo
end
