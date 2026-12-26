/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisPhysical
public import QED.FourLoop.Results.SixtyOneResidual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The physical II(a) block and the sum of fifty-five diagrams
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainPilot QED.ChainPilot.KS
namespace QED.OrderNine.FiftyFive
noncomputable section
open Campaign Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {s : Scheme} {P : Params} {A r : ℝ}

def ready (s : Scheme) := Single.Sends s ∧ Balance.Sends s
theorem arranged : ready Single.scheme := ⟨Single.sends.1,Single.sends.2.2⟩

def amplitude (s : Scheme) := Nineteen.amplitude s + Single.contribution s
def coefficient := Nineteen.coefficient + QFT.Corner.result

theorem closed (hs : ready s) : Block (amplitude s) coefficient :=
  (Nineteen.closed hs.2).add (Centered.physical hs.1)

theorem lower_at (hs : Single.Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded (Single.contribution s) QFT.Corner.result P := by
  intro η hη
  have hv := (Single.exact hs).mp (Centered.physical hs)
  apply Cutoffs.zip (Balance.reference he hm) (hv P he hm _ (half_pos hη))
  intro X _ _ hx h D hd
  apply close_iff.mpr
  refine (Single.at_fixed hx.1 hd hs (half_pos hη)).recenter ?_
  rw [←ofReal_sub,norm_real,Real.norm_eq_abs]
  linarith only [h]

theorem single_value (hs : Single.Sends s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue (Single.contribution s) P A ↔ A = QFT.Corner.result := by
  have h := (lower_iff he hm).mp (lower_at hs he hm)
  exact ⟨fun k => k.unique hm h,fun e => e.symm ▸ h⟩

theorem lower_all (hs : ready s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    LowerBounded (amplitude s) coefficient P :=
  ((known_lower he hm).plus (Nineteen.lower_bound hs.2 he hm)).plus (lower_at hs.1 he hm)

theorem value (hs : ready s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue (amplitude s) P A ↔ A = coefficient := by
  have h := (lower_iff he hm).mp (lower_all hs he hm)
  exact ⟨fun k => k.unique hm h,fun e => e.symm ▸ h⟩

theorem unique (hs : ready s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    ∃! z : ℝ, VertexValue (amplitude s) P z := by
  exact ⟨_,(value hs he hm).mpr rfl,fun _ hz => (value hs he hm).mp hz⟩

theorem interval :
    -0.477732267266949 < coefficient ∧ coefficient < -0.477732267266946 := by
  unfold coefficient
  constructor <;> linarith only [Nineteen.interval.1,Nineteen.interval.2,
    QFT.Corner.enclosure.1,QFT.Corner.enclosure.2]
end
end QED.OrderNine.FiftyFive
end
