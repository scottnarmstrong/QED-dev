/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single spectator argument
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
namespace Sample

def Site (L : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ s A B : ℝ, 0 < s ∧ ∀ R : ℝ → ℝ, L R = A * deriv R s + B * R s

theorem Site.diff {L M : (ℝ → ℝ) → ℝ} (h : Site L) (k : Site M) :
    Pair fun R => L R - M R := by
  obtain ⟨s,A,B,hs,h⟩ := h
  obtain ⟨t,C,D,ht,k⟩ := k
  exact ⟨s,t,A,B,C,D,hs,ht,fun R => congrArg₂ (· - ·) (h R) (k R)⟩

end Sample

end
end QED.ChainPilot.Cubic
end
