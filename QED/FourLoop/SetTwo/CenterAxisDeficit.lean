/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBounds
public import QED.FourLoop.SetOne.CubicSelfRadial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Removable difference quotients in signed photon slices
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose

/-- The apparent pole in a difference quotient is removable. No bound on
the third derivative, or continuity of the second derivative, is needed. -/
theorem deficit {Q : ℝ → ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hd : ∀ v, 0 < v → DifferentiableAt ℝ Q v) :
    IntervalIntegrable (fun u => (Q s - Q (s + u)) / u) volume 0 b := by
  let g := fun u => -dslope Q s (s + u)
  have hc : ContinuousOn g (uIcc 0 b) := by
    rw [uIcc_of_le hb]
    intro u hu
    have h : ContinuousAt (dslope Q s) (s + u) := by
      by_cases he : s + u = s
      · rw [he]
        exact continuousAt_dslope_same.2 (hd _ hs)
      exact (continuousAt_dslope_of_ne he).2 (hd _ (add_pos_of_pos_of_nonneg hs hu.1)).continuousAt
    exact (h.comp (continuous_const.add continuous_id).continuousAt).neg.continuousWithinAt
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).1 hc.intervalIntegrable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  unfold g
  rw [dslope_of_ne Q (by linarith only [hu.1] : s + u ≠ s), slope_def_field,
    add_sub_cancel_left, ← neg_div, neg_sub]

theorem self_diff {Y x : ℝ} (hrd : Ready T R) (hs : 0 < s) :
    DifferentiableAt ℝ (selfOuterPhotonSlice R Y x) s := by
  obtain ⟨_, hc⟩ := hrd.decay
  exact ((hc.smooth s hs).const_mul _).add ((hc.twice s hs).const_mul _)
end
end QED.ChainPilot.Centered
end
