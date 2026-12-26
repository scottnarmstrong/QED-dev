/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two spectator arguments in ladder and self-energy frames
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.ChainProof.SetCUnitM
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCReduce (selfN1 selfN2)
open QED.TwoLoop.UnitLLink
open QED.Integration.ChengWu

theorem frame_pos {w : Fin 3 → ℝ} (hw : w ∈ chengWuSet 1) :
    ∀ i, 0 < (Fin.snoc w (1 - w 1) : Fin 4 → ℝ) i := by
  rw [mem_chengWuSet] at hw
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact sub_pos.mpr hw.2
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact hw.1 j

private theorem affine {E H W μ : ℝ} (hE : 0 ≤ E) (hH : 0 < H) (hW : 0 < W)
    (hμ : 0 < μ) (c A B : ℝ) :
    Sample.Site fun R =>
      c * (A * deriv R ((E + μ * H) / W) + B * R ((E + μ * H) / W)) := by
  refine ⟨_, c*A, c*B, div_pos (add_pos_of_nonneg_of_pos hE (mul_pos hμ hH)) hW,?_⟩
  intro R
  ring

theorem ladder_site {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {μ : ℝ} (hμ : 0 < μ) (outer : Bool) :
    Sample.Site (fun R => ladderDressedTerm R outer μ w) := by
  have hE := gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)
  cases outer
  · exact affine hE (hw 2) (hw 3) hμ _ _ _
  · exact affine hE (hw 3) (hw 2) hμ _ _ _

theorem self_site {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {μ : ℝ} (hμ : 0 < μ) (outer : Bool) :
    Sample.Site (fun R => selfDressedTerm R outer μ w) := by
  have hE : 0 ≤ selfE w := gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)
  cases outer
  · exact affine hE (hw 2) (hw 3) hμ _ _ _
  · exact affine hE (hw 3) (hw 2) hμ _ _ _

end
end QED.ChainPilot.Cubic
end
