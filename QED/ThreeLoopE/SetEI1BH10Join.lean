/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabCorr
public import QED.ThreeLoopE.SetEI1TabWB2

/-!
# The change of the cut for side B: the two halves

`I1BH10Gt` and `I1BH10Lt` are the statements of `I1H10 i1TabWB2 i1TabCorr` for the parts `q < p` and
`p < q`, each with its own part of the correction and
with the premise `I1BFpable` of `I1H10`. They are not proved in this file.
`i1BH10_of_halves` is the join.
-/

@[expose] public section

open MeasureTheory Set QED.Polylog

namespace QED.ThreeLoopE

/-- The premise of `I1H10` for the table `i1TabWB2`. -/
def I1BFpable : Prop := ∀ᵐ q ∂dlogMeasure, FPable fun p => i1TabWB2 p q

/-- The change of the cut on `q < p`. -/
def I1BH10Gt : Prop := I1BFpable → ∀ a : ℝ, HasIterFP (i1fKGt i1TabWB2) a →
  HasIterFP (fun p q => if q < p then i1TabWB2 p q else 0)
    (a + i1CorrC3 + i1CorrC6Gt + i1CorrShiftGt)

/-- The change of the cut on `p < q`. -/
def I1BH10Lt : Prop := I1BFpable → ∀ a : ℝ, HasIterFP (i1fKLt i1TabWB2) a →
  HasIterFP (fun p q => if p < q then i1TabWB2 p q else 0)
    (a + i1CorrE1 + i1CorrC4 + i1CorrC6Lt + i1CorrShiftLt)

/-- **The join of the two halves.** -/
theorem i1BH10_of_halves (hg : I1BH10Gt) (hl : I1BH10Lt) : I1H10 i1TabWB2 i1TabCorr := by
  intro hf bg bl h1 h2
  obtain ⟨G, g1, g2⟩ := hg hf bg h1
  obtain ⟨L, l1, l2⟩ := hl hf bl h2
  refine ⟨fun q => G q + L q, ?_, ?_⟩
  · filter_upwards [g1, l1] with q hq hq'
    refine (hq.add hq').congr_ae ?_
    have : ∀ᵐ p ∂dlogMeasure, p ≠ q := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      exact Measure.ae_ne _ q
    filter_upwards [this] with p hp
    rcases lt_or_gt_of_ne hp with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  · have e : bg + bl + i1TabCorr = bg + i1CorrC3 + i1CorrC6Gt + i1CorrShiftGt +
        (bl + i1CorrE1 + i1CorrC4 + i1CorrC6Lt + i1CorrShiftLt) := by
      rw [i1TabCorr]; ring
    rw [e]
    exact g2.add l2

end QED.ThreeLoopE

end
