/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonBound
public import QED.FourLoop.SetFour.OpenPhotonSmall
public import QED.FourLoop.SetFour.OpenLimit

/-!
# Group IV(c): the facts on the open line, absolute convergence and the limit of the regulators

`integrable_a1EightSetIVc` and `regLimitPV_IVc` follow from the bounds of the open line and of the
closed loop.

`lineFacts`: the open line with one radiative correction, integrated over the parameter of the
inner photon, is at most the line without it times `lineLoss (1/8)`. The bound for `s ≤ 1` is
`radLine_small`, the bound for `s ≥ 1` is `radLine_large`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl (sqE)

namespace QED.FourLoop.OpenPhoton

/-- **The facts on the open line.** -/
theorem lineFacts : LineFacts (1 / 8) := by
  obtain ⟨C, -, h⟩ := radLine_small
  exact ⟨radLine_bound_of ⟨C, h⟩⟩

/-- **The integral of the coefficient converges absolutely**, and so do the integrals over the
momentum of the additional photon which it contains. -/
theorem integrable_a1EightSetIVc :
    (∀ s : ℝ, 0 < s → ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ c ∈ chords, ∀ a u ρ,
      Integrable fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) ∧
    IntegrableOn density region :=
  ⟨fun _ hs _ _ h₁ h₃ _ hc a u ρ => integrable_chord hs h₁ h₃ hc a u ρ,
    integrableOn_density_of lineFacts loopFacts (by norm_num) (by norm_num) (by norm_num)⟩

/-- **The limit of all regulators** of the value of group IV(c). -/
theorem regLimitPV_IVc {m : ℝ} (hm : 0 < m) :
    ChainProof.RegLink.RegLimitPV a1EightSetIVc (setIVcValue m) :=
  regLimitPV_of_facts lineFacts loopFacts (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm

end QED.FourLoop.OpenPhoton

end
