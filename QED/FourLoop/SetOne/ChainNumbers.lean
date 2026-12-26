/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.ScalarLimit
public import QED.Polylog.ConstBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outward rational rounding of the four-loop scalar chain -/

@[expose] public section
open QED.Polylog Real
namespace QED.ChainPilot

theorem eight_bounds :
    0.0008768658588899899 < moment 3 ∧ moment 3 < 0.0008768658588899911 := by
  have hl := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 4
  have hu := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 4
  unfold moment TwoLoop.UnitVPLink.photonVar
  rw [eight_chain_value.2]
  constructor <;> linarith [zeta3_gt_d18,zeta3_lt_d18]

open QED.WickModel QED.ChainProof Kernels

/-- The open interval below holds at *all* sufficiently removed cutoffs
and sufficiently small positive transfer, for the normalized scalar sum. -/
theorem scalar_eight_bounds :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, ChainAdmissible P →
      R < P.M₁/P.m → R < P.M₂/P.m → P.mγ/P.m < δ → L < P.Λ/P.m →
      ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ →
        0.0008768658588899898 < scalar P 3 Q ∧ scalar P 3 Q < 0.0008768658588899912 := by
  obtain ⟨R,δ,hδ,L,h⟩ := scalar_limit 3 (1/10^19) (by positivity)
  refine ⟨R,δ,hδ,L,fun P hp h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨Q₀,h₀,hq⟩ := h P hp h₁ h₂ h₃ h₄
  refine ⟨Q₀,h₀,fun Q hQ hu => ?_⟩
  obtain ⟨hl,hr⟩ := abs_lt.mp (hq Q hQ hu)
  constructor <;> linarith [eight_bounds.1,eight_bounds.2]

end QED.ChainPilot
end
