/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient

/-!
# The regulated integral of one set of group V and the order of the limits

* `IsGroupVSetCoefficient.unique`: the regulated integral of a set has at most one limit.
* `cutoffs_of_eventually`: a statement that holds for small photon mass and large photon cutoff,
  jointly, holds in the order of the limits of the statements for the coefficients (`Cutoffs`).
-/

@[expose] public section

open QED.WickModel QED.OrderNine Filter Topology Set

namespace QED.FourLoop.GroupV

/-- **The regulated integral of a set has at most one limit.** -/
theorem IsGroupVSetCoefficient.unique {s : SetIndex} {A B : ℝ} (ha : IsGroupVSetCoefficient s A)
    (hb : IsGroupVSetCoefficient s B) : A = B :=
  Complex.ofReal_injective (tendsto_nhds_unique (ha 1 one_pos).2 (hb 1 one_pos).2)

/-- Joint limits in the photon mass and the photon cutoff are limits in the sense of `Cutoffs`. The
regulator fermions do not enter. -/
theorem cutoffs_of_eventually (P : Params) {f : ℝ × ℝ → Prop}
    (hf : ∀ᶠ r in 𝓝[>] 0 ×ˢ atTop, f r) : Cutoffs P fun X => f (X.mγ, X.Λ) := by
  obtain ⟨S, hS, T, hT, h⟩ := eventually_prod_iff.mp hf
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  obtain ⟨R, hlarge⟩ := eventually_atTop.mp hT
  refine ⟨0, fun _ _ _ _ _ _ _ _ _ _ => ⟨δ, hδ, R, ?_⟩⟩
  intro γ Λ hγ _ hγ' hΛ
  exact h (hsmall ⟨hγ, hγ'⟩) (hlarge Λ hΛ.le)

end QED.FourLoop.GroupV

end
