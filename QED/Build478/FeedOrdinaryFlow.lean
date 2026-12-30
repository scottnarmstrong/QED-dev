/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeTransport

/-! # Envelopes at the left cut of an ordinary chart -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Filter Topology

/-- An interior envelope also bounds the continuous solution at the left cut. -/
theorem bound_at_left {n : ℕ} {G : ℝ → Fin n → ℝ} {a b : ℝ} {B : Fin n → ℝ}
    (hab : a < b) (hG : ContinuousAt G a)
    (hB : ∀ t ∈ Set.Ioo a b, ∀ i, |G t i| ≤ B i) (j : Fin n) : |G a j| ≤ B j := by
  have hlim : Tendsto (fun t => |G t j|) (𝓝[>] a) (𝓝 |G a j|) :=
    (continuousAt_pi.mp hG j).abs.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht using hB t ht j

end QED.FourLoop.GroupV.LegsGraded.Feed478
