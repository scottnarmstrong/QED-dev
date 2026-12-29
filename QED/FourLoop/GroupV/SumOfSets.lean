/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Allocation
public import QED.FourLoop.GroupV.SetLimit

/-!
# Group V from its six sets

`isGroupVCoefficient_sum`: if the regulated integrals of the six sets converge to `v s`, then group
V contributes `∑ s, v s`. The hypothesis `IsSumOfSets`, that at fixed regulators the six integrals
together are the graphs of group V, is not proved here.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open Filter Topology Set
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- The sum of the allocated readings converges jointly, at each mass.
    The radius in the transfer variable may still depend on all regulators. -/
theorem tendsto_sum_regulatedValue {v : SetIndex → ℝ}
    (hv : ∀ s, IsGroupVSetCoefficient s (v s)) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∑ s, regulatedValue Reference.values s m r) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 ((∑ s, v s : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sum]
  exact tendsto_finsetSum _ fun s _ => (hv s m hm).2

/-- **Group V is the sum of its six sets**, under the hypothesis `IsSumOfSets`. -/
theorem isGroupVCoefficient_sum (split : IsSumOfSets) {v : SetIndex → ℝ}
    (hv : ∀ s, IsGroupVSetCoefficient s (v s)) : IsGroupVCoefficient (∑ s, v s) := by
  obtain ⟨a, ha⟩ := exists_choice_isOnShell
  apply (isGroupVCoefficient_iff_block ha _).mpr
  intro P he hm η hη
  have hhalf := half_pos hη
  have hlim :=
      cutoffs_of_eventually P (Metric.tendsto_nhds.mp (tendsto_sum_regulatedValue hv hm) _ hhalf)
  apply Cutoffs.zip (ChainPilot.KS.physical he hm) hlim
  intro X _ hmass hp hx D hd
  have hval : dist (openValue X ((a X D).remainder D)) ((∑ s, v s : ℝ) : ℂ) < η/2 := by
    rw [split.2 X D (a X D) hp.1 hd (ha X D hp.1 hd), hmass]
    exact hx
  obtain ⟨Q, hQ, ht⟩ := open_at hp.1.toRegulated ((a X D).remainder D) hhalf
  refine ⟨Q, hQ, fun p' p hs => ?_⟩
  obtain ⟨V, F, hv', hf, close⟩ := ht p' p hs
  refine ⟨V, F, hv', hf, ?_⟩
  rw [← dist_eq_norm] at close ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add close hval).trans_eq (add_halves η))

end

end QED.FourLoop.GroupV

end
