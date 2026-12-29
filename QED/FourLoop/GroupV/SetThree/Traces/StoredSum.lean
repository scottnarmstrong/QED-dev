/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Traces.HostTerms0
public import QED.FourLoop.GroupV.SetThree.Traces.HostTerms1
public import QED.FourLoop.GroupV.SetThree.Traces.HostTerms2
public import QED.FourLoop.GroupV.SetThree.Traces.HostTerms3

/-!
# The traces of set 3

`isStoredSum_setThree`: **the traces of the terms of set 3 add up to the stored target**, on every
host and in every real dimension. The hosts 0 to 3 are in the files `HostTerms0` to `HostTerms3`;
the other hosts have no terms and no stored labels.
-/

@[expose] public section

open QED.FourLoop.GroupV.Word QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.SetThree.Traces

/-- **The stored target is the sum of the traces of the terms of set 3.** -/
theorem isStoredSum_setThree : IsStoredSum hostPhotons hostDots setThreeTerms
    (targetOnHost hostLabels setThreeTarget.coefficientsOf fun _ => [1]) := by
  refine isStoredSum_of_hosts fun k => ?_
  by_cases hk : k.val < 4
  · right
    have h : ∀ k : Fin 17, k.val < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := h k hk
    exacts [Host0.sum_termLabels, Host1.sum_termLabels, Host2.sum_termLabels, Host3.sum_termLabels]
  · left
    have h : ∀ k : Fin 17, 4 ≤ k.val → setThreeTerms.filter (fun κ => κ.1 = k) = [] := by
      decide +kernel
    refine ⟨h k (not_lt.1 hk), ?_⟩
    change targetChunks k = []
    fin_cases k <;> first | rfl | exact absurd hk (by decide)

end QED.FourLoop.GroupV.SetThree.Traces

end
