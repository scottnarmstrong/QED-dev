/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLimAlloc

/-!
# The allocations of the families f3h, f3i, f3j

`limAlloc_f3x`: the allocation of the exponents for the five diagrams of the family f3x. The classes
are the rows of the three photons and of the electron segments up to sign; the exponents are three
times the powers. The data are generated.
-/

@[expose] public section

open QED.ChainProof.SetALinkV

namespace QED.ChainProof.SetEThree

theorem critB_f3h : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
    ![21, 12, 12, 3, 3] 13 = true := by decide +kernel

/-- The allocation of f3h. -/
theorem limAlloc_f3h : ∀ j, LimAlloc 7 j := limAlloc_of_family 7 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]] ![0, 3, 0, 4, 0] ![0, 1, 2] ![21, 12, 12, 3, 3]
    (by decide +kernel) (by decide +kernel) critB_f3h (by decide +kernel)

theorem critB_f3i : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1]]
    ![18, 12, 12, 3, 3, 3] 13 = true := by decide +kernel

/-- The allocation of f3i. -/
theorem limAlloc_f3i : ∀ j, LimAlloc 8 j := limAlloc_of_family 8 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1]] ![0, 3, 4, 5, 0] ![0, 1, 2]
    ![18, 12, 12, 3, 3, 3] (by decide +kernel) (by decide +kernel) critB_f3i (by decide +kernel)

theorem critB_f3j : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]]
    ![18, 12, 12, 6, 3] 13 = true := by decide +kernel

/-- The allocation of f3j. -/
theorem limAlloc_f3j : ∀ j, LimAlloc 9 j := limAlloc_of_family 9 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]] ![0, 3, 4, 3, 0] ![0, 1, 2] ![18, 12, 12, 6, 3]
    (by decide +kernel) (by decide +kernel) critB_f3j (by decide +kernel)

end QED.ChainProof.SetEThree

end
