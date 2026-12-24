/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLimAlloc

/-!
# The allocations of the families f3b, f3d

`limAlloc_f3x`: the allocation of the exponents for the five diagrams of the family f3x. The classes
are the rows of the three photons and of the electron segments up to sign; the exponents are three
times the powers. The data are generated.
-/

@[expose] public section

open QED.ChainProof.SetALinkV

namespace QED.ChainProof.SetEThree

theorem critB_f3b : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1]]
    ![15, 18, 12, 3, 3] 13 = true := by decide +kernel

/-- The allocation of f3b. -/
theorem limAlloc_f3b : ∀ j, LimAlloc 1 j := limAlloc_of_family 1 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![0, 1, 1]] ![0, 3, 1, 4, 1] ![0, 1, 2] ![15, 18, 12, 3, 3]
    (by decide +kernel) (by decide +kernel) critB_f3b (by decide +kernel)

theorem critB_f3d : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![0, 1, 1]]
    ![15, 15, 12, 3, 3, 3] 13 = true := by decide +kernel

/-- The allocation of f3d. -/
theorem limAlloc_f3d : ∀ j, LimAlloc 3 j := limAlloc_of_family 3 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![0, 1, 1]] ![0, 3, 4, 5, 1] ![0, 1, 2]
    ![15, 15, 12, 3, 3, 3] (by decide +kernel) (by decide +kernel) critB_f3d (by decide +kernel)

end QED.ChainProof.SetEThree

end
