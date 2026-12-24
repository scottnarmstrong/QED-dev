/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLimAlloc

/-!
# The allocations of the families f3e, f3f, f3g

`limAlloc_f3x`: the allocation of the exponents for the five diagrams of the family f3x. The classes
are the rows of the three photons and of the electron segments up to sign; the exponents are three
times the powers. The data are generated.
-/

@[expose] public section

open QED.ChainProof.SetALinkV

namespace QED.ChainProof.SetEThree

theorem critB_f3e : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
    ![18, 12, 15, 3, 3] 13 = true := by decide +kernel

/-- The allocation of f3e. -/
theorem limAlloc_f3e : ∀ j, LimAlloc 4 j := limAlloc_of_family 4 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]] ![0, 3, 0, 4, 2] ![0, 1, 2] ![18, 12, 15, 3, 3]
    (by decide +kernel) (by decide +kernel) critB_f3e (by decide +kernel)

theorem critB_f3f : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1]]
    ![15, 12, 15, 3, 3, 3] 13 = true := by decide +kernel

/-- The allocation of f3f. -/
theorem limAlloc_f3f : ∀ j, LimAlloc 5 j := limAlloc_of_family 5 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![1, 0, 1]] ![0, 3, 4, 5, 2] ![0, 1, 2]
    ![15, 12, 15, 3, 3, 3] (by decide +kernel) (by decide +kernel) critB_f3f (by decide +kernel)

theorem critB_f3g : critB ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]]
    ![15, 15, 12, 6, 3] 13 = true := by decide +kernel

/-- The allocation of f3g. -/
theorem limAlloc_f3g : ∀ j, LimAlloc 6 j := limAlloc_of_family 6 ![![1, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]] ![0, 3, 4, 3, 1] ![0, 1, 2] ![15, 15, 12, 6, 3]
    (by decide +kernel) (by decide +kernel) critB_f3g (by decide +kernel)

end QED.ChainProof.SetEThree

end
