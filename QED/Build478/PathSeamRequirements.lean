/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.RowEngine

/-! # Join the required integral values of consecutive lane groups -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open Trace.RowGen (requires)
noncomputable section

/-- The required values of a lane prefix and its tail give the requirements of the strip. -/
theorem requireSplit (A : Bank) {xs : Trace.FastC.Strip} (n : Nat)
    (first : requires A (xs.take n)) (rest : requires A (xs.drop n)) : requires A xs := by
  intro lane member
  have h : lane ∈ xs.take n ++ xs.drop n := by
    rwa [List.take_append_drop]
  rcases List.mem_append.mp h with h | h
  · exact first lane h
  · exact rest lane h

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
