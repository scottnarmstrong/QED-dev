/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanPattern

/-!
# Group IV(c): the check of the certificates

* `checkLine_all`: **all choices of all products have a certificate**, for the open lines without
  their ends. The check is a computation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.LoopC

theorem check_vertex : (vertexTerms rU).all checkLine = true := by decide +kernel
theorem check_self : (selfTerms rU).all checkLine = true := by decide +kernel
theorem check_whole : (wholeTerms rU).all checkLine = true := by decide +kernel
theorem check_other : (chord rU 1 :: chord rU 5 :: treeTerm [12, 12, 12] ::
    insTerms [12, 12, 12]).all checkLine = true := by decide +kernel

theorem checkLine_all : ∀ b ∈ openLines, checkLine b = true := by
  have h1 := List.all_eq_true.1 check_vertex
  have h2 := List.all_eq_true.1 check_self
  have h3 := List.all_eq_true.1 check_whole
  have h4 := List.all_eq_true.1 check_other
  intro b hb
  simp only [openLines, lineTerms, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hb
  rcases hb with ((rfl | rfl | (hb | hb) | hb) | rfl) | hb
  · exact h4 _ (by simp)
  · exact h4 _ (by simp)
  · exact h1 b hb
  · exact h2 b hb
  · exact h3 b hb
  · exact h4 _ (by simp)
  · exact h4 _ (by simp [hb])

end QED.FourLoop.LoopC

end
