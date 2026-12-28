/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelHeads
public import QED.FourLoop.LoopB.PackedForms

/-!
# The exceptional points of a system

An equation follows from its certificate outside the zeros of the leading polynomial, and from the
elimination outside the zeros of the factors of the steps.

* `headsBad`: the zeros of the leading polynomials of a list of certificates;
* `sysBad`: these zeros and those of the factors of the steps, a finite set.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumberB

/-- The zeros of the leading polynomials of the certificates, each with its table. -/
def headsBad : List (SysTab × SysCert) → Finset ℝ := by
  classical
  exact fun l => l.foldr (fun q s => q.2.headBad q.1 ∪ s) ∅

theorem headBad_subset {q : SysTab × SysCert} : ∀ {l : List (SysTab × SysCert)}, q ∈ l →
    q.2.headBad q.1 ⊆ headsBad l
  | _ :: l, h => by
    classical
    change _ ⊆ _ ∪ headsBad l
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (headBad_subset h).trans Finset.subset_union_right

/-- **The exceptional points**: the zeros of the factors of the first `n` steps and of the leading
polynomials of the certificates `l`. -/
def sysBad (s : ℕ → PStep) (n : ℕ) (l : List (SysTab × SysCert)) : Finset ℝ := by
  classical
  exact stepBad s n ∪ headsBad l

theorem stepBad_subset (s : ℕ → PStep) (n : ℕ) (l : List (SysTab × SysCert)) :
    stepBad s n ⊆ sysBad s n l := by
  classical
  exact Finset.subset_union_left

theorem headsBad_subset (s : ℕ → PStep) (n : ℕ) (l : List (SysTab × SysCert)) :
    headsBad l ⊆ sysBad s n l := by
  classical
  exact Finset.subset_union_right

end QED.FourLoop.LoopB.NumberB

end
