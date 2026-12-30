/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointTarget

/-!
# The host inventory of the single target

A bare term has one factor and can carry multiplicity two. The products
of counterterms have more factors. The count is taken directly on the
list appearing in the final theorem.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Every term is a single factor or a nonempty product of several factors. -/
theorem factors_nonempty : ∀ x ∈ otherFiveTerms, x.2.2 ≠ [] := by decide +kernel

/-- Counts of the single words and products on each host. -/
def inventory (k : Fin 17) : ℕ × ℕ :=
  let terms := otherFiveTerms.filter fun x => x.1 = k
  (terms.countP fun x => x.2.2.length == 1, terms.countP fun x => 1 < x.2.2.length)

/-- All seventeen hosts contribute to the target. Only three have products. -/
theorem inventory_eq : List.ofFn inventory =
    [(11, 249), (24, 40), (24, 80), (35, 0), (4, 0), (25, 0), (4, 0), (18, 0),
      (8, 0), (7, 0), (4, 0), (15, 0), (15, 0), (25, 0), (15, 0), (4, 0), (11, 0)] := by
  decide +kernel

/-- The 478 bare diagrams are represented by 249 terms, with 369 additional products. -/
theorem term_counts : otherFiveTerms.length = 618 ∧
    (otherFiveTerms.countP fun x => x.2.2.length == 1) = 249 ∧
    (otherFiveTerms.countP fun x => 1 < x.2.2.length) = 369 := by decide +kernel

/-- Total multiplicity of the bare words in the target. -/
theorem bare_multiplicity :
    ((otherFiveTerms.filter fun x => x.2.2.length == 1).map fun x => x.2.1).sum = 478 := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
