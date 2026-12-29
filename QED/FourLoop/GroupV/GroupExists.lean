/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient
import QED.FourLoop.GroupV.Link.WholeGroup
import QED.FourLoop.GroupV.SetsExist

/-!
# The coefficient of group V exists

`exists_isGroupVCoefficient` has no hypothesis. In plain words:

* **What it says.** Group V consists of the four-loop vertex diagrams that are one-particle
  irreducible and have one open electron line and no closed electron loop, together with their
  counterterm diagrams, in the theory with electrons only. With regulators, the magnetic moment of
  all these diagrams together converges to a real number when the regulators are removed in the
  order of `IsGroupVCoefficient`. This number is the contribution of group V to the coefficient of
  `(α/π)⁴` of the electron `g/2 - 1`.
* **What it does not say.** It says nothing about the value: no digit, no bound and no sign of the
  number is proved here. It also says nothing about the other groups.
* **What it does not depend on.** The number is the sum of the coefficients of the six sets. The
  statement for the group does not mention the sets. The proof does not split the counterterm at the
  external vertex into parts for the sets. Each set contains its share of the inverse of the charge,
  and only the sum of all six is compared with the counterterm.
-/

public section

namespace QED.FourLoop.GroupV

/-- **Group V from the six integrals.** If the regulated integral of each of the six sets converges
to `A s`, then the diagrams of group V with their counterterm diagrams contribute `∑ s, A s` to the
coefficient of `(α/π)⁴` of the electron `g/2 - 1`. -/
theorem isGroupVCoefficient_of_integrals {A : SetIndex → ℝ}
    (h : ∀ s, IsGroupVSetCoefficient s (A s)) : IsGroupVCoefficient (∑ s, A s) :=
  isGroupVCoefficient_sum Link.isSumOfSets h

/-- **The coefficient of group V exists**: the diagrams of group V with their counterterm diagrams
contribute a real number to the coefficient of `(α/π)⁴` of the electron `g/2 - 1`. Nothing is said
about the value of this number. -/
theorem exists_isGroupVCoefficient : ∃ A : ℝ, IsGroupVCoefficient A := by
  choose A hA using exists_isGroupVSetCoefficient
  exact ⟨_, isGroupVCoefficient_of_integrals hA⟩

end QED.FourLoop.GroupV
