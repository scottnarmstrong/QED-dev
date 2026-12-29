/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient
import QED.FourLoop.GroupV.SetLimits
import QED.FourLoop.GroupV.SetTables

/-!
# The coefficients of the six sets of group V exist

`exists_isGroupVSetCoefficient` has no hypothesis. In plain words:

* **What it says.** For each of the six sets, the integral of the renormalized density with a photon
  mass and a photon cutoff, in units of `(α/π)⁴`, converges to a real number when the photon mass
  goes to zero and the cutoff to infinity, together and in any way. The number is the same for every
  electron mass.
* **What it does not say.** It says nothing about the value: no digit, no bound and no sign of the
  number is proved here. It speaks about the density of the set, which is built from the words of
  the photons; that this density is the sum of the Feynman diagrams of the set is a separate
  statement.
-/

public section

namespace QED.FourLoop.GroupV

/-- **The coefficient of each of the six sets of group V exists**: the regulated integral of the
density of the set converges to a real number when the photon mass goes to zero and the cutoff to
infinity. Nothing is said about the value of this number. -/
theorem exists_isGroupVSetCoefficient (s : SetIndex) : ∃ A : ℝ, IsGroupVSetCoefficient s A := by
  obtain ⟨_, hP⟩ := exists_table_agrees s
  exact hP.setCoefficient.1

end QED.FourLoop.GroupV
