/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetOneFamily
public import QED.FourLoop.GroupV.ValueTable
public import QED.FourLoop.GroupV.Words
import QED.FourLoop.GroupV.Link.SetOne
import QED.FourLoop.GroupV.SetLimits
import QED.FourLoop.GroupV.SetsExist

/-!
# The coefficient of set 1 as a limit in the dimension

Set 1 is defined by its Feynman diagrams in four dimensions with regulators. Its coefficient is the
limit, as the dimension goes to four, of any table of dimensionally regularized integrals that
agrees with the words of the set (`isSetOneFamilyCoefficient_of_table`). There is no other premise:
the limits for hard and soft photons and the link with the diagrams are proved. So the coefficient
exists (`exists_isSetOneFamilyCoefficient`). Nothing is said about its value.
-/

public section

open Filter Topology
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetOne

open Word

/-- **The limit of the table in the dimension is the coefficient of set 1.** -/
theorem isSetOneFamilyCoefficient_of_table {P : ValueTable} (hP : P.Agrees wickWords 0) {A : ℝ}
    (hA : Tendsto P.sum toFour (𝓝 (A : ℂ))) : IsSetOneFamilyCoefficient A :=
  isSetOneFamilyCoefficient_of_link Link.isSetOneLink ((hP.setCoefficient.2 A).mpr hA)

/-- **The coefficient of set 1 exists**: the 148 diagrams of set 1, with their 312 counterterm
diagrams, contribute a real number to the coefficient of `(α/π)⁴` of the electron `g/2 - 1`. No
digit, no bound and no sign of this number is proved here. -/
theorem exists_isSetOneFamilyCoefficient : ∃ A : ℝ, IsSetOneFamilyCoefficient A :=
  (exists_isGroupVSetCoefficient 0).imp fun _ =>
    isSetOneFamilyCoefficient_of_link Link.isSetOneLink

end QED.FourLoop.GroupV.SetOne
