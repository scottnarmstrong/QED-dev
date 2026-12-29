/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FaceBound
public import QED.FourLoop.GroupV.SetThreeFamily
public import QED.FourLoop.GroupV.ValueTable
import QED.FourLoop.GroupV.Agreement
import QED.FourLoop.GroupV.ReferenceAgreement
import QED.FourLoop.GroupV.Link.SetThree

/-!
# The coefficient of set 3 as a limit in the dimension

Set 3 is defined by its Feynman diagrams in four dimensions with regulators. If its renormalized
moments vanish at the hard and soft faces, then its coefficient is the limit, as the dimension goes
to four, of a table of dimensionally regularized integrals that agrees with the words of the set.
-/

@[expose] public section

open Filter Topology
open QED.FourLoop.ProperTime
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree

open Word RealDim

/-- **The limit of the table in the dimension is the coefficient of set 3.** The first hypothesis is
the vanishing of the renormalized moments when photons become hard or soft at the same rate. -/
theorem isSetThreeFamilyCoefficient_of_table
    (hface : ∀ c, IsInSet 2 c → ∀ d ∈ dimBand, ∀ hard, VanishesAtFaces wickWords c hard d)
    {P : ValueTable} (hP : P.Agrees wickWords 2) {A : ℝ}
    (hA : Tendsto P.sum toFour (𝓝 (A : ℂ))) : IsSetThreeFamilyCoefficient A :=
  isSetThreeFamilyCoefficient_of_link Link.isSetThreeLink <|
    (hP.isGroupVSetCoefficient_iff (isDominated_of_vanishesAtFaces hface)
      (fun _ ht => density_eq_of_agreesOnSet reference_agreesOnSet_wickWords ht)
      EventuallyEq.rfl A).mpr hA

end QED.FourLoop.GroupV.SetThree

end
