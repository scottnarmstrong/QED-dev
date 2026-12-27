/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyEqual
public import QED.FourLoop.SetThree.Num.AssemblyPairs
public import QED.FourLoop.SetThree.Num.CtRed.Slopes
public import QED.FourLoop.SetThree.Num.LinkI0
public import QED.FourLoop.SetThree.Num.ProductRows
public import QED.FourLoop.SetThree.Num.RowTable

/-!
# The bare densities and the rows of the assembly

* `pairComb`: the bare densities of the 19 pairs by labels, with the proof `pairComb_small`;
* `allRows`: all rows which the finite checks can use: the table of the rows, the equalities by
  changes of the momenta, the equality of the products of two bubbles in the families `i` and `a`,
  the eight labels of the sectors 25 and 26 with a raised massive line, and the fifteen products of
  integrals. The proof is `allRows_holds`.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

open CtRed

/-! ### The bare densities -/

/-- The bare density of the family `a` with the massive photon `0` by labels. -/
noncomputable def bareA0 : Comb := rightComb CutA0.box CutA0.q 1 0 CutA0.masters

/-- The bare density of the family `a` with the massive photon `1` by labels. -/
noncomputable def bareA1 : Comb := rightComb CutA1.box CutA1.q 1 1 CutA1.masters

/-- The bare density of the family `b` with the massive photon `0` by labels. -/
noncomputable def bareB0 : Comb := rightComb CutB0.box CutB0.q 1 3 CutB0.masters

/-- The bare density of the family `b` with the massive photon `1` by labels. -/
noncomputable def bareB1 : Comb := rightComb CutB1.box CutB1.q 1 4 CutB1.masters

/-- The bare density of the family `b` with the massive photon `2` by labels. -/
noncomputable def bareB2 : Comb := rightComb CutB2.box CutB2.q 1 5 CutB2.masters

/-- The bare density of the family `c` with the massive photon `0` by labels. -/
noncomputable def bareC0 : Comb := rightComb CutC0.box CutC0.q 1 6 CutC0.masters

/-- The bare density of the family `c` with the massive photon `1` by labels. -/
noncomputable def bareC1 : Comb := rightComb CutC1.box CutC1.q 1 7 CutC1.masters

/-- The bare density of the family `d` with the massive photon `0` by labels. -/
noncomputable def bareD0 : Comb := rightComb CutD0.box CutD0.q 1 9 CutD0.masters

/-- The bare density of the family `d` with the massive photon `1` by labels. -/
noncomputable def bareD1 : Comb := rightComb CutD1.box CutD1.q 1 10 CutD1.masters

/-- The bare density of the family `d` with the massive photon `2` by labels. -/
noncomputable def bareD2 : Comb := rightComb CutD2.box CutD2.q 1 11 CutD2.masters

/-- The bare density of the family `g` with the massive photon `0` by labels. -/
noncomputable def bareG0 : Comb := rightComb CutG0.box CutG0.q 1 12 CutG0.masters

/-- The bare density of the family `g` with the massive photon `2` by labels. -/
noncomputable def bareG2 : Comb := rightComb CutG2.box CutG2.q 1 14 CutG2.masters

/-- The bare density of the family `h` with the massive photon `0` by labels. -/
noncomputable def bareH0 : Comb := rightComb CutH0.box CutH0.q 1 15 CutH0.masters

/-- The bare density of the family `h` with the massive photon `1` by labels. -/
noncomputable def bareH1 : Comb := rightComb CutH1.box CutH1.q 1 16 CutH1.masters

/-- The bare density of the family `i` with the massive photon `0` by labels. -/
noncomputable def bareI0 : Comb := rightComb CutI0.box CutI0.q 1 18 CutI0.masters

/-- The bare density of the family `i` with the massive photon `1` by labels. -/
noncomputable def bareI1 : Comb := rightComb CutI1.box CutI1.q 1 19 CutI1.masters

/-- The bare density of the family `j` with the massive photon `0` by labels. -/
noncomputable def bareJ0 : Comb := rightComb CutJ0.box CutJ0.q 1 21 CutJ0.masters

/-- The bare density of the family `j` with the massive photon `1` by labels. -/
noncomputable def bareJ1 : Comb := rightComb CutJ1.box CutJ1.q 1 22 CutJ1.masters

/-- The bare density of the family `j` with the massive photon `2` by labels. -/
noncomputable def bareJ2 : Comb := rightComb CutJ2.box CutJ2.q 1 23 CutJ2.masters

/-- **The bare densities by labels.** The families `4` and `5` are mirror images, and the pairs
which are not in `pairs` are not used. -/
noncomputable def pairComb : Fin 10 → Fin 3 → Comb :=
  ![![bareA0, bareA1, []], ![bareB0, bareB1, bareB2], ![bareC0, bareC1, []],
    ![bareD0, bareD1, bareD2], ![[], [], []], ![[], [], []], ![bareG0, [], bareG2],
    ![bareH0, bareH1, []], ![bareI0, bareI1, []], ![bareJ0, bareJ1, bareJ2]]

/-- **Each bare density of `pairs` is the combination of labels**, up to a remainder which tends to
zero. -/
theorem pairComb_small : ∀ u ∈ pairs, Small badSet fun d T =>
    (bareVal d T u.1 u.2.1).re - (pairComb u.1 u.2.1).val prob d T := by
  simp only [pairs, List.forall_mem_cons]
  exact ⟨small_A0, small_A1, small_B0, small_B1, small_B2, small_C0, small_C1, small_D0, small_D1,
    small_D2, small_G0, small_G2, small_H0, small_H1, small_I0, small_I1, small_J0, small_J1,
    small_J2, List.forall_mem_nil _⟩

/-! ### The rows -/

/-- The order of the rows which are exact: any number is possible. -/
def exactOrder : ℤ := 20

/-- The equalities by changes of the momenta, as rows. -/
noncomputable def equalRows : List Row :=
  (equalData.flatMap Prod.snd).map fun u => .ofLabel u.1 [(fun _ _ => 1, u.2)] exactOrder

theorem equalRows_holds : ∀ r ∈ equalRows, r.Holds prob badSet := fun r hr => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
  exact holds_equal hu _

/-- The eight labels of the sectors 25 and 26 with a raised massive line, which occur in the
derivatives of the masters, as rows. -/
noncomputable def raisedRows : List Row :=
  [.ofLabel 1745525237354 (polyComb 1 qM1J40
      (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [0, 0, 3, 0, 3])]))) exactOrder,
    .ofLabel 1745475757946 (polyComb 1 qM1J40
      (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [1, 1, 0, 1, 0])]))) exactOrder,
    .ofLabel 1745493714538 (polyComb 1 qM1J40
      (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [0, 0, 2, 2, 1])]))) exactOrder,
    .ofLabel 1745525245544 (polyComb 1 qM1J22
      (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [0, 0, 3, 0, 3])]))) exactOrder,
    .ofLabel 1745475766136 (polyComb 1 qM1J22
      (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [1, 1, 0, 1, 0])]))) exactOrder,
    .ofLabel 1745493722728 (polyComb 1 qM1J22
      (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [0, 0, 2, 2, 1])]))) exactOrder,
    .ofLabel 1814213072534 (polyComb 1 dS30021
      rS30021) exactOrder,
    .ofLabel 1814213138054 (polyComb 1 dS20121
      rS20121) exactOrder]

theorem raisedRows_holds : ∀ r ∈ raisedRows, r.Holds prob badSet := by
  simp only [raisedRows, List.forall_mem_cons]
  exact ⟨holds_red der40_00303 (by unfold qM1J40; isFacs) _,
    holds_red der40_11010 (by unfold qM1J40; isFacs) _,
    holds_red der40_00221 (by unfold qM1J40; isFacs) _,
    holds_red der22_00303 (by unfold qM1J22; isFacs) _,
    holds_red der22_11010 (by unfold qM1J22; isFacs) _,
    holds_red der22_00221 (by unfold qM1J22; isFacs) _,
    holds_red red30021 (by unfold dS30021; isFacs) _,
    holds_red red20121 (by unfold dS20121; isFacs) _,
    List.forall_mem_nil _⟩

/-- The label of the family `i` which is a label of the family `a`. -/
noncomputable def rowI0 : Row := .ofLabel 1260161295975 [(fun _ _ => 1, 27773068647)] exactOrder

theorem rowI0_holds : rowI0.Holds prob badSet :=
  Row.holds_of_eq (Near.of_forall fun _ hd _ hT => labelVal_i0_a0 hd hT) _

/-- **All rows of the assembly.** -/
noncomputable def allRows : List Row :=
  rowTable ++ (rowI0 :: (raisedRows ++ (productRows exactOrder ++ equalRows)))

theorem allRows_holds : ∀ r ∈ allRows, r.Holds prob badSet := fun r hr => by
  simp only [allRows, List.mem_append, List.mem_cons] at hr
  rcases hr with h | rfl | h | h | h
  · exact rowTable_holds r h
  · exact rowI0_holds
  · exact raisedRows_holds r h
  · exact productRows_holds _ r h
  · exact equalRows_holds r h

end QED.FourLoop.SetThree.Num

end
