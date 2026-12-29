/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Sum
public import QED.FourLoop.GroupV.SetThree.Target.Host3
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACCDBD
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACCDDB
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCBDPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCBDPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCBDPart3
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDCDB
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCCDDA
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCDCDA
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCACDDB
public meta import QED.FourLoop.LineTrace.Text

/-!
# The sum of the traces on the host 3

The terms of set 3 on this host come from 9 families: a small table of coefficients times the
polynomial of one run, with the exponents of the labels moved to their places. The kernel adds them
in packed form and compares the sum with 2 times the rows of the stored target `targetChunks3`.

* `fams`: the families; each refers to the constant `target` of a run in this folder;
* `test_eq`: **the sum of the families is 2 times the stored target**, in the form that
  `QED.FourLoop.LineTrace.sum_of_rows` uses.

The text of the small numbers is read by `targetOf` (`QED.FourLoop.LineTrace.Text`).
-/

set_option linter.style.longLine false

@[expose] public section

open QED.FourLoop.LineTrace QED.FourLoop.GroupV

namespace QED.FourLoop.GroupV.SetThree.Traces.Host3

/-- The terms with the run of `ABACDCBDPart1`. -/
noncomputable def family00 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDCBDPart1.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 9), (268435456, 7), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 8, 7, 60⟩

/-- The terms with the run of `ABACDCBDPart2`. -/
noncomputable def family01 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDCBDPart2.target, [(1, 7), (256, 7), (4096, 7), (65536, 7),
    (1048576, 7), (16777216, 8), (268435456, 8), (4294967296, 8), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 7, 6, 59⟩

/-- The terms with the run of `ABACDCBDPart3`. -/
noncomputable def family02 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDCBDPart3.target, [(1, 7), (16, 7), (256, 7), (65536, 7),
    (1048576, 7), (16777216, 8), (268435456, 7), (4294967296, 7), (68719476736, 8),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 216172782113783808, 7, 6, 59⟩

/-- The terms with the run of `ABACCDBD`. -/
noncomputable def family03 : Fam :=
  ⟨[(28823037615171174, [1])], ABACCDBD.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 10), (268435456, 8), (4294967296, 6), (68719476736, 8),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 11, 7, 59⟩

/-- The terms with the run of `ABACCDDB`. -/
noncomputable def family04 : Fam :=
  ⟨[(28823037615171174, [1])], ABACCDDB.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 11), (268435456, 8), (4294967296, 6), (68719476736, 8),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 10, 7, 60⟩

/-- The terms with the run of `ABACDCDB`. -/
noncomputable def family05 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDCDB.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 10), (268435456, 8), (4294967296, 8), (68719476736, 8),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 11, 7, 61⟩

/-- The terms with the run of `ABBCCDDA`. -/
noncomputable def family06 : Fam :=
  ⟨[(28823037615171174, [1])], ABBCCDDA.target, [(1, 7), (256, 7), (4096, 7), (65536, 6),
    (1048576, 8), (16777216, 12), (268435456, 8), (4294967296, 6), (68719476736, 8),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 9, 7, 56⟩

/-- The terms with the run of `ABBCDCDA`. -/
noncomputable def family07 : Fam :=
  ⟨[(28823037615171174, [1])], ABBCDCDA.target, [(1, 7), (256, 7), (4096, 7), (65536, 6),
    (1048576, 8), (16777216, 11), (268435456, 8), (4294967296, 8), (68719476736, 8),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 216172782113783808, 10, 7, 59⟩

/-- The terms with the run of `ABCACDDB`. -/
noncomputable def family08 : Fam :=
  ⟨[(28823037615171174, [1])], ABCACDDB.target, [(1, 7), (16, 7), (256, 7), (65536, 6),
    (1048576, 8), (16777216, 10), (268435456, 8), (4294967296, 8), (68719476736, 8),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 216172782113783808, 11, 7, 59⟩

/-- The families of the host. -/
noncomputable def fams : List Fam := [family00, family01, family02, family03, family04, family05,
  family06, family07, family08]

/-- The test of the kernel for the host. -/
noncomputable def test : Bool := sumRows (2 ^ 829 - 1) (2 ^ 92) 2 fams
  (TargetRows.rowNumbers targetChunks3)

/-- **The sum of all terms of the host is a multiple of the stored target.** -/
theorem test_eq : test = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Traces.Host3

end
