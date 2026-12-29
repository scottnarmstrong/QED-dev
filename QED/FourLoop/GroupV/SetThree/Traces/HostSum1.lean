/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Sum
public import QED.FourLoop.GroupV.SetThree.Target.Host1
public import QED.FourLoop.GroupV.SetThree.Traces.Factors01
public import QED.FourLoop.GroupV.SetThree.Traces.Factors04
public import QED.FourLoop.GroupV.SetThree.Traces.Factors11
public import QED.FourLoop.GroupV.SetThree.Traces.Factors14
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart3
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart4
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDBCDPart5
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACDDCB
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCDDCA
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCABDDCPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABCABDDCPart2
public meta import QED.FourLoop.LineTrace.Text

/-!
# The sum of the traces on the host 1

The terms of set 3 on this host come from 13 families: a small table of coefficients times the
polynomial of one run, with the exponents of the labels moved to their places. The kernel adds them
in packed form and compares the sum with 2 times the rows of the stored target `targetChunks1`.
The products of two short factors are first added to a small table, with the same test.

* `fams`: the families; each refers to the constant `target` of a run in this folder;
* `test_eq`: **the sum of the families is 2 times the stored target**, in the form that
  `QED.FourLoop.LineTrace.sum_of_rows` uses.

The text of the small numbers is read by `targetOf` (`QED.FourLoop.LineTrace.Text`).
-/

set_option linter.style.longLine false

@[expose] public section

open QED.FourLoop.LineTrace QED.FourLoop.GroupV

namespace QED.FourLoop.GroupV.SetThree.Traces.Host1

/-- The coefficients of the small table 00. -/
noncomputable def smallText00_0 : Target := target% targetOf "
28823037615171175:0,2,1 28823037615236710:0,-2,-1 28823037615236711:0,4"

/-- The small table 00, a product of short factors. -/
noncomputable def small00 : List (ℕ × List ℤ) :=
  [smallText00_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 00: a table, and the run of a factor. -/
noncomputable def smallFamily00 : Fam :=
  ⟨[(28823037615171174, [1])], Factor05.target, [(16, 6), (256, 6), (4096, 6), (1048576, 6),
    (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6),
    (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)], [(1, 7), (65536, 7)], [], 0,
    1, 1, 5⟩

/-- The test of the kernel for the small table 00. -/
noncomputable def smallTest00 : Bool := sumCheck (2 ^ 35 - 1) (2 ^ 11) 1 [smallFamily00] small00

/-- **The small table 00 is the sum of its products.** -/
theorem smallTest00_eq : smallTest00 = true := by decide +kernel

/-- The terms with the run of `ABACDBCDPart1`. -/
noncomputable def family00 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDBCDPart1.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 7), (16777216, 8), (268435456, 7), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 6, 7, 56⟩

/-- The terms with the run of `ABACDBCDPart2`. -/
noncomputable def family01 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDBCDPart2.target, [(1, 7), (256, 7), (4096, 7), (65536, 7),
    (1048576, 8), (16777216, 8), (268435456, 7), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 6, 6, 56⟩

/-- The terms with the run of `ABACDBCDPart3`. -/
noncomputable def family02 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDBCDPart3.target, [(1, 7), (256, 7), (4096, 7), (65536, 7),
    (1048576, 7), (16777216, 9), (268435456, 8), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 7, 6, 58⟩

/-- The terms with the run of `ABACDBCDPart4`. -/
noncomputable def family03 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDBCDPart4.target, [(1, 7), (16, 7), (256, 7), (65536, 7),
    (1048576, 7), (16777216, 8), (268435456, 7), (4294967296, 8), (68719476736, 8),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 72057594037927936, 7, 6, 57⟩

/-- The terms with the run of `ABACDBCDPart5`. -/
noncomputable def family04 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDBCDPart5.target, [(1, 7), (256, 7), (4096, 7), (65536, 7),
    (1048576, 7), (16777216, 8), (268435456, 7), (4294967296, 7), (68719476736, 7),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 6, 6, 56⟩

/-- The terms with the run of `ABCABDDCPart1`. -/
noncomputable def family05 : Fam :=
  ⟨[(28823037615171174, [1])], ABCABDDCPart1.target, [(1, 7), (16, 7), (256, 7), (65536, 6),
    (1048576, 7), (16777216, 9), (268435456, 7), (4294967296, 8), (68719476736, 8),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 72057594037927936, 8, 7, 58⟩

/-- The terms with the run of `ABCABDDCPart2`. -/
noncomputable def family06 : Fam :=
  ⟨[(28823037615171174, [1])], ABCABDDCPart2.target, [(1, 7), (256, 7), (4096, 7), (65536, 6),
    (1048576, 8), (16777216, 10), (268435456, 8), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 8, 6, 59⟩

/-- The terms with the run of `ABACDDCB`. -/
noncomputable def family07 : Fam :=
  ⟨[(28823037615171174, [1])], ABACDDCB.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 10), (268435456, 9), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 10, 7, 59⟩

/-- The terms with the run of `ABBCDDCA`. -/
noncomputable def family08 : Fam :=
  ⟨[(28823037615171174, [1])], ABBCDDCA.target, [(1, 7), (256, 7), (4096, 7), (65536, 6),
    (1048576, 8), (16777216, 11), (268435456, 9), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 9, 7, 59⟩

/-- The terms with the run of `Factor04`. -/
noncomputable def family09 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor04.target, [(1, 6), (256, 7), (4096, 7),
    (65536, 6), (1048576, 6), (16777216, 11), (268435456, 9), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 7, 6, 48⟩

/-- The terms with the run of `Factor09`. -/
noncomputable def family10 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor09.target, [(1, 6), (16, 7), (256, 7),
    (65536, 6), (1048576, 6), (16777216, 8), (268435456, 8), (4294967296, 8), (68719476736, 8),
    (1099511627776, 10), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 72057594037927936, 9, 6, 51⟩

/-- The terms with the run of `Factor35`. -/
noncomputable def family11 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor35.target, [(1, 6), (256, 7), (4096, 7),
    (65536, 6), (1048576, 6), (16777216, 11), (268435456, 9), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 7, 6, 48⟩

/-- The terms with the run of `Factor39`. -/
noncomputable def family12 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor39.target, [(1, 6), (256, 7), (4096, 7),
    (65536, 6), (1048576, 6), (16777216, 10), (268435456, 8), (4294967296, 8), (68719476736, 8),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 72057594037927936, 9, 6, 51⟩

/-- The families of the host. -/
noncomputable def fams : List Fam := [family00, family01, family02, family03, family04, family05,
  family06, family07, family08, family09, family10, family11, family12]

/-- The test of the kernel for the host. -/
noncomputable def test : Bool := sumRows (2 ^ 803 - 1) (2 ^ 89) 2 fams
  (TargetRows.rowNumbers targetChunks1)

/-- **The sum of all terms of the host is a multiple of the stored target.** -/
theorem test_eq : test = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Traces.Host1

end
