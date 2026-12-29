/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Sum
public import QED.FourLoop.GroupV.SetThree.Target.Host0
public import QED.FourLoop.GroupV.SetThree.Traces.Factors01
public import QED.FourLoop.GroupV.SetThree.Traces.Factors02
public import QED.FourLoop.GroupV.SetThree.Traces.Factors06
public import QED.FourLoop.GroupV.SetThree.Traces.Factors07
public import QED.FourLoop.GroupV.SetThree.Traces.Factors08
public import QED.FourLoop.GroupV.SetThree.Traces.Factors09
public import QED.FourLoop.GroupV.SetThree.Traces.Factors10
public import QED.FourLoop.GroupV.SetThree.Traces.Factors11
public import QED.FourLoop.GroupV.SetThree.Traces.Factors12
public import QED.FourLoop.GroupV.SetThree.Traces.Factors16
public import QED.FourLoop.GroupV.SetThree.Traces.Factors17
public import QED.FourLoop.GroupV.SetThree.Traces.Factors18
public import QED.FourLoop.GroupV.SetThree.Traces.Factors19
public import QED.FourLoop.GroupV.SetThree.Traces.Factors20
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACBDCDPart1
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACBDCDPart2
public import QED.FourLoop.GroupV.SetThree.Traces.WordABACBDDC
public import QED.FourLoop.GroupV.SetThree.Traces.WordABBCADDC
public meta import QED.FourLoop.LineTrace.Text

/-!
# The sum of the traces on the host 0

The terms of set 3 on this host come from 48 families: a small table of coefficients times the
polynomial of one run, with the exponents of the labels moved to their places. The kernel adds them
in packed form and compares the sum with 4 times the rows of the stored target `targetChunks0`.
The products of two short factors are first added to 14 small tables, with the same test.

* `fams`: the families; each refers to the constant `target` of a run in this folder;
* `test_eq`: **the sum of the families is 4 times the stored target**, in the form that
  `QED.FourLoop.LineTrace.sum_of_rows` uses.

The text of the small numbers is read by `targetOf` (`QED.FourLoop.LineTrace.Text`).
-/

set_option linter.style.longLine false

@[expose] public section

open QED.FourLoop.LineTrace QED.FourLoop.GroupV

namespace QED.FourLoop.GroupV.SetThree.Traces.Host0

/-- The coefficients of the small table 00. -/
noncomputable def smallText00_0 : Target := target% targetOf "
28823037615175270:0,2,1 28824137126798950:0,-2,-1 28824137126803046:0,4"

/-- The small table 00, a product of short factors. -/
noncomputable def small00 : List (ℕ × List ℤ) :=
  [smallText00_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 00: a table, and the run of a factor. -/
noncomputable def smallFamily00 : Fam :=
  ⟨[(28823037615171174, [1])], Factor01.target, [(1, 6), (16, 6), (256, 6), (65536, 6),
    (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)], [(4096, 7),
    (1099511627776, 7)], [], 0, 1, 1, 5⟩

/-- The test of the kernel for the small table 00. -/
noncomputable def smallTest00 : Bool := sumCheck (2 ^ 35 - 1) (2 ^ 11) 1 [smallFamily00] small00

/-- **The small table 00 is the sum of its products.** -/
theorem smallTest00_eq : smallTest00 = true := by decide +kernel

/-- The coefficients of the small table 01. -/
noncomputable def smallText01_0 : Target := target% targetOf "
28823037615171430:0,2,1 28823041910138470:0,-2,-1 28823041910138726:0,4"

/-- The small table 01, a product of short factors. -/
noncomputable def small01 : List (ℕ × List ℤ) :=
  [smallText01_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 01: a table, and the run of a factor. -/
noncomputable def smallFamily01 : Fam :=
  ⟨[(28823037615171174, [1])], Factor16.target, [(1, 6), (16, 6), (4096, 6), (65536, 6),
    (1048576, 6), (16777216, 6), (268435456, 6), (68719476736, 6), (1099511627776, 6),
    (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)], [(256, 7), (4294967296, 7)],
    [], 0, 1, 1, 5⟩

/-- The test of the kernel for the small table 01. -/
noncomputable def smallTest01 : Bool := sumCheck (2 ^ 35 - 1) (2 ^ 11) 1 [smallFamily01] small01

/-- **The small table 01 is the sum of its products.** -/
theorem smallTest01_eq : smallTest01 = true := by decide +kernel

/-- The coefficients of the small table 02. -/
noncomputable def smallText02_0 : Target := target% targetOf "
28823037615175526:0,4,4,1 28823041910142566:0,-4,-4,-1 28823041910142822:0,8,4
28824137126799206:0,-4,-4,-1 28824137126803302:0,8,4 28824141421766246:0,4,4,1
28824141421766502:0,-8,-4 28824141421770342:0,-8,-4 28824141421770598:0,16"

/-- The small table 02, a product of short factors. -/
noncomputable def small02 : List (ℕ × List ℤ) :=
  [smallText02_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 02: a table, and the run of a factor. -/
noncomputable def smallFamily02 : Fam :=
  ⟨small01, Factor01.target, [(1, 6), (16, 6), (256, 6), (65536, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (17592186044416, 6), (281474976710656, 6),
    (4503599627370496, 6)], [(4096, 7), (1099511627776, 7)], [], 0, 1, 1, 5⟩

/-- The test of the kernel for the small table 02. -/
noncomputable def smallTest02 : Bool := sumCheck (2 ^ 57 - 1) (2 ^ 14) 1 [smallFamily02] small02

/-- **The small table 02 is the sum of its products.** -/
theorem smallTest02_eq : smallTest02 = true := by decide +kernel

/-- The coefficients of the small table 03. -/
noncomputable def smallText03_0 : Target := target% targetOf "
28823041910142822:0,4,2 28823106334652262:0,0,2,1 28823110629615462:0,-4,-2
28823110629619302:0,-4,-2 28823110629619558:0,4 28824137126803302:0,4,2 28824141421766502:0,-4,-2
28824141421770342:0,-4,-2 28824141421770598:0,4 28824205846275942:0,-4,-2 28824205846279782:0,-4,-2
28824205846280038:0,4 28824210141239142:0,4,2 28824210141242982:0,8,2,-1 28824210141243238:0,0,4
28824210141246822:0,4,2 28824210141247078:0,0,4 28824210141247334:0,-16"

/-- The small table 03, a product of short factors. -/
noncomputable def small03 : List (ℕ × List ℤ) :=
  [smallText03_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 03: a table, and the run of a factor. -/
noncomputable def smallFamily03 : Fam :=
  ⟨[(28823037615171174, [1])], Factor21.target, [(1, 6), (16, 6), (256, 7), (65536, 6),
    (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 0, 2, 2, 12⟩

/-- The test of the kernel for the small table 03. -/
noncomputable def smallTest03 : Bool := sumCheck (2 ^ 85 - 1) (2 ^ 21) 2 [smallFamily03] small03

/-- **The small table 03 is the sum of its products.** -/
theorem smallTest03_eq : smallTest03 = true := by decide +kernel

/-- The coefficients of the small table 04. -/
noncomputable def smallText04_0 : Target := target% targetOf "
28823037615306343:0,16,16,4 28823037615371878:0,16,44,36,11,1 28823037615371879:0,-48,-64,-28,-4
28823037615437413:0,-32,-60,-40,-11,-1 28823037615437414:0,-80,-128,-68,-12
28824137126930023:0,-16,-16,-4 28824137126934119:0,32,16 28824137126995558:0,-16,-44,-36,-11,-1
28824137126995559:0,48,64,28,4 28824137126999654:0,32,72,36,4 28824137126999655:0,-96,-80,-16
28824137127061093:0,32,60,40,11,1 28824137127061094:0,80,128,68,12
28824137127065189:0,-64,-88,-36,-4 28824137127065190:0,-160,-176,-48"

/-- The small table 04, a product of short factors. -/
noncomputable def small04 : List (ℕ × List ℤ) :=
  [smallText04_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 04: a table, and the run of a factor. -/
noncomputable def smallFamily04 : Fam :=
  ⟨small00, Factor23.target, [(1, 7), (16, 6), (256, 6), (4096, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 11)], [], 0, 3, 4, 25⟩

/-- The test of the kernel for the small table 04. -/
noncomputable def smallTest04 : Bool := sumCheck (2 ^ 303 - 1) (2 ^ 43) 64 [smallFamily04] small04

/-- **The small table 04 is the sum of its products.** -/
theorem smallTest04_eq : smallTest04 = true := by decide +kernel

/-- The coefficients of the small table 05. -/
noncomputable def smallText05_0 : Target := target% targetOf "
28822011117991782:0,4,4,1 28823041910142822:0,-4,-4,-1 28823046205109862:0,4,4,1
28823046205110118:0,-8,-4 28823110629619558:0,8 28823114924582502:0,-4,-4,-1 28823114924582758:0,8,4
28823114924586598:0,8,4 28823114924586854:0,-16"

/-- The small table 05, a product of short factors. -/
noncomputable def small05 : List (ℕ × List ℤ) :=
  [smallText05_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 05: a table, and the run of a factor. -/
noncomputable def smallFamily05 : Fam :=
  ⟨[(28823037615171174, [1])], Factor25.target, [(1, 6), (16, 6), (256, 7), (65536, 6),
    (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 8), (68719476736, 7),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(4096, 7)], [], 0, 2, 2, 12⟩

/-- The test of the kernel for the small table 05. -/
noncomputable def smallTest05 : Bool := sumCheck (2 ^ 85 - 1) (2 ^ 21) 2 [smallFamily05] small05

/-- **The small table 05 is the sum of its products.** -/
theorem smallTest05_eq : smallTest05 = true := by decide +kernel

/-- The coefficients of the small table 06. -/
noncomputable def smallText06_0 : Target := target% targetOf "
28824137126803302:0,4,2 28824141421770342:0,-4,-2 28824141421770598:0,8 28825236638426982:0,4,4,1
28825236638431078:0,-8,-4 28825240933394022:0,-4,-4,-1 28825240933394278:0,8,4
28825240933398118:0,8,4 28825240933398374:0,-16"

/-- The small table 06, a product of short factors. -/
noncomputable def small06 : List (ℕ × List ℤ) :=
  [smallText06_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 06: a table, and the run of a factor. -/
noncomputable def smallFamily06 : Fam :=
  ⟨small01, Factor27.target, [(1, 6), (16, 6), (256, 6), (4096, 7), (65536, 6), (1048576, 6),
    (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(1099511627776, 8)], [], 0, 1, 1, 6⟩

/-- The test of the kernel for the small table 06. -/
noncomputable def smallTest06 : Bool := sumCheck (2 ^ 61 - 1) (2 ^ 15) 2 [smallFamily06] small06

/-- **The small table 06 is the sum of its products.** -/
theorem smallTest06_eq : smallTest06 = true := by decide +kernel

/-- The coefficients of the small table 07. -/
noncomputable def smallText07_0 : Target := target% targetOf "
28823037615171190:0,2,1 28823037631948390:0,-2,-1 28823037631948406:0,4"

/-- The small table 07, a product of short factors. -/
noncomputable def small07 : List (ℕ × List ℤ) :=
  [smallText07_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 07: a table, and the run of a factor. -/
noncomputable def smallFamily07 : Fam :=
  ⟨[(28823037615171174, [1])], Factor28.target, [(1, 6), (256, 6), (4096, 6), (65536, 6),
    (1048576, 6), (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6),
    (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)], [(16, 7), (16777216, 7)], [],
    0, 1, 1, 5⟩

/-- The test of the kernel for the small table 07. -/
noncomputable def smallTest07 : Bool := sumCheck (2 ^ 35 - 1) (2 ^ 11) 1 [smallFamily07] small07

/-- **The small table 07 is the sum of its products.** -/
theorem smallTest07_eq : smallTest07 = true := by decide +kernel

/-- The coefficients of the small table 08. -/
noncomputable def smallText08_0 : Target := target% targetOf "
28823041910138742:0,4,2 28823041926915942:0,-4,-2 28823041926915958:0,8 28823046205105782:0,4,4,1
28823046205106038:0,-8,-4 28823046221882982:0,-4,-4,-1 28823046221882998:0,8,4
28823046221883238:0,8,4 28823046221883254:0,-16"

/-- The small table 08, a product of short factors. -/
noncomputable def small08 : List (ℕ × List ℤ) :=
  [smallText08_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 08: a table, and the run of a factor. -/
noncomputable def smallFamily08 : Fam :=
  ⟨small07, Factor29.target, [(1, 6), (16, 6), (256, 7), (4096, 6), (65536, 6), (1048576, 6),
    (16777216, 6), (268435456, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(4294967296, 8)], [], 0, 1, 1, 6⟩

/-- The test of the kernel for the small table 08. -/
noncomputable def smallTest08 : Bool := sumCheck (2 ^ 61 - 1) (2 ^ 15) 2 [smallFamily08] small08

/-- **The small table 08 is the sum of its products.** -/
theorem smallTest08_eq : smallTest08 = true := by decide +kernel

/-- The coefficients of the small table 09. -/
noncomputable def smallText09_0 : Target := target% targetOf "
28823041910142838:0,8,8,2 28823041926920038:0,-8,-8,-2 28823041926920054:0,16,8
28823046205109878:0,8,12,6,1 28823046205110134:0,-16,-16,-4 28823046221887078:0,-8,-12,-6,-1
28823046221887094:0,16,16,4 28823046221887334:0,16,16,4 28823046221887350:0,-32,-16
28824141421766518:0,-8,-8,-2 28824141421770614:0,16,8 28824141438543718:0,8,8,2
28824141438543734:0,-16,-8 28824141438547814:0,-16,-8 28824141438547830:0,32
28824145716733558:0,-8,-12,-6,-1 28824145716733814:0,16,16,4 28824145716737654:0,16,16,4
28824145716737910:0,-32,-16 28824145733510758:0,8,12,6,1 28824145733510774:0,-16,-16,-4
28824145733511014:0,-16,-16,-4 28824145733511030:0,32,16 28824145733514854:0,-16,-16,-4
28824145733514870:0,32,16 28824145733515110:0,32,16 28824145733515126:0,-64"

/-- The small table 09, a product of short factors. -/
noncomputable def small09 : List (ℕ × List ℤ) :=
  [smallText09_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 09: a table, and the run of a factor. -/
noncomputable def smallFamily09 : Fam :=
  ⟨small08, Factor01.target, [(1, 6), (16, 6), (256, 6), (65536, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (17592186044416, 6), (281474976710656, 6),
    (4503599627370496, 6)], [(4096, 7), (1099511627776, 7)], [], 0, 1, 1, 5⟩

/-- The test of the kernel for the small table 09. -/
noncomputable def smallTest09 : Bool := sumCheck (2 ^ 91 - 1) (2 ^ 18) 1 [smallFamily09] small09

/-- **The small table 09 is the sum of its products.** -/
theorem smallTest09_eq : smallTest09 = true := by decide +kernel

/-- The coefficients of the small table 10. -/
noncomputable def smallText10_0 : Target := target% targetOf "
28823037615171446:0,4,4,1 28823037631948646:0,-4,-4,-1 28823037631948662:0,8,4
28823041910138486:0,-4,-4,-1 28823041910138742:0,8,4 28823041926915686:0,4,4,1
28823041926915702:0,-8,-4 28823041926915942:0,-8,-4 28823041926915958:0,16"

/-- The small table 10, a product of short factors. -/
noncomputable def small10 : List (ℕ × List ℤ) :=
  [smallText10_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 10: a table, and the run of a factor. -/
noncomputable def smallFamily10 : Fam :=
  ⟨small07, Factor16.target, [(1, 6), (16, 6), (4096, 6), (65536, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6), (281474976710656, 6),
    (4503599627370496, 6)], [(256, 7), (4294967296, 7)], [], 0, 1, 1, 5⟩

/-- The test of the kernel for the small table 10. -/
noncomputable def smallTest10 : Bool := sumCheck (2 ^ 57 - 1) (2 ^ 14) 1 [smallFamily10] small10

/-- **The small table 10 is the sum of its products.** -/
theorem smallTest10_eq : smallTest10 = true := by decide +kernel

/-- The coefficients of the small table 11. -/
noncomputable def smallText11_0 : Target := target% targetOf "
28823037615175542:0,8,12,6,1 28823037631952742:0,-8,-12,-6,-1 28823037631952758:0,16,16,4
28823041910142582:0,-8,-12,-6,-1 28823041910142838:0,16,16,4 28823041926919782:0,8,12,6,1
28823041926919798:0,-16,-16,-4 28823041926920038:0,-16,-16,-4 28823041926920054:0,32,16
28824137126799222:0,-8,-12,-6,-1 28824137126803318:0,16,16,4 28824137143576422:0,8,12,6,1
28824137143576438:0,-16,-16,-4 28824137143580518:0,-16,-16,-4 28824137143580534:0,32,16
28824141421766262:0,8,12,6,1 28824141421766518:0,-16,-16,-4 28824141421770358:0,-16,-16,-4
28824141421770614:0,32,16 28824141438543462:0,-8,-12,-6,-1 28824141438543478:0,16,16,4
28824141438543718:0,16,16,4 28824141438543734:0,-32,-16 28824141438547558:0,16,16,4
28824141438547574:0,-32,-16 28824141438547814:0,-32,-16 28824141438547830:0,64"

/-- The small table 11, a product of short factors. -/
noncomputable def small11 : List (ℕ × List ℤ) :=
  [smallText11_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 11: a table, and the run of a factor. -/
noncomputable def smallFamily11 : Fam :=
  ⟨small10, Factor01.target, [(1, 6), (16, 6), (256, 6), (65536, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (17592186044416, 6), (281474976710656, 6),
    (4503599627370496, 6)], [(4096, 7), (1099511627776, 7)], [], 0, 1, 1, 5⟩

/-- The test of the kernel for the small table 11. -/
noncomputable def smallTest11 : Bool := sumCheck (2 ^ 91 - 1) (2 ^ 18) 1 [smallFamily11] small11

/-- **The small table 11 is the sum of its products.** -/
theorem smallTest11_eq : smallTest11 = true := by decide +kernel

/-- The coefficients of the small table 12. -/
noncomputable def smallText12_0 : Target := target% targetOf "
28823037615302263:0,16,16,4 28823037615367798:0,16,44,36,11,1 28823037615367799:0,-48,-64,-28,-4
28823037615433333:0,-32,-60,-40,-11,-1 28823037615433334:0,-80,-128,-68,-12
28823037632079463:0,-16,-16,-4 28823037632079479:0,32,16 28823037632144998:0,-16,-44,-36,-11,-1
28823037632144999:0,48,64,28,4 28823037632145014:0,32,72,36,4 28823037632145015:0,-96,-80,-16
28823037632210533:0,32,60,40,11,1 28823037632210534:0,80,128,68,12
28823037632210549:0,-64,-88,-36,-4 28823037632210550:0,-160,-176,-48"

/-- The small table 12, a product of short factors. -/
noncomputable def small12 : List (ℕ × List ℤ) :=
  [smallText12_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 12: a table, and the run of a factor. -/
noncomputable def smallFamily12 : Fam :=
  ⟨small07, Factor23.target, [(1, 7), (16, 6), (256, 6), (4096, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 11)], [], 0, 3, 4, 25⟩

/-- The test of the kernel for the small table 12. -/
noncomputable def smallTest12 : Bool := sumCheck (2 ^ 303 - 1) (2 ^ 43) 64 [smallFamily12] small12

/-- **The small table 12 is the sum of its products.** -/
theorem smallTest12_eq : smallTest12 = true := by decide +kernel

/-- The coefficients of the small table 13. -/
noncomputable def smallText13_0 : Target := target% targetOf "
28824137126803318:0,8,8,2 28824137143580518:0,-8,-8,-2 28824137143580534:0,16,8
28824141421770358:0,-8,-8,-2 28824141421770614:0,16,8 28824141438547558:0,8,8,2
28824141438547574:0,-16,-8 28824141438547814:0,-16,-8 28824141438547830:0,32
28825236638426998:0,8,12,6,1 28825236638431094:0,-16,-16,-4 28825236655204198:0,-8,-12,-6,-1
28825236655204214:0,16,16,4 28825236655208294:0,16,16,4 28825236655208310:0,-32,-16
28825240933394038:0,-8,-12,-6,-1 28825240933394294:0,16,16,4 28825240933398134:0,16,16,4
28825240933398390:0,-32,-16 28825240950171238:0,8,12,6,1 28825240950171254:0,-16,-16,-4
28825240950171494:0,-16,-16,-4 28825240950171510:0,32,16 28825240950175334:0,-16,-16,-4
28825240950175350:0,32,16 28825240950175590:0,32,16 28825240950175606:0,-64"

/-- The small table 13, a product of short factors. -/
noncomputable def small13 : List (ℕ × List ℤ) :=
  [smallText13_0].flatMap fun t => t.map fun g => (g.1, (g.2.headD (0, [])).2)

/-- A product whose sum is the small table 13: a table, and the run of a factor. -/
noncomputable def smallFamily13 : Fam :=
  ⟨small10, Factor27.target, [(1, 6), (16, 6), (256, 6), (4096, 7), (65536, 6), (1048576, 6),
    (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(1099511627776, 8)], [], 0, 1, 1, 6⟩

/-- The test of the kernel for the small table 13. -/
noncomputable def smallTest13 : Bool := sumCheck (2 ^ 97 - 1) (2 ^ 19) 2 [smallFamily13] small13

/-- **The small table 13 is the sum of its products.** -/
theorem smallTest13_eq : smallTest13 = true := by decide +kernel

/-- The terms with the run of `ABACBDCDPart1`. -/
noncomputable def family00 : Fam :=
  ⟨[(28823037615171174, [1])], ABACBDCDPart1.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 9), (268435456, 7), (4294967296, 7), (68719476736, 7),
    (1099511627776, 7), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 9, 7, 59⟩

/-- The terms with the run of `ABACBDCDPart2`. -/
noncomputable def family01 : Fam :=
  ⟨[(28823037615171174, [1])], ABACBDCDPart2.target, [(1, 7), (16, 7), (4096, 7), (65536, 7),
    (1048576, 7), (16777216, 8), (268435456, 8), (4294967296, 8), (68719476736, 8),
    (1099511627776, 8), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 10, 6, 59⟩

/-- The terms with the run of `ABACBDDC`. -/
noncomputable def family02 : Fam :=
  ⟨[(28823037615171174, [1])], ABACBDDC.target, [(1, 7), (256, 7), (4096, 7), (65536, 8),
    (1048576, 8), (16777216, 9), (268435456, 8), (4294967296, 10), (68719476736, 8),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 13, 7, 61⟩

/-- The terms with the run of `ABBCADDC`. -/
noncomputable def family03 : Fam :=
  ⟨[(28823037615171174, [1])], ABBCADDC.target, [(1, 7), (256, 7), (4096, 7), (65536, 6),
    (1048576, 8), (16777216, 10), (268435456, 8), (4294967296, 9), (68719476736, 8),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 11, 7, 60⟩

/-- The terms with the run of `Factor00`. -/
noncomputable def family04 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor00.target, [(1, 7), (16, 7), (4096, 6),
    (65536, 6), (1048576, 8), (16777216, 12), (268435456, 8), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 8, 6, 47⟩

/-- The terms with the run of `Factor06`. -/
noncomputable def family05 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor06.target, [(1, 7), (16, 7), (4096, 6),
    (65536, 8), (1048576, 8), (16777216, 11), (268435456, 8), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 9, 6, 48⟩

/-- The terms with the run of `Factor11`. -/
noncomputable def family06 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor11.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 8), (1048576, 8), (16777216, 8), (268435456, 8), (4294967296, 10), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 10, 6, 48⟩

/-- The terms with the run of `Factor12`. -/
noncomputable def family07 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor12.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 6), (1048576, 8), (16777216, 9), (268435456, 8), (4294967296, 10), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 9, 6, 48⟩

/-- The terms with the run of `Factor13`. -/
noncomputable def family08 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor13.target, [(1, 7), (16, 7), (4096, 6),
    (65536, 6), (1048576, 9), (16777216, 12), (268435456, 8), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 9, 6, 49⟩

/-- The terms with the run of `Factor14`. -/
noncomputable def family09 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor14.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 6), (1048576, 9), (16777216, 11), (268435456, 8), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 10, 6, 50⟩

/-- The terms with the run of `Factor15`. -/
noncomputable def family10 : Fam :=
  ⟨small02, Factor15.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 9), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 12)], [], 0, 7, 5, 39⟩

/-- The terms with the run of `Factor17`. -/
noncomputable def family11 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor17.target, [(1, 7), (16, 7), (4096, 6),
    (65536, 9), (1048576, 9), (16777216, 11), (268435456, 8), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 11, 6, 50⟩

/-- The terms with the run of `Factor18`. -/
noncomputable def family12 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor18.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 9), (1048576, 9), (16777216, 10), (268435456, 8), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 12, 6, 50⟩

/-- The terms with the run of `Factor19`. -/
noncomputable def family13 : Fam :=
  ⟨small02, Factor19.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (65536, 9), (1048576, 9),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(16777216, 11)], [], 0, 9, 5, 39⟩

/-- The terms with the run of `Factor20`. -/
noncomputable def family14 : Fam :=
  ⟨(small03.map fun e => (e.1, scaleL (-1) e.2)), Factor20.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (1048576, 8), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 11)], [], 0, 7, 5, 35⟩

/-- The terms with the run of `Factor22`. -/
noncomputable def family15 : Fam :=
  ⟨(small03.map fun e => (e.1, scaleL (-1) e.2)), Factor22.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (1048576, 8), (16777216, 8), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 10)], [], 0, 8, 5, 35⟩

/-- The terms with the run of `Factor24`. -/
noncomputable def family16 : Fam :=
  ⟨small04, Factor24.target, [(1, 6), (16, 7), (4096, 6), (65536, 6), (1048576, 6), (16777216, 7),
    (268435456, 7), (4294967296, 7), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(256, 7)], [], 0, 9, 2, 12⟩

/-- The terms with the run of `Factor20`. -/
noncomputable def family17 : Fam :=
  ⟨(small05.map fun e => (e.1, scaleL (-1) e.2)), Factor20.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (1048576, 8), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 11)], [], 0, 7, 5, 35⟩

/-- The terms with the run of `Factor22`. -/
noncomputable def family18 : Fam :=
  ⟨(small05.map fun e => (e.1, scaleL (-1) e.2)), Factor22.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (1048576, 8), (16777216, 8), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 10)], [], 0, 8, 5, 35⟩

/-- The terms with the run of `Factor26`. -/
noncomputable def family19 : Fam :=
  ⟨small04, Factor26.target, [(1, 6), (16, 7), (4096, 6), (65536, 6), (1048576, 6), (16777216, 8),
    (268435456, 7), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(256, 7)], [], 0, 9, 2, 12⟩

/-- The terms with the run of `Factor20`. -/
noncomputable def family20 : Fam :=
  ⟨small06, Factor20.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 8), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 11)], [], 0, 7, 5, 35⟩

/-- The terms with the run of `Factor22`. -/
noncomputable def family21 : Fam :=
  ⟨small06, Factor22.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 8), (16777216, 8),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 10)], [], 0, 8, 5, 35⟩

/-- The terms with the run of `Factor23`. -/
noncomputable def family22 : Fam :=
  ⟨(small09.map fun e => (e.1, scaleL (-1) e.2)), Factor23.target, [(1, 7), (16, 6), (256, 6),
    (4096, 6), (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 11)], [], 0, 5, 4, 25⟩

/-- The terms with the run of `Factor30`. -/
noncomputable def family23 : Fam :=
  ⟨small02, Factor30.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 8), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 12)], [], 0, 6, 5, 38⟩

/-- The terms with the run of `Factor31`. -/
noncomputable def family24 : Fam :=
  ⟨small02, Factor31.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 8), (16777216, 8),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 11)], [], 0, 7, 5, 38⟩

/-- The terms with the run of `Factor32`. -/
noncomputable def family25 : Fam :=
  ⟨(small11.map fun e => (e.1, scaleL (-1) e.2)), Factor32.target, [(1, 7), (16, 6), (256, 6),
    (4096, 6), (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 12)], [], 0, 4, 4, 28⟩

/-- The terms with the run of `Factor33`. -/
noncomputable def family26 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor33.target, [(16, 7), (256, 7), (4096, 6),
    (65536, 6), (1048576, 8), (16777216, 12), (268435456, 8), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)], [(1, 7)],
    [], 0, 8, 6, 47⟩

/-- The terms with the run of `Factor36`. -/
noncomputable def family27 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor36.target, [(16, 7), (256, 7), (4096, 6),
    (65536, 6), (1048576, 8), (16777216, 11), (268435456, 8), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)], [(1, 7)],
    [], 0, 9, 6, 48⟩

/-- The terms with the run of `Factor41`. -/
noncomputable def family28 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor41.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 10), (1048576, 8), (16777216, 8), (268435456, 8), (4294967296, 8), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 10, 6, 48⟩

/-- The terms with the run of `Factor42`. -/
noncomputable def family29 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor42.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 10), (1048576, 8), (16777216, 9), (268435456, 8), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 9, 6, 48⟩

/-- The terms with the run of `Factor43`. -/
noncomputable def family30 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor43.target, [(1, 7), (16, 7), (4096, 6),
    (65536, 6), (1048576, 8), (16777216, 12), (268435456, 9), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 9, 6, 49⟩

/-- The terms with the run of `Factor44`. -/
noncomputable def family31 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor44.target, [(1, 7), (16, 7), (4096, 6),
    (65536, 8), (1048576, 8), (16777216, 11), (268435456, 9), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(256, 7)], [], 0, 10, 6, 50⟩

/-- The terms with the run of `Factor45`. -/
noncomputable def family32 : Fam :=
  ⟨small02, Factor45.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 9), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 12)], [], 0, 7, 5, 39⟩

/-- The terms with the run of `Factor46`. -/
noncomputable def family33 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor46.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 6), (1048576, 8), (16777216, 11), (268435456, 9), (4294967296, 9), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 11, 6, 50⟩

/-- The terms with the run of `Factor47`. -/
noncomputable def family34 : Fam :=
  ⟨(small00.map fun e => (e.1, scaleL (-1) e.2)), Factor47.target, [(1, 7), (256, 7), (4096, 6),
    (65536, 8), (1048576, 8), (16777216, 10), (268435456, 9), (4294967296, 9), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16, 7)], [], 0, 12, 6, 50⟩

/-- The terms with the run of `Factor48`. -/
noncomputable def family35 : Fam :=
  ⟨small02, Factor48.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 9), (16777216, 9),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 11)], [], 0, 9, 5, 39⟩

/-- The terms with the run of `Factor49`. -/
noncomputable def family36 : Fam :=
  ⟨(small03.map fun e => (e.1, scaleL (-1) e.2)), Factor49.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (1048576, 8), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 11)], [], 0, 7, 5, 35⟩

/-- The terms with the run of `Factor50`. -/
noncomputable def family37 : Fam :=
  ⟨(small03.map fun e => (e.1, scaleL (-1) e.2)), Factor50.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (65536, 8), (1048576, 8), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16777216, 10)], [], 0, 8, 5, 35⟩

/-- The terms with the run of `Factor21`. -/
noncomputable def family38 : Fam :=
  ⟨small12, Factor21.target, [(1, 6), (16, 6), (256, 7), (65536, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 7), (68719476736, 7), (1099511627776, 7), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(4096, 7)], [], 0, 9, 2, 12⟩

/-- The terms with the run of `Factor49`. -/
noncomputable def family39 : Fam :=
  ⟨(small05.map fun e => (e.1, scaleL (-1) e.2)), Factor49.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (1048576, 8), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 11)], [], 0, 7, 5, 35⟩

/-- The terms with the run of `Factor50`. -/
noncomputable def family40 : Fam :=
  ⟨(small05.map fun e => (e.1, scaleL (-1) e.2)), Factor50.target, [(1, 7), (16, 7), (256, 6),
    (4096, 6), (65536, 8), (1048576, 8), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(16777216, 10)], [], 0, 8, 5, 35⟩

/-- The terms with the run of `Factor25`. -/
noncomputable def family41 : Fam :=
  ⟨small12, Factor25.target, [(1, 6), (16, 6), (256, 7), (65536, 6), (1048576, 6), (16777216, 6),
    (268435456, 6), (4294967296, 8), (68719476736, 7), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(4096, 7)], [], 0, 9, 2, 12⟩

/-- The terms with the run of `Factor49`. -/
noncomputable def family42 : Fam :=
  ⟨small06, Factor49.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 8), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 11)], [], 0, 7, 5, 35⟩

/-- The terms with the run of `Factor50`. -/
noncomputable def family43 : Fam :=
  ⟨small06, Factor50.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (65536, 8), (1048576, 8),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(16777216, 10)], [], 0, 8, 5, 35⟩

/-- The terms with the run of `Factor23`. -/
noncomputable def family44 : Fam :=
  ⟨(small13.map fun e => (e.1, scaleL (-1) e.2)), Factor23.target, [(1, 7), (16, 6), (256, 6),
    (4096, 6), (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 11)], [], 0, 5, 4, 25⟩

/-- The terms with the run of `Factor51`. -/
noncomputable def family45 : Fam :=
  ⟨small02, Factor51.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (1048576, 8), (16777216, 6),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(65536, 12)], [], 0, 6, 5, 38⟩

/-- The terms with the run of `Factor52`. -/
noncomputable def family46 : Fam :=
  ⟨small02, Factor52.target, [(1, 7), (16, 7), (256, 6), (4096, 6), (65536, 8), (1048576, 8),
    (268435456, 6), (4294967296, 6), (68719476736, 6), (1099511627776, 6), (17592186044416, 6),
    (281474976710656, 6), (4503599627370496, 6)], [(16777216, 11)], [], 0, 7, 5, 38⟩

/-- The terms with the run of `Factor53`. -/
noncomputable def family47 : Fam :=
  ⟨(small11.map fun e => (e.1, scaleL (-1) e.2)), Factor53.target, [(1, 7), (16, 6), (256, 6),
    (4096, 6), (1048576, 6), (16777216, 6), (268435456, 6), (4294967296, 6), (68719476736, 6),
    (1099511627776, 6), (17592186044416, 6), (281474976710656, 6), (4503599627370496, 6)],
    [(65536, 12)], [], 0, 4, 4, 28⟩

/-- The families of the host. -/
noncomputable def fams : List Fam := [family00, family01, family02, family03, family04, family05,
  family06, family07, family08, family09, family10, family11, family12, family13, family14,
  family15, family16, family17, family18, family19, family20, family21, family22, family23,
  family24, family25, family26, family27, family28, family29, family30, family31, family32,
  family33, family34, family35, family36, family37, family38, family39, family40, family41,
  family42, family43, family44, family45, family46, family47]

/-- The test of the kernel for the host. -/
noncomputable def test : Bool := sumRows (2 ^ 839 - 1) (2 ^ 93) 4 fams
  (TargetRows.rowNumbers targetChunks0)

/-- **The sum of all terms of the host is a multiple of the stored target.** -/
theorem test_eq : test = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Traces.Host0

end
