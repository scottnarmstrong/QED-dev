/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.ExactBase
public import QED.FourLoop.SetThree.Num.FinStep.Lev
public import QED.FourLoop.SetThree.Num.ProductRows

/-!
# The reductions of the products of integrals

Generated file. For each of the fifteen products of `ProductRows` the exact relation with its
coefficients in `t = d - 4`, and the check that the reduction in the table `lev` agrees with it up
to the order in the table.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.FinStep

open CtRed

/-- The exact reduction of the product `0_000110100`, in `t = d - 4`. -/
def ex0_000110100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x60001010b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 15 of labels. -/
theorem red0_000110100 : LabHolds 27504637542 4 cls15 := LabHolds.of_exact product0_000110100 (by
  unfold prD0_000110100; isFacs) (r := ex0_000110100) (by decide +kernel) (W := 68) (D := 6) (J :=
  10) (K := 1) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]) (by decide +kernel)

/-- The exact reduction of the product `0_100010100`, in `t = d - 4`. -/
def ex0_100010100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18020040001030b, 0, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 34 of labels. -/
theorem red0_100010100 : LabHolds 27504633447 4 cls34 := LabHolds.of_exact product0_100010100 (by
  unfold prD0_100010100; isFacs) (r := ex0_100010100) (by decide +kernel) (W := 68) (D := 8) (J :=
  10) (K := 1) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]) (by decide +kernel)

/-- The exact reduction of the product `0_100110100`, in `t = d - 4`. -/
def ex0_100110100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0x30001010a, 0, 0, 0x901008020002020a, 0, 0, 0x10040001020b, 0, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 22 of labels. -/
theorem red0_100110100 : LabHolds 27504637543 4 cls22 := LabHolds.of_exact product0_100110100 (by
  unfold prD0_100110100; isFacs) (r := ex0_100110100) (by decide +kernel) (W := 68) (D := 7) (J :=
  10) (K := 1) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1]) (by decide +kernel)

/-- The exact reduction of the product `0_000111100`, in `t = d - 4`. -/
def ex0_000111100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0xc010020040004010b, 0xa00a0002010d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 18 of labels. -/
theorem red0_000111100 : LabHolds 27505686118 4 cls18 := LabHolds.of_exact product0_000111100 (by
  unfold prD0_000111100; isFacs) (r := ex0_000111100) (by decide +kernel) (W := 72) (D := 7) (J :=
  10) (K := 128) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_011100100`, in `t = d - 4`. -/
def ex0_011100100 : PRow := ⟨1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0x18010105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 19 of labels. -/
theorem red0_011100100 : LabHolds 27504572278 4 cls19 := LabHolds.of_exact product0_011100100 (by
  unfold prD0_011100100; isFacs) (r := ex0_011100100) (by decide +kernel) (W := 68) (D := 4) (J :=
  8) (K := 16) (E := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The exact reduction of the product `0_100001110`, in `t = d - 4`. -/
def ex0_100001110 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xc0100200400801002004008010020040004030b,
  0xa01000800280200100002030d, 0, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 35 of labels. -/
theorem red0_100001110 : LabHolds 27774051943 4 cls35 := LabHolds.of_exact product0_100001110 (by
  unfold prD0_100001110; isFacs) (r := ex0_100001110) (by decide +kernel) (W := 72) (D := 9) (J :=
  10) (K := 128) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_100101110`, in `t = d - 4`. -/
def ex0_100101110 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0xc02008020004010a, 0x28050002010c, 0, 0x901008020080200802008020005020a,
  0x6a0d80740b0080080003020c, 0, 0x401002004008010020040004020b, 0xd804002c0100002020d, 0, 0, 0, 0,
  0, 0]⟩

/-- The reduction of the class 11 of labels. -/
theorem red0_100101110 : LabHolds 27774056039 4 cls11 := LabHolds.of_exact product0_100101110 (by
  unfold prD0_100101110; isFacs) (r := ex0_100101110) (by decide +kernel) (W := 72) (D := 8) (J :=
  10) (K := 128) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_111000100`, in `t = d - 4`. -/
def ex0_111000100 : PRow := ⟨1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x6210010305, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 31 of labels. -/
theorem red0_111000100 : LabHolds 27504568183 4 cls31 := LabHolds.of_exact product0_111000100 (by
  unfold prD0_111000100; isFacs) (r := ex0_111000100) (by decide +kernel) (W := 68) (D := 6) (J :=
  8) (K := 16) (E := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The exact reduction of the product `0_111100100`, in `t = d - 4`. -/
def ex0_111100100 : PRow := ⟨1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0xc010104, 0, 0, 0x9488020204, 0, 0, 0x110010205, 0, 0, 0, 0, 0]⟩

/-- The reduction of the class 0 of labels. -/
theorem red0_111100100 : LabHolds 27504572279 4 cls0 := LabHolds.of_exact product0_111100100 (by
  unfold prD0_111100100; isFacs) (r := ex0_111100100) (by decide +kernel) (W := 65) (D := 5) (J :=
  8) (K := 1) (E := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- The exact reduction of the product `0_100011100`, in `t = d - 4`. -/
def ex0_100011100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8018018060002020b, 0, 0, 0, 0, 0, 0x701002004008018020040002040b, 0,
  0, 0x7e240602007c280402008020080200802008020004040a, 0, 0, 0]⟩

/-- The reduction of the class 37 of labels. -/
theorem red0_100011100 : LabHolds 27505682023 4 cls37 := LabHolds.of_exact product0_100011100 (by
  unfold prD0_100011100; isFacs) (r := ex0_100011100) (by decide +kernel) (W := 70) (D := 16) (J :=
  10) (K := 8) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_100111100`, in `t = d - 4`. -/
def ex0_100111100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0xc0808080040108, 0xc028002010b, 0, 0, 0x68380703008020003020a, 0, 0,
  0xe010030040002020b, 0, 0x230a09418220c0804020100050209, 0, 0, 0, 0]⟩

/-- The reduction of the class 6 of labels. -/
theorem red0_100111100 : LabHolds 27505686119 4 cls6 := LabHolds.of_exact product0_100111100 (by
  unfold prD0_100111100; isFacs) (r := ex0_100111100) (by decide +kernel) (W := 70) (D := 8) (J :=
  10) (K := 4) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_110010100`, in `t = d - 4`. -/
def ex0_110010100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x48040080060060080002030c, 0, 0, 0,
  0x522e0401a0b818080200802008020004030a, 0xe08020060280802008020003030a,
  0x64170100400701601804008010020040003040b]⟩

/-- The reduction of the class 25 of labels. -/
theorem red0_110010100 : LabHolds 27504633463 4 cls25 := LabHolds.of_exact product0_110010100 (by
  unfold prD0_110010100; isFacs) (r := ex0_110010100) (by decide +kernel) (W := 72) (D := 10) (J :=
  10) (K := 128) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_110020100`, in `t = d - 4`. -/
def ex0_110020100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xc0200a020002020a, 0, 0, 0, 0x58c058a080808080040208,
  0x4102040020207, 0xe0c0401c140804020100030309]⟩

/-- The reduction of the class 5 of labels. -/
theorem red0_110020100 : LabHolds 27504698999 4 cls5 := LabHolds.of_exact product0_110020100 (by
  unfold prD0_110020100; isFacs) (r := ex0_110020100) (by decide +kernel) (W := 69) (D := 8) (J :=
  10) (K := 8) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1])
  (by decide +kernel)

/-- The exact reduction of the product `7_210011000`, in `t = d - 4`. -/
def ex7_210011000 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10100010209, 0, 0, 0, 0xc208102040030207,
  0x20808080020208, 0x604080808080020308]⟩

/-- The reduction of the class 74 of labels. -/
theorem red7_210011000 : LabHolds 508525241976 4 cls74 := LabHolds.of_exact product7_210011000 (by
  unfold prD7_210011000; isFacs) (r := ex7_210011000) (by decide +kernel) (W := 68) (D := 7) (J :=
  10) (K := 8) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1])
  (by decide +kernel)

/-- The exact reduction of the product `0_210010100`, in `t = d - 4`. -/
def ex0_210010100 : PRow := ⟨1, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1], [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xc0200a020002020a, 0, 0, 0, 0xf082c208102040040207,
  0xe080a0808080030208, 0xc04080a04080808080030308]⟩

/-- The reduction of the class 24 of labels. -/
theorem red0_210010100 : LabHolds 27504633464 4 cls24 := LabHolds.of_exact product0_210010100 (by
  unfold prD0_210010100; isFacs) (r := ex0_210010100) (by decide +kernel) (W := 69) (D := 8) (J :=
  10) (K := 8) (E := [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1])
  (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
