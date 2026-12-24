/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1CorrTab

/-!
# The finite parts of `i1TabCorr` with the other profiles

Generated data: the collected rows in `y = g / (1 + g)`, and the values in the constants of
`QED.Polylog.HPL.hplCertMono`. Each finite part is checked by the kernel (`i1Corr_hasFP`).
-/

@[expose] public section

open Real
open QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- The table of `i1CorrPhiLt 0` times `(-log (1 + g)) ^ 1` in the variable `y`. -/
def i1CorrPhiLt0Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (-3, 2, 11000), (-3, 2, 10100), (1, 1, 11100), (-3, 2, 10010), (1, 1, 11010), (1, 1, 10110),
    (9, 2, 11110), (-3, 2, 10001), (-1, 2, 11001), (-1, 2, 10101), (3, 2, 11101),
    (-2, 1, 10011), (1, 2, 11011), (3, 2, 10111)]),
  (.d0, .letter .one, [
    (-3, 2, 11000), (-3, 2, 10100), (-3, 2, 10010), (-1, 2, 11010), (-1, 1, 10110),
    (-3, 2, 10001), (-3, 2, 11001), (-2, 1, 10101), (-3, 1, 10011)]),
  (.d1, .letter .zero, [
    (-3, 2, 110), (-3, 2, 101), (-4, 1, 111)]),
  (.d1, .letter .one, [
    (-2, 1, 110), (-2, 1, 101), (-2, 1, 111)]),
  (.d2, .letter .zero, [
    (-3, 1, 11)]),
  (.d2, .letter .one, [
    (-1, 1, 11)])]

/-- The value of the finite part in `i1CorrPhiLt0_hasFP`. -/
def i1CorrPhiLt0V : HplCertK := [
  (7, ⟨-3, 0⟩), (15, ⟨-1, 1⟩)]

theorem i1CorrPhiLt0_hasFP :
    HasFP (fun g => i1CorrPhiLt 0 g * (-log (1 + g)) ^ 1) i1CorrPhiLt0V.val :=
  i1Corr_hasFP (R := i1CorrPhiLt0Y) 1 i1CorrTPhiLt0_eq i1CorrLogB_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrPhiLt 1` times `(-log (1 + g)) ^ 2` in the variable `y`. -/
def i1CorrPhiLt1Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (-1, 1, 11100), (-1, 1, 11010), (-1, 1, 10110), (-3, 1, 11110), (-1, 1, 11001),
    (-1, 1, 10101), (-2, 1, 11101), (-1, 1, 10011), (-1, 1, 11011)]),
  (.d1, .letter .zero, [
    (4, 1, 111)]),
  (.d1, .letter .one, [
    (2, 1, 111)])]

/-- The value of the finite part in `i1CorrPhiLt1_hasFP`. -/
def i1CorrPhiLt1V : HplCertK := [
  (7, ⟨-3, 1⟩), (15, ⟨2, 2⟩)]

theorem i1CorrPhiLt1_hasFP :
    HasFP (fun g => i1CorrPhiLt 1 g * (-log (1 + g)) ^ 2) i1CorrPhiLt1V.val :=
  i1Corr_hasFP (R := i1CorrPhiLt1Y) 2 i1CorrTPhiLt1_eq i1CorrLogB_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrPhiGt 0` times `(-log (1 + g)) ^ 1` in the variable `y`. -/
def i1CorrPhiGt0Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (-3, 2, 11000), (-3, 2, 10100), (-2, 1, 11100), (-3, 2, 10010), (-1, 2, 11010),
    (1, 1, 10110), (-3, 2, 10001), (-1, 2, 11001), (1, 1, 10101), (1, 1, 10011)]),
  (.d0, .letter .one, [
    (-3, 2, 11000), (-3, 2, 10100), (-2, 1, 11100), (-3, 2, 10010), (-1, 2, 11010),
    (1, 1, 10110), (-3, 2, 10001), (-1, 2, 11001), (1, 1, 10101), (1, 1, 10011)]),
  (.d1, .letter .zero, [
    (2, 1, 110), (2, 1, 101), (-2, 1, 111)]),
  (.d1, .letter .one, [
    (2, 1, 110), (2, 1, 101), (-2, 1, 111)])]

/-- The value of the finite part in `i1CorrPhiGt0_hasFP`. -/
def i1CorrPhiGt0V : HplCertK := [
  (7, ⟨13, 3⟩), (15, ⟨-13, 11⟩)]

theorem i1CorrPhiGt0_hasFP :
    HasFP (fun g => i1CorrPhiGt 0 g * (-log (1 + g)) ^ 1) i1CorrPhiGt0V.val :=
  i1Corr_hasFP (R := i1CorrPhiGt0Y) 1 i1CorrTPhiGt0_eq i1CorrLogB_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrPhiGt 1` times `(-log (1 + g)) ^ 2` in the variable `y`. -/
def i1CorrPhiGt1Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (-1, 1, 11100), (-1, 1, 11010), (-1, 1, 10110), (-1, 1, 11001), (-1, 1, 10101),
    (-1, 1, 10011)]),
  (.d0, .letter .one, [
    (-1, 1, 11100), (-1, 1, 11010), (-1, 1, 10110), (-1, 1, 11001), (-1, 1, 10101),
    (-1, 1, 10011)])]

/-- The value of the finite part in `i1CorrPhiGt1_hasFP`. -/
def i1CorrPhiGt1V : HplCertK := [
  (7, ⟨-4, 0⟩), (15, ⟨1, 2⟩)]

theorem i1CorrPhiGt1_hasFP :
    HasFP (fun g => i1CorrPhiGt 1 g * (-log (1 + g)) ^ 2) i1CorrPhiGt1V.val :=
  i1Corr_hasFP (R := i1CorrPhiGt1Y) 2 i1CorrTPhiGt1_eq i1CorrLogB_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrELt 0` times `(log ((1 + g) ^ 2 / g ^ 2)) ^ 1` in the variable `y`. -/
def i1CorrELt0Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (-384, 1, 10000), (-96, 1, 11000), (96, 1, 12000), (-80, 1, 10100), (-8, 1, 11100),
    (8, 1, 12100), (80, 1, 10200), (8, 1, 11200), (-8, 1, 12200), (-64, 1, 10010),
    (-16, 1, 11010), (16, 1, 12010), (64, 1, 10020), (16, 1, 11020), (-16, 1, 12020),
    (-48, 1, 10001), (-24, 1, 11001), (24, 1, 12001), (-8, 1, 10101), (8, 1, 10201),
    (8, 1, 10011), (-8, 1, 10021), (48, 1, 10002), (24, 1, 11002), (-24, 1, 12002),
    (8, 1, 10102), (-8, 1, 10202), (-8, 1, 10012), (8, 1, 10022)]),
  (.d0, .letter .one, [
    (-192, 1, 10000), (-48, 1, 11000), (48, 1, 12000), (-40, 1, 10100), (-4, 1, 11100),
    (4, 1, 12100), (40, 1, 10200), (4, 1, 11200), (-4, 1, 12200), (-32, 1, 10010),
    (-8, 1, 11010), (8, 1, 12010), (32, 1, 10020), (8, 1, 11020), (-8, 1, 12020),
    (-24, 1, 10001), (-12, 1, 11001), (12, 1, 12001), (-4, 1, 10101), (4, 1, 10201),
    (4, 1, 10011), (-4, 1, 10021), (24, 1, 10002), (12, 1, 11002), (-12, 1, 12002),
    (4, 1, 10102), (-4, 1, 10202), (-4, 1, 10012), (4, 1, 10022)]),
  (.d0, .letter .negOne, [
    (192, 1, 10000), (48, 1, 11000), (-48, 1, 12000), (40, 1, 10100), (4, 1, 11100),
    (-4, 1, 12100), (-40, 1, 10200), (-4, 1, 11200), (4, 1, 12200), (32, 1, 10010),
    (8, 1, 11010), (-8, 1, 12010), (-32, 1, 10020), (-8, 1, 11020), (8, 1, 12020),
    (24, 1, 10001), (12, 1, 11001), (-12, 1, 12001), (4, 1, 10101), (-4, 1, 10201),
    (-4, 1, 10011), (4, 1, 10021), (-24, 1, 10002), (-12, 1, 11002), (12, 1, 12002),
    (-4, 1, 10102), (4, 1, 10202), (4, 1, 10012), (-4, 1, 10022)]),
  (.d1, .letter .zero, [
    (8, 1, 100)]),
  (.d1, .letter .one, [
    (4, 1, 100)]),
  (.d1, .letter .negOne, [
    (-4, 1, 100)]),
  (.d2, .letter .zero, [
    (-12, 1, 10)]),
  (.d2, .letter .one, [
    (-6, 1, 10)]),
  (.d2, .letter .negOne, [
    (6, 1, 10)])]

/-- The value of the finite part in `i1CorrELt0_hasFP`. -/
def i1CorrELt0V : HplCertK := []

theorem i1CorrELt0_hasFP :
    HasFP (fun g => i1CorrELt 0 g * (log ((1 + g) ^ 2 / g ^ 2)) ^ 1) i1CorrELt0V.val :=
  i1Corr_hasFP (R := i1CorrELt0Y) 1 i1CorrTELt0_eq i1CorrLogC_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrELt 1` times `(log ((1 + g) ^ 2 / g ^ 2)) ^ 2` in the variable `y`. -/
def i1CorrELt1Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (960, 1, 10000), (144, 1, 11000), (-144, 1, 12000), (128, 1, 10100), (8, 1, 11100),
    (-8, 1, 12100), (-128, 1, 10200), (-8, 1, 11200), (8, 1, 12200), (112, 1, 10010),
    (8, 1, 11010), (-8, 1, 12010), (8, 1, 10110), (-8, 1, 10210), (-112, 1, 10020),
    (-8, 1, 11020), (8, 1, 12020), (-8, 1, 10120), (8, 1, 10220), (96, 1, 10001), (8, 1, 11001),
    (-8, 1, 12001), (8, 1, 10101), (-8, 1, 10201), (8, 1, 10011), (-8, 1, 10021),
    (-96, 1, 10002), (-8, 1, 11002), (8, 1, 12002), (-8, 1, 10102), (8, 1, 10202),
    (-8, 1, 10012), (8, 1, 10022)]),
  (.d0, .letter .one, [
    (480, 1, 10000), (72, 1, 11000), (-72, 1, 12000), (64, 1, 10100), (4, 1, 11100),
    (-4, 1, 12100), (-64, 1, 10200), (-4, 1, 11200), (4, 1, 12200), (56, 1, 10010),
    (4, 1, 11010), (-4, 1, 12010), (4, 1, 10110), (-4, 1, 10210), (-56, 1, 10020),
    (-4, 1, 11020), (4, 1, 12020), (-4, 1, 10120), (4, 1, 10220), (48, 1, 10001), (4, 1, 11001),
    (-4, 1, 12001), (4, 1, 10101), (-4, 1, 10201), (4, 1, 10011), (-4, 1, 10021),
    (-48, 1, 10002), (-4, 1, 11002), (4, 1, 12002), (-4, 1, 10102), (4, 1, 10202),
    (-4, 1, 10012), (4, 1, 10022)]),
  (.d0, .letter .negOne, [
    (-480, 1, 10000), (-72, 1, 11000), (72, 1, 12000), (-64, 1, 10100), (-4, 1, 11100),
    (4, 1, 12100), (64, 1, 10200), (4, 1, 11200), (-4, 1, 12200), (-56, 1, 10010),
    (-4, 1, 11010), (4, 1, 12010), (-4, 1, 10110), (4, 1, 10210), (56, 1, 10020), (4, 1, 11020),
    (-4, 1, 12020), (4, 1, 10120), (-4, 1, 10220), (-48, 1, 10001), (-4, 1, 11001),
    (4, 1, 12001), (-4, 1, 10101), (4, 1, 10201), (-4, 1, 10011), (4, 1, 10021), (48, 1, 10002),
    (4, 1, 11002), (-4, 1, 12002), (4, 1, 10102), (-4, 1, 10202), (4, 1, 10012), (-4, 1, 10022)]),
  (.d1, .letter .zero, [
    (24, 1, 100)]),
  (.d1, .letter .one, [
    (12, 1, 100)]),
  (.d1, .letter .negOne, [
    (-12, 1, 100)])]

/-- The value of the finite part in `i1CorrELt1_hasFP`. -/
def i1CorrELt1V : HplCertK := [
  (7, ⟨23, 1⟩), (15, ⟨5, 2⟩)]

theorem i1CorrELt1_hasFP :
    HasFP (fun g => i1CorrELt 1 g * (log ((1 + g) ^ 2 / g ^ 2)) ^ 2) i1CorrELt1V.val :=
  i1Corr_hasFP (R := i1CorrELt1Y) 2 i1CorrTELt1_eq i1CorrLogC_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrELt 2` times `(log ((1 + g) ^ 2 / g ^ 2)) ^ 3` in the variable `y`. -/
def i1CorrELt2Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (-768, 1, 10000), (-48, 1, 11000), (48, 1, 12000), (-48, 1, 10100), (48, 1, 10200),
    (-48, 1, 10010), (48, 1, 10020), (-48, 1, 10001), (48, 1, 10002)]),
  (.d0, .letter .one, [
    (-384, 1, 10000), (-24, 1, 11000), (24, 1, 12000), (-24, 1, 10100), (24, 1, 10200),
    (-24, 1, 10010), (24, 1, 10020), (-24, 1, 10001), (24, 1, 10002)]),
  (.d0, .letter .negOne, [
    (384, 1, 10000), (24, 1, 11000), (-24, 1, 12000), (24, 1, 10100), (-24, 1, 10200),
    (24, 1, 10010), (-24, 1, 10020), (24, 1, 10001), (-24, 1, 10002)])]

/-- The value of the finite part in `i1CorrELt2_hasFP`. -/
def i1CorrELt2V : HplCertK := [
  (7, ⟨-15, 0⟩), (15, ⟨-1, 1⟩)]

theorem i1CorrELt2_hasFP :
    HasFP (fun g => i1CorrELt 2 g * (log ((1 + g) ^ 2 / g ^ 2)) ^ 3) i1CorrELt2V.val :=
  i1Corr_hasFP (R := i1CorrELt2Y) 3 i1CorrTELt2_eq i1CorrLogC_eq
    (by decide +kernel) (by decide +kernel)

/-- The table of `i1CorrELt 3` times `(log ((1 + g) ^ 2 / g ^ 2)) ^ 4` in the variable `y`. -/
def i1CorrELt3Y : List YRow := i1BYRows [
  (.d0, .letter .zero, [
    (192, 1, 10000)]),
  (.d0, .letter .one, [
    (96, 1, 10000)]),
  (.d0, .letter .negOne, [
    (-96, 1, 10000)])]

/-- The value of the finite part in `i1CorrELt3_hasFP`. -/
def i1CorrELt3V : HplCertK := [
  (7, ⟨6, 0⟩)]

theorem i1CorrELt3_hasFP :
    HasFP (fun g => i1CorrELt 3 g * (log ((1 + g) ^ 2 / g ^ 2)) ^ 4) i1CorrELt3V.val :=
  i1Corr_hasFP (R := i1CorrELt3Y) 4 i1CorrTELt3_eq i1CorrLogC_eq
    (by decide +kernel) (by decide +kernel)

end QED.ThreeLoopE

end
