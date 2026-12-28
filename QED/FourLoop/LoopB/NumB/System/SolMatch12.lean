/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish12
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 12

The stored forms are those of the certificates of the file `Vanish12` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match12_0`
number_text match12_0_bits "
800000000000000000000001200080000080200000800080080000000040002010000000000000000240000040000410
000000000000000000000400002000000000000000000000000000200000000004000008000000000000400000000200
04040008200000800020000081800000040080000000000000000400a000000400000000000000000000000001000000
4000000000000000000000000060000000000b0000000000000000020000000000000000000040800000000000000000
000000000000010000000000010000000010000000000000000000000000000000000000000008200000000000000000
000000000000000000000000040004000000000000000000000000000000004000008000100000080000000000000000
00000000000000000000000000000000001000000000100000000000000000000000000000000000c000000000000000
000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match12_0 : List (ℕ × Form) :=
  [(194, tab.r807.full K N tab), (195, tab.r566.full K N tab), (336, add.x230.full K N add), (376,
  tab.r568.full K N tab), (583, tab.r551.full K N tab), (608, add.x231.full K N add), (627,
  tab.r685.full K N tab), (650, tab.x241.full K N tab), (782, big.r3502.full K N big), (798,
  tab.x245.full K N tab), (969, tab.r960.full K N tab), (975, tab.r584.full K N tab), (1144,
  tab.r3202.full K N tab), (1180, tab.r837.full K N tab), (1228, tab.r1065.full K N tab), (1355,
  tab.r667.full K N tab), (1362, tab.r1111.full K N tab), (1445, tab.x232.full K N tab), (1516,
  tab.r935.full K N tab), (1517, add.x229.full K N add), (1519, tab.r1683.full K N tab), (1561,
  tab.x234.full K N tab), (1562, tab.x247.full K N tab), (1666, add.r3269.full K N add), (1692,
  add.r3578.full K N add), (1798, tab.x233.full K N tab), (1825, tab.r2103.full K N tab), (1827,
  tab.r2073.full K N tab), (1838, big.r1502.full K N big), (1907, tab.x242.full K N tab), (1918,
  wide.x249.full K N wide), (1947, big.r3485.full K N big), (1948, tab.x235.full K N tab), (1955,
  tab.r2768.full K N tab), (1977, tab.r2101.full K N tab), (1995, tab.x239.full K N tab), (2017,
  tab.r2066.full K N tab), (2023, tab.x237.full K N tab), (2038, tab.x246.full K N tab), (2046,
  tab.x252.full K N tab), (2061, tab.x250.full K N tab), (2098, tab.r682.full K N tab), (2151,
  tab.x236.full K N tab), (2174, tab.x243.full K N tab), (2217, tab.r3612.full K N tab), (2329,
  tab.r3447.full K N tab), (2350, tab.r2809.full K N tab), (2440, add.x244.full K N add), (2446,
  tab.r1462.full K N tab), (2466, add.r3331.full K N add), (2490, tab.x251.full K N tab), (2493,
  tab.x248.full K N tab), (2560, wide.r2600.full K N wide), (2569, tab.r3809.full K N tab), (2586,
  tab.r2299.full K N tab), (2623, add.x238.full K N add), (2635, big.r1788.full K N big), (2651,
  add.r898.full K N add), (2673, tab.x240.full K N tab), (2683, tab.r2302.full K N tab), (2707,
  tab.x253.full K N tab), (2721, tab.r3713.full K N tab), (2724, tab.r3695.full K N tab), (2819,
  tab.r3618.full K N tab)]

theorem match12_0_ok : (Nat.beq (bitsOf match12_0) match12_0_bits &&
    matchAll (renum K solPerm) (sol.f) match12_0) = true := by
  decide +kernel

theorem match12_0_vanish : RowsVanish bad value match12_0 :=
  ⟨r807_vanishes, r566_vanishes, x230_vanishes, r568_vanishes, r551_vanishes, x231_vanishes,
  r685_vanishes, x241_vanishes, r3502_vanishes, x245_vanishes, r960_vanishes, r584_vanishes,
  r3202_vanishes, r837_vanishes, r1065_vanishes, r667_vanishes, r1111_vanishes, x232_vanishes,
  r935_vanishes, x229_vanishes, r1683_vanishes, x234_vanishes, x247_vanishes, r3269_vanishes,
  r3578_vanishes, x233_vanishes, r2103_vanishes, r2073_vanishes, r1502_vanishes, x242_vanishes,
  x249_vanishes, r3485_vanishes, x235_vanishes, r2768_vanishes, r2101_vanishes, x239_vanishes,
  r2066_vanishes, x237_vanishes, x246_vanishes, x252_vanishes, x250_vanishes, r682_vanishes,
  x236_vanishes, x243_vanishes, r3612_vanishes, r3447_vanishes, r2809_vanishes, x244_vanishes,
  r1462_vanishes, r3331_vanishes, x251_vanishes, x248_vanishes, r2600_vanishes, r3809_vanishes,
  r2299_vanishes, x238_vanishes, r1788_vanishes, r898_vanishes, x240_vanishes, r2302_vanishes,
  x253_vanishes, r3713_vanishes, r3695_vanishes, r3618_vanishes, trivial⟩

-- the numbers of the certificates in the list `match12_1`
number_text match12_1_bits "
100000000000400000040000004000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00"

/-- Certificates with the numbers of their relations. -/
noncomputable def match12_1 : List (ℕ × Form) :=
  [(2974, big.r2555.full K N big), (3002, big.r3591.full K N big), (3030, tab.r560.full K N tab),
  (3076, add.r1625.full K N add)]

theorem match12_1_ok : (Nat.beq (bitsOf match12_1) match12_1_bits &&
    matchAll (renum K solPerm) (sol.f) match12_1) = true := by
  decide +kernel

theorem match12_1_vanish : RowsVanish bad value match12_1 :=
  ⟨r2555_vanishes, r3591_vanishes, r560_vanishes, r1625_vanishes, trivial⟩

theorem match12 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match12_0_bits match12_1_bits) :=
  ((Bits.of_list _ match12_0_ok (match12_0_vanish))).or
    ((Bits.of_list _ match12_1_ok (match12_1_vanish)))

end QED.FourLoop.LoopB.NumB.System
