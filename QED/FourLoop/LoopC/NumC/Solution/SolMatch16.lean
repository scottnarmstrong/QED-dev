/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Vanish3
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 16

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System3.Vanish3` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match16_0`
number_text match16_0_bits "
400000000000001000000000000000000040000000800000000000002140000000080000004080000000001040008000
000000000080480800020002000000800000000000008000800010002001000000080000000000000080000000002000
000004c00100000002000010000000000000001000040000800000000080800000108000000400010000000020000000
005000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match16_0 : List (ℕ × Form) :=
  [(2272, System3.big.x540.full System3.K N System3.big), (2278, System3.tab.x575.full System3.K N
  System3.tab), (2304, System3.tab.x576.full System3.K N System3.tab), (2306,
  System3.tab.x601.full System3.K N System3.tab), (2345, System3.tab.x622.full System3.K N
  System3.tab), (2380, System3.big.x668.full System3.K N System3.big), (2398,
  System3.tab.x682.full System3.K N System3.tab), (2427, System3.tab.x632.full System3.K N
  System3.tab), (2432, System3.tab.x600.full System3.K N System3.tab), (2459,
  System3.tab.x613.full System3.K N System3.tab), (2467, System3.add.r4346.full System3.K N
  System3.add), (2507, System3.tab.x577.full System3.K N System3.tab), (2526,
  System3.big.x156.full System3.K N System3.big), (2544, System3.tab.x571.full System3.K N
  System3.tab), (2608, System3.add.r501.full System3.K N System3.add), (2629,
  System3.big.x661.full System3.K N System3.big), (2660, System3.big.x179.full System3.K N
  System3.big), (2674, System3.tab.x570.full System3.K N System3.tab), (2675,
  System3.big.r1041.full System3.K N System3.big), (2678, System3.add.x452.full System3.K N
  System3.add), (2713, System3.tab.x659.full System3.K N System3.tab), (2755,
  System3.tab.x687.full System3.K N System3.tab), (2815, System3.tab.x638.full System3.K N
  System3.tab), (2844, System3.add.r3735.full System3.K N System3.add), (2857,
  System3.big.x153.full System3.K N System3.big), (2872, System3.tab.x675.full System3.K N
  System3.tab), (2891, System3.add.r4393.full System3.K N System3.add), (2907,
  System3.tab.x629.full System3.K N System3.tab), (2963, System3.add.x534.full System3.K N
  System3.add), (2989, System3.tab.x666.full System3.K N System3.tab), (3005,
  System3.add.x623.full System3.K N System3.add), (3023, System3.add.x528.full System3.K N
  System3.add), (3031, System3.tab.x693.full System3.K N System3.tab), (3034,
  System3.big.r2656.full System3.K N System3.big), (3043, System3.tab.x590.full System3.K N
  System3.tab), (3099, System3.tab.x652.full System3.K N System3.tab), (3114,
  System3.tab.x644.full System3.K N System3.tab), (3120, System3.add.r4369.full System3.K N
  System3.add), (3163, System3.add.r4387.full System3.K N System3.add), (3170,
  System3.add.r4396.full System3.K N System3.add), (3199, System3.tab.x635.full System3.K N
  System3.tab), (3234, System3.add.r4409.full System3.K N System3.add), (3236,
  System3.tab.x651.full System3.K N System3.tab), (3241, System3.tab.x641.full System3.K N
  System3.tab), (3299, System3.tab.x671.full System3.K N System3.tab), (3330,
  System3.tab.x695.full System3.K N System3.tab), (3408, System3.add.r4389.full System3.K N
  System3.add), (3466, System3.big.r2864.full System3.K N System3.big)]

theorem match16_0_ok : (Nat.beq (bitsOf match16_0) match16_0_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match16_0) = true := by
  decide +kernel

theorem match16_0_vanish : RowsVanish bad System3.value match16_0 :=
  ⟨System3.x540_vanishes, System3.x575_vanishes, System3.x576_vanishes, System3.x601_vanishes,
  System3.x622_vanishes, System3.x668_vanishes, System3.x682_vanishes, System3.x632_vanishes,
  System3.x600_vanishes, System3.x613_vanishes, System3.r4346_vanishes, System3.x577_vanishes,
  System3.x156_vanishes, System3.x571_vanishes, System3.r501_vanishes, System3.x661_vanishes,
  System3.x179_vanishes, System3.x570_vanishes, System3.r1041_vanishes, System3.x452_vanishes,
  System3.x659_vanishes, System3.x687_vanishes, System3.x638_vanishes, System3.r3735_vanishes,
  System3.x153_vanishes, System3.x675_vanishes, System3.r4393_vanishes, System3.x629_vanishes,
  System3.x534_vanishes, System3.x666_vanishes, System3.x623_vanishes, System3.x528_vanishes,
  System3.x693_vanishes, System3.r2656_vanishes, System3.x590_vanishes, System3.x652_vanishes,
  System3.x644_vanishes, System3.r4369_vanishes, System3.r4387_vanishes, System3.r4396_vanishes,
  System3.x635_vanishes, System3.r4409_vanishes, System3.x651_vanishes, System3.x641_vanishes,
  System3.x671_vanishes, System3.x695_vanishes, System3.r4389_vanishes, System3.r2864_vanishes,
  trivial⟩

theorem match16 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match16_0_bits) :=
  (Bits.of_portion portion3 _ match16_0_ok (match16_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
