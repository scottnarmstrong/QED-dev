/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 0

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match0_0`
number_text match0_0_bits "
d088247800000400002000000000000000000000000000000000000a0000080000200000200000000000002018110000
000000000000000000000000010000100104000000000000004000100018000000000000000010000000200000800000
000000600000000000000000000000000000000000000001000000000000000020000000000000010000000000000000
000000008000000010000000000000000000000000000000000000000000000000000000000000000000000000000001
000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000011c"

/-- Certificates with the numbers of their relations. -/
noncomputable def match0_0 : List (ℕ × Form) :=
  [(2, System.tab.r227.full System.K N System.tab), (3, System.tab.r228.full System.K N
  System.tab), (4, System.tab.r240.full System.K N System.tab), (8, System.tab.r222.full System.K
  N System.tab), (1248, System.tab.r239.full System.K N System.tab), (1788, System.tab.r250.full
  System.K N System.tab), (1793, System.tab.r229.full System.K N System.tab), (1868,
  System.tab.r249.full System.K N System.tab), (2184, System.tab.r248.full System.K N System.tab),
  (2219, System.tab.r247.full System.K N System.tab), (2316, System.tab.r255.full System.K N
  System.tab), (2377, System.tab.r256.full System.K N System.tab), (2444, System.tab.r212.full
  System.K N System.tab), (2609, System.tab.r243.full System.K N System.tab), (2610,
  System.tab.r252.full System.K N System.tab), (2659, System.tab.r231.full System.K N System.tab),
  (2681, System.tab.r266.full System.K N System.tab), (2712, System.tab.r220.full System.K N
  System.tab), (2783, System.tab.r267.full System.K N System.tab), (2784, System.tab.r234.full
  System.K N System.tab), (2800, System.tab.r223.full System.K N System.tab), (2818,
  System.tab.r260.full System.K N System.tab), (2878, System.tab.r236.full System.K N System.tab),
  (2884, System.tab.r251.full System.K N System.tab), (2896, System.tab.r216.full System.K N
  System.tab), (2916, System.tab.r217.full System.K N System.tab), (3036, System.tab.r264.full
  System.K N System.tab), (3040, System.tab.r271.full System.K N System.tab), (3047,
  System.tab.r226.full System.K N System.tab), (3048, System.tab.r269.full System.K N System.tab),
  (3057, System.tab.r232.full System.K N System.tab), (3113, System.tab.r245.full System.K N
  System.tab), (3137, System.tab.r237.full System.K N System.tab), (3159, System.tab.r270.full
  System.K N System.tab), (3181, System.tab.r235.full System.K N System.tab), (3183,
  System.tab.r244.full System.K N System.tab), (3329, System.tab.r210.full System.K N System.tab),
  (3350, System.tab.r253.full System.K N System.tab), (3375, System.tab.r261.full System.K N
  System.tab), (3376, System.tab.r262.full System.K N System.tab), (3377, System.tab.r221.full
  System.K N System.tab), (3378, System.tab.r219.full System.K N System.tab), (3382,
  System.tab.r265.full System.K N System.tab), (3385, System.tab.r241.full System.K N System.tab),
  (3391, System.tab.r214.full System.K N System.tab), (3395, System.tab.r225.full System.K N
  System.tab), (3400, System.tab.r238.full System.K N System.tab), (3402, System.tab.r233.full
  System.K N System.tab), (3403, System.tab.r230.full System.K N System.tab)]

theorem match0_0_ok : (Nat.beq (bitsOf match0_0) match0_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match0_0) = true := by
  decide +kernel

theorem match0_0_vanish : RowsVanish bad System.value match0_0 :=
  ⟨System.r227_vanishes, System.r228_vanishes, System.r240_vanishes, System.r222_vanishes,
  System.r239_vanishes, System.r250_vanishes, System.r229_vanishes, System.r249_vanishes,
  System.r248_vanishes, System.r247_vanishes, System.r255_vanishes, System.r256_vanishes,
  System.r212_vanishes, System.r243_vanishes, System.r252_vanishes, System.r231_vanishes,
  System.r266_vanishes, System.r220_vanishes, System.r267_vanishes, System.r234_vanishes,
  System.r223_vanishes, System.r260_vanishes, System.r236_vanishes, System.r251_vanishes,
  System.r216_vanishes, System.r217_vanishes, System.r264_vanishes, System.r271_vanishes,
  System.r226_vanishes, System.r269_vanishes, System.r232_vanishes, System.r245_vanishes,
  System.r237_vanishes, System.r270_vanishes, System.r235_vanishes, System.r244_vanishes,
  System.r210_vanishes, System.r253_vanishes, System.r261_vanishes, System.r262_vanishes,
  System.r221_vanishes, System.r219_vanishes, System.r265_vanishes, System.r241_vanishes,
  System.r214_vanishes, System.r225_vanishes, System.r238_vanishes, System.r233_vanishes,
  System.r230_vanishes, trivial⟩

theorem match0 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match0_0_bits) :=
  (Bits.of_portion portion1 _ match0_0_ok (match0_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
