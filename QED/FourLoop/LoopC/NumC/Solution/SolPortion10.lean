/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolList
public import QED.FourLoop.LoopC.NumC.Long.System2.Ready
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The functions of the certificates in `Long.System2`
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

-- the number of each function of `Long.System2` in the list of the solution, with 16
-- bits for each one; 65535: the list does not have the function
number_text map10 "
f420f430fa50faf0b880b890fa40f8b0c550c560f870f9e0f9f0fb80fb900de00dd00dc00db00da00d900d800d700d60
0d500d400d300d200d100d000cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c100c000bf00be0
0bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a60
0a500a400a300a200a100a0009f009e009d009c009b009a0099009800970096009500940093009200910090008f008e0
08d008c008b008a0089008800870086008500840083008200810080007f007e007d007c007b007a00790078007700760
07500740073007200710070006f006e006d006c006b006a0069006800670066006500640063006200610060005f005e0
05d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a00490048004700460
04500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e0
02d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a00190018001700160
01500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000"

/-- The functions of `Long.System2` have the same labels in the list of the solution. -/
theorem portion10 : Portion (fun j => one (Long.System2.label j)) 223 (fun j => one (label j)) M
    (digit16 map10) :=
  Portion.of_labels Long.System2.le_K le_K (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Solution
