/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolList
public import QED.FourLoop.LoopC.NumC.Long.System.Ready
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The functions of the certificates in `Long.System`
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

-- the number of each function of `Long.System` in the list of the solution, with 16
-- bits for each one; 65535: the list does not have the function
number_text map9 "
e650f5a0f810f5b0f820f3e0f3f0f6b0f3d0f6c099b099c0efa0a250acb0acc00d700d600d500d400d300d200d100d00
0cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b80
0b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a200a100a00
09f009e009d009c009b009a0099009800970096009500940093009200910090008f008e008d008c008b008a008900880
0870086008500840083008200810080007f007e007d007c007b007a00790078007700760075007400730072007100700
06f006e006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a005900580
0570056005500540053005200510050004f004e004d004c004b004a00490048004700460045004400430042004100400
03f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a002900280
0270026002500240023002200210020001f001e001d001c001b001a00190018001700160015001400130012001100100
00f000e000d000c000b000a0009000800070006000500040003000200010000"

/-- The functions of `Long.System` have the same labels in the list of the solution. -/
theorem portion9 : Portion (fun j => one (Long.System.label j)) 216 (fun j => one (label j)) M
    (digit16 map9) :=
  Portion.of_labels Long.System.le_K le_K (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Solution
