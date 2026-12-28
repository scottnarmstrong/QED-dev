/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows10
public import QED.FourLoop.LoopD.NumD.System.Rows9

/-!
# The relations of the certificates at `d = 4`, part 6

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r4411-4412 r4414 r4417 r4422-4423 r4425-4428 r4434 r4436 r4448-4449 r4454-4458 r4461 r4464 r4467
r4470 r4473-4475 r4478-4480 r4482 r4484-4485 r4491 r4495-4496 r4501 r4503 r4508-4509 r4511 r4513
r4515-4516 r4518-4519 r4544 r4547 r4550-4551 r4554 r4558 r4580 r4586 r4589 r4591 r4595 r4597 r4601
r4603-4606 r4609 r4617 r4620 r4632 r4648-4649 r4654 r4665 r4670-4671 r4673 r4675 r4677 r4679-4681
r4683 r4688 r4690 r4713-4714 r4716-4717 r4720 r4722-4724 r4726-4730 r4734 r4739 r4742 r4746
r4749-4750 r4753 r4755-4757 r4768 r4771-4772 r4774 r4777-4779 r4787 r4792-4793 r4795 r4797 r4800
r4802-4803 r4810 r4813 r4816 r4821 r4826 r4834 r4837-4840 r4842-4843 r4845 r4847-4848 r4850
r4855-4856 r4858 r4862 r4866 r4880 r4882 r4884 r4891-4892 r4907-4908 r4912 r4916 r4920-4921 r4923
r4948-4950 r4952-4953 r4955 r4961 r4967-4968 r4970-4973 r4979 r4984 r4987 r4989 r4997 r4999-5003
r5009-5010 r5013-5014 r5017 r5021-5025 r5027-5028 r5030-5031 r5033-5035 r5037 r5040-5041
r5043-5044 r5047 r5050 r5052 r5054 r5057 r5059-5060 r5063 r5077-5078 r5080 r5083 r5086 r5089 r5092
r5095-5098 r5100 r5102-5104 r5106 r5113 r5115-5116 r5121-5122 r5131 r5134 r5136 r5141-5143 r5146
r5148 r5151 r5156-5158 r5161 r5165-5166 r5168-5169 r5178 r5184 r5192 r5194-5195 r5210 r5216"

end QED.FourLoop.LoopD.NumD.System
