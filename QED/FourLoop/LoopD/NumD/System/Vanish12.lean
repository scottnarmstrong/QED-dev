/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows16
public import QED.FourLoop.LoopD.NumD.System.Rows17

/-!
# The relations of the certificates at `d = 4`, part 12

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r8925-8926 r8932 r8939 r8943-8950 r8953-8954 r8964 r8966 r8968-8969 r8971-8981 r8983 r8990-8992
r8994-8999 r9001-9004 r9006-9010 r9012 r9014 r9018 r9020 r9022 r9024-9026 r9029-9030 r9032-9033
r9037-9041 r9043-9044 r9046 r9048-9049 r9051 r9053 r9055 r9058-9060 r9062-9065 r9074-9080
r9084-9085 r9087 r9090-9093 r9095-9097 r9099-9105 r9112-9114 r9116 r9124-9127 r9129-9134
r9136-9137 r9139-9153 r9155-9158 r9162-9168 r9170-9173 r9185-9186 r9188-9191 r9194 r9197
r9199-9203 r9209-9211 r9214 r9217 r9219-9220 r9225 r9227-9230 r9232-9235 r9237-9241 r9244-9251
r9253-9254 r9259-9262 r9264-9265 r9267-9271 r9273-9276 r9278 r9280-9282 r9289-9290 r9295-9296
r9299-9302 r9304-9305 r9307 r9309-9324 r9349-9350 r9355 r9360 r9362 r9364-9365 r9369-9370 r9376"

end QED.FourLoop.LoopD.NumD.System
