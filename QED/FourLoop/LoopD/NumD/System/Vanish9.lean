/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows12
public import QED.FourLoop.LoopD.NumD.System.Rows13

/-!
# The relations of the certificates at `d = 4`, part 9

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r7039-7040 r7042 r7046 r7056 r7061 r7063-7064 r7066 r7072 r7076-7078 r7089 r7091-7098 r7104
r7115-7116 r7121 r7128 r7131-7132 r7134-7136 r7138-7141 r7144-7145 r7148-7149 r7152 r7154 r7158
r7160 r7165 r7167-7168 r7170-7171 r7174-7177 r7179-7180 r7182-7185 r7188 r7190-7191 r7193 r7198
r7200 r7203 r7205 r7213 r7215 r7218 r7221-7222 r7224 r7229-7231 r7236 r7251-7252 r7255 r7257-7260
r7263-7266 r7268 r7270 r7277 r7281 r7283 r7287 r7292 r7300-7301 r7304 r7308 r7313-7315 r7318
r7324-7327 r7342 r7351-7352 r7358-7359 r7361-7365 r7369-7370 r7385 r7402-7404 r7410-7412
r7417-7418 r7426 r7428-7431 r7433 r7435-7438 r7440 r7442-7446 r7448 r7450 r7452-7453 r7456-7458
r7461 r7468 r7470 r7472 r7474 r7479-7480 r7482 r7484 r7486 r7488 r7490 r7493 r7496 r7499 r7502
r7504 r7507 r7509 r7511-7512 r7518-7519 r7523 r7529 r7533-7535 r7541 r7544-7546 r7557-7558 r7560
r7562-7566 r7568 r7572 r7574 r7577 r7582 r7589 r7596-7598 r7601 r7603 r7605-7609 r7614 r7619-7620
r7625-7626 r7628 r7637-7638 r7640 r7648 r7650 r7652 r7654 r7660-7662 r7665-7666 r7671-7673
r7681-7682 r7684-7686 r7689-7691 r7698-7701 r7703-7705 r7708 r7730-7732 r7734-7735 r7737"

end QED.FourLoop.LoopD.NumD.System
