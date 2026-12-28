/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopCheck
public import QED.FourLoop.LoopC.Traces.Start

/-!
# Traces of group IV(c): the trace 6

The labels of the trace `6`, cut into groups, and the check of the trace by the kernel, with all 150
words of the closed loop.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel

namespace QED.FourLoop.LoopC.Traces.Place6

/-- The function with the values `a`, `b`, `c`, `d`, `e`. -/
def selD (a b c d e : Dot) (i : Nat) : Dot := (Nat.rec (motive := fun _ => Dot) a
    (fun i _ => (Nat.rec (motive := fun _ => Dot) b
    (fun i _ => (Nat.rec (motive := fun _ => Dot) c
    (fun i _ => (Nat.rec (motive := fun _ => Dot) d
    (fun _ _ => e) i)) i)) i)) i)

/-- The generators. -/
def basis (i : Nat) : Vec := (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 1)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 256) (nat_lit 2) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 16)
    (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0x1ffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64)
    (selD (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 2) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))))
    (fun _ _ => (.mk (nat_lit 256)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))) i)) i)) i)) i)

/-- The momenta of the open line. -/
def lineV (i : Nat) : Vec := (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 256)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 257)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 260)
    (selD (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil)))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 320)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil)))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 321)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil)))))))
    (fun _ _ => (.mk (nat_lit 324)
    (selD (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil)))))))) i)) i)) i)) i)) i)

/-- The first momentum of the closed loop. -/
def k1 : Vec := (.mk (nat_lit 16)
    (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0x1ffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)))

/-- The second momentum of the closed loop. -/
def k3 : Vec := (.mk (nat_lit 17)
    (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)))))

/-- The third momentum of the closed loop. -/
def pv : Vec := (.mk (nat_lit 20)
    (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 192) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 0) (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)))))

/-- **The vectors are those of the trace.** -/
theorem args_ok : argsOkP (2 ^ 4609 - 1) (TraceModel.colOf placeKey) (TraceModel.colOf placeWidth)
    6 basis k1 k3 pv lineV = true := by
  decide +kernel

/-- The steps. -/
def steps : Steps :=
  .site (nat_lit 4) <| .site (nat_lit 3) <| .prop (nat_lit 0) <| .site (nat_lit 0) <| .prop (nat_lit 1) <| .prop (nat_lit 1) <| .site (nat_lit 1) <| .prop (nat_lit 2) <| .site (nat_lit 2) <| .prop (nat_lit 0) <| .done

/-- The labels of the group 5. -/
def g5 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004081f00cccd0eeececeeb0007f84201999e19dd9d9dd6000ff0800333442bbb3b3babf822c0c00666687776767768004001c00ccd10ceececeecfe08404801999e19dd9d9dda001000780333442bbb3b3bb4001f01180666587776767778004201c00cccd0ceececeef0008004201999e15dd9d9dde000fe08403334433c33b2b3c002101000666886786765777e04781900cccf0cf0cecaef000800420199a215e19d95de0010607803334433c33b32bc001e81200666886786766668003e01c00ccd10cf0cecccf0e04607601999e19e19d999e0010407c0333442bc33b333bf81ec1280666687786766768003c02000ccd10cf0ceccecf809003c01999e19e19d99da001000780333442bc33b33b4001e01300666687786766778003c02c00cccf0cf0cecceefa09b02601999a19e19d99de100c00b803333c2bc33b33bc0020c0f00666886786767568003f82100ccd10cf0cececb0007804a01999a1de19d9d9a000f807003334433c33b3b33d82580d00666786786767668004101f00ccd10af0cececd0007804c01999a1de19d9d9e001000a003334433c33b3b3c002200e00666786786767678004002400ccd10af0cececefe08f03001999a1de19d9dd60010808003334433c33b3bac101b41380666786786767758004002100ccd10af0ceceeb0007804c01999a1de19d9dd9f413604c03332c3bc33b3bb4002600600666786786767768303083100cccd0cf0ceceed0008403801999e15e19d9dda0011006803332c3bc33b3bbc001c0150066668678676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003f02100ccd10ad0cececf0008003c0199a219a19d9dd61c0aa0c40333343b433b3bb4002101100666886686767768602d82f00cccf0cd0ceceed000800440199a215a19d9dda0010007803333c33433b3bbc181941680666686686767777c05001200cccf0ad0ceceef0008103f0199a219d59d99de0010207c0333343bab3b3bbc001fe1080666786756767778003fc2000ccd10aeaceceef0008083e0199a219d99d999e000fc08603334433b33b33b4001f41100666687766766778003f01e00ccd10ceccecceeff08383f01999e19d99d99de0010007e0333442bb33b33bc002000f80666886766767678003f02200cccd0eecceceed0008103c01999e19d99d9dda001020800333442bb33b3bb4002001080666687766767778004002200ccd10cecceceef0008403801999e19d99d9dde001000840333442bb33b3bbc002060f80666886776765678003f82100ccd10ceececaed0007e03c0199a219dd9d95de020f209003333c33bb3b2bbc002020fc0666885776765778003fc2100ccd10ceececccd0008303e0199a219dd9d999e0010207c03334433bb3b33ac0020c0f00666687776766768004102200ccd10ceececced0107c84101999e19dd9d99da001000820333442bbb3b33b3f822c0d00666687776766778004002400ccd10ceececceefe09602201999e19dd9d99de001000880333442bbb3b33bc001fc1000666886776767578004082100ccd10ceecececd0606f04c01999a1ddd9d9d9e0c0e809003333c33bb3b3b3c001f8100066688577676767) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003c02c00ccd0ecf0ceceecf80a402001999dd9e19d9dda100c00b8033343abc33b3bb4002200d00666578786767778004002200cccceef0ceceef0009002801999dd9e19d9dde0010007e03334432b33b3bbc002060f80666886576767678003f82180ccd10caececeed0007e0400199a2195d9d9dde020f209003333c32bb3b3bbc002020fc0666885576767778004001e00ccd10cb0ceceed000800440199a219619d9dde080e409803333c32c33b3bbc002001080666885586767778004002080ccd10ccaceceef000800410199a219999d99de000ff08403334433333b3b3c002000f40666886666767768004181e00cccd0eccceceef000820400199a219999d9dde020f908203333c33333b3bbc002001040666885666767778003e82200ccd10ccececccf0008203b0199a2199d9d99da00108088033344333b3b33bbf82380c00666786676766778003f82100ccd10acececcef0008083e0199a2199d9d9d9a00100084033344333b3b3bac001f41100666687676767768003f02200ccd10ccececeecff08383f01999e199d9d9dda0010007e0333442b3b3b3bb3f02380d00666687676767778004001c00ccd10ccececeeefc08204201999e199d9d9dde001000780333442b3b3b3bbc002040f80666886686766678004002200ccd10cd0cecced0007c03c0199a219a19d99de000fe08403333c33433b33bc002000f00666885686766778003e82200ccd10cd0ceceaf0008303c0199a219a19d9d9a0010808003334433433b3b3bc82e8028066678668676767) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8103e81f00ccd0eccececcef03075849019999e19d9d9dda020ed098033343b33b3b3bb3f02380d00666678676767778203702700ccd0eccececeef0008d0360199a1d9a19d99de140d4098033343b3433b3b3bd826c0b80666678686767767e04e80f00ccd0ecd0ceceed04078044019999dda19d9dde000e00a8033343b3433b3bbc201701800666776686767778003e02400ccd0ead0ceceef03075849019999e1d99d99de020ed098033343b3b33b33bc001f01180666678766767778003e02400ccd0ececceceeeff0818410199a1d9dd9d95ddfa11506e033333c3bb3b33b3fc2260d00666876776766768303982300ccccf0eececceefe0800480199a1d9dd9d99ddfc10e074033333c3bb3b3b3bf82300d00666876776767677f04381d00ccccf0eececeecfe08a0320199a1d9dd9d9dda000f808c03332bc3bb3b3bbc002200d80666677776767778003a02700ccceeceececeef000880360199a1d5dd9d9dde080da09c033343b3c33b2bbbd82580d00666876786766678902283800ccccf0f0ceccecf809003c0199a1d9e19d99da000f0098033333c3c33b33bbf02200f00666677786766778004c00c00ccd0ecf0cecceef80a402001999dd9e19d99de00108070033343abc33b33bc301681780666678786767668702303b00ccd0ecf0cececd0007804c019999e1e19d9d9e00110070033343b3c33b3b3bb82ec0400666678786767757e04781900ccd0ecf0ceceeb0009002c019999e1e19d9dd9ec14604403332bc3c33b3bb428164188066667778676776) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004401a00ccd0aef0ceceef0307584901999da15d9d9dde080e409803333b42c33b3bbbf02180f80666867586767777d04a81700ccced0cececcef0008403a01999da19d9d9dde001080740333433b3b3b3bbc3814c1900666768686766778303582900ccd0ced0cecceef40a602201999da1a19d9d9e0011006c0333433b433b3b3bf02480b80666768686767767c05101000ccd0ced0ceceed0007804801999da1a19d9dddec14604403333343433b3bbc002400b00666867686767777b05380f00ccceced0ceceeefa09f01e0199a199a19d9dde060eb09203333b43bb3b2bbc001f01180666768776766778003e02200ccd0ceeececcef0008403a019999a1dd9d9dde000f808c03334333bb3b3bbbb82ec0400666768786765777f04781800ccd0cef0cecaef0c05a05e01999da1e19d999e000f00940333433bc33b333c481141c00666768786766767f03d82500ccd0cef0cecced0009002c01999da1e19d99de140ba0bc03333343c33b33bc001e01300666867786766778502c83100cccecef0ceccef060610620199a199e19d99de000f009803333b43c33b3b3c001e01300666867786767678003c02600ccced0f0ceceed0a05d05e019999a1e19d9dda000f00980333433bc33b3bb3f02200f00666767786767767d04d81300ccd0ccf0ceceed00070058019999a1e19d9dde0010008803333b3bc33b3bbc001c01500666866786767777f840c2080ccd0ecaececeeefc08603c0199a1d9619d9dddfa11506e033333c3333b3bbbfc2260d0066687666676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004002400ccb10cd0ceccef0008004401996219a19d9d9e001000700332c433433b3bb3c02e00400665687686767778003402c00ccaf0cd0ceceef0008004201996219d59d9dde0010807c0332c433b33b33bc001f81100665886766767678004001d00ccb10cecceceed0008703a01995a1dd99d9dde001000880332c433b33b3bbc001ec1100665786766767778003f02100ccb10aecceceef0007a04601996219dd9d999e001000780332c433bb3b33b4081b01600665687776766778004001e00ccb10ceececceefc09d02201995e19dd9d99de000fc0840332c42bbb3b33bc002080f00665886776767668004002200ccb10ceececeeb0007904601995a1ddd9d9dda001000880332c433bb3b3bb4002140f00665786776767768004101f00ccb10aeececeed0007804c01995a1ddd9d9dde000f00880332bc33bb3b3bbc002000e00665886786765778004401800ccb10cf0cecccf0008005001996219e19d99da100e40880332b43bc33b33bbe02c00400665786786766778003802a00ccb10cf0ceceaf0008803001996219e19d9d9a100ac0d80332b43bc33b3b3c002001400665886786767678404e00800ccaf0cf0cececf0007804801996215e19d9d9e001000700332c433c33b3babe02980700665687786767767c04c01c00ccaf0cf0ceceed0007005001995a19e19d9dde001200600332bc2bc33b3bbc281741780666758686767778303282d00ccd0aed0ceceeef60a302201999d61e19d99ddf413604c033342bbc33b33bc002200d0066675878676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003802800cc8d0ef0ceceef0006006001991e19e19d9dde0c0da0a00332bb433b3b3bbc081d41300665867676767778003403000ccaed0d0ceceef000700500199619da19d9dddf41260600332bb43bb3b33bbf822c0d00665867776766778004801400ccaed0eececeef000900280199619ddd9d9dddf011c0780332bb43c33b33bbe02980700665867786766778402b03600ccaed0f0cececf0805606c0199619de19d9d9e100e40880332bb43c33b3bb4201c81100665867786767768003802800ccacd0f0ceceef000a002001995d9de19d9dde000e00a00332c333c33b3bbbe82700900665678676767777e04881900ccb0eccececeeef00b8010019959e1a19d9dde000d00b00332c3b3433b3bbc001dc1300665678766767778004481a00ccb0ececceceef0606405c019959e1dd9d99de080de09c0332c3b3bb3b33bc002240d00665678776767768003b82600ccb0eceececeed00068060019959e1dd9d9dde000d00b80332c3b3bb3b3bbc201c81100665678786766777c04c01c00ccb0ecf0ceccef0805606c019959e1e19d9d9e101380200332c3b3c33b3b3be02380f00665678786767767c05800800ccb0ecf0ceceed000a0020019959dde19d9dde000a00e00332bbb3c33b3bbc002400c00665875786767778004001f00ccb10caececeef00080042019962199d9d99de0010c0740332c4333b3b3b3c001f01180665886676767767f04a01400ccad0ecececeef0008003c019962199d9d9dde080c60bc0332bc333b3b3bbc002080f8066588567676777) <|
  .cons (nat_lit 14) (nat_lit 56) (nat_lit 2) (nat_lit 13) (nat_lit 0x7005001991da1e19d9dddc014006648677867677778048019919e1dd9d9dde200e006648767767677770050019919e1e19d9ddd801800664876786767778003c019922199d9d9dde001100664886766767778404001992219dd9d99de100f00664886776767677c04001992219dd9d9dda600a00664687776767776805801991e19dd9d9dde00140066488678676767) <| .nil

/-- The labels of the group 6. -/
def g6 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003c02600ccd10ed0cecccf000800440199a21da19d99d9f811e06403333c3b433b33b4002001200666887686766778004301c00cccf0ed0ceccef0008303c0199a21da19d9d5a0010c0700333443b433b3abc001fc1080666887686767658004202400ccd10ed0cececcfe07e04601999e1da19d9d9a001000700333443b433b3b3c001a81800666787686767678003f02000ccd10ed0ceceeb0008703601999e1da19d9dd6001000700333443b433b3bb4002080d00666787686767768003fc2080ccd10eeacecaef0007f84101999e1dd59d99de000ff0800333443bb33b2b3c002040f80666887766765768004082100ccd10eeccecaef0008303c01999e1dd99d95de000fa08c0333443bb33b333c002021000666787766766678004081f00ccd10eeccecced0107d84101999e1dd99d99da001000880333443bb33b33bc0020c0d80666787766766778004002200ccd10eeccececf0008003e01999e1dd99d9d9e001000780333443bb33b3bb4001f01200666787766767768004001e00cccf0eecceceef0007f0420199a21ddd9d959a000f808c0333443bbb3b2b3c002040f80666887776766578004101d00ccd10eeececccd0007f84001999e1ddd9d999a001000980333443bbb3b333be82480c80666787776766678004101e00ccd10ef0cecacd000880340199a21de19d959e000f40900333443bc33b32b4001e81200666887786766578004101e00ccd10ef0cecccb000780480199a21de19d999a0411206403333c3bc33b333400278050066678778676667) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004f00a00cccef0f0cecccf0008e0280199a1dde19d999e080d40b003333bbbc33b333c002001040666887566767768004002100ccd10eacceceef0008103e0199a21d5d9d99de000fd0840333443abb3b3b34001f41100666887576767678004041f00ccd10eaececeeb0008103e0199a21d5d9d9dd9fe10e07003333c3abb3b3bb4002001100666887576767778004381b00cccf0eaececeef000800420199a21d619d9dd6001000780333443ac33b3bb3f02380d00666787586767768004401a00cccf0eb0ceceef0008003f0199a21d959d99de0010007c0333443b2b3b3bbc002001040666787656767778004042000ccd10ecccecccf000800410199a21d999d99da000fe07c0333443b333b33bc001f41100666787666766778004181e00ccd10ecccececf0007f84001999e1d999d9d9e000fe08c0333443b333b3bb3fc20e0ec0666787666767768004001e00ccd10eccceceef0007d04601999e1d999d9dde000fc0880333443b3b3b2bbc0020a0f00666887676766668004301c00ccd10ecececccf0007f0420199a21d9d9d99d6000fe07c0333443b3b3b33b4081d41300666787676766768004001e00ccd10ecececcef0406406001999e1d9d9d99de000fa0880333443b3b3b3b34002021000666787676767668004001800ccd10ececececf0008103c0199a21d9d9d9dd6020f908803333c3b3b3b3bac002001200666887676767768003f82000cccf0ecececeed0007805001999e1d9d9d9dde001040780333443b433b2bbc001fc108066688768676666) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x7e844c1c80ccceeeccceceeefe0880380199a1dd9d9d95de000fa088033343bb3b3b333c0c1d61240666778676766767f841c1e00ccd0eecececced0406406001999de19d9d99ddf8100098033343bb3b3b33bbe826c0980666777676766778004181e00cccef0cececeed0008303c0199a1dd9d9d9dda060ed08e03333bbb3b3b3bb4001e01400666778676767778004402000ccd0eecececeef0009002c01999ddd9d9d9dde040f0090033343bb433b2bbbf82340c80666877686766678303782600cccef0d0cecced0007904a0199a1dda19d99da0010c07003333bc3433b33bc001f81000666877686766777805401300ccceeed0ceccef0007d0440199a1dda19d9d5e180b40bc03333bc3433b3b34001e41200666877686767668003503000cccef0d0cececf000720540199a1dda19d9d9df812c05003333bbb433b3b3be82440d00666778686767758103c82300ccd0eed0ceceeb0007a04801999de1a19d9dda000d40c8033343bb433b3bb3f02180f80666777686767768004401e00ccceeed0ceceeefd08a83701999de1d99d95ddfe10507e033343bbb33b2bbc0022c0c00666778766766778004581700ccd0eeecceccef0307684701999dddd99d99de0010007803333bc3b33b3bbc002000f00666877766767778003e02300ccceeeecceceef0008183e0199a1dddd9d959e040f208c03333bc3bb3b333c081e01280666877776766678103982700ccd0eef0cecacf0008303c0199a1dde19d995dd019800803333bc3c33b3334082240c8066687778676666) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x7e04a81000ccaf0ecececeed0008804001995e1d9d9d9dde001000700332c43b433b33b4002001400665887686766778403202c00ccaf0ed0ceccef0008003c0199621da19d9d9a001000600332c43b433b3b3c201901600665787686767678004002400ccb10ed0ceceeb000800300199621da19d9dd9f01280700332bc3b433b3bb4001c01400665787686767778004001f00ccb10eeaceccef0008403a01995e1dd59d9dde000fc0880332c43bb33b2bbc002081080665887766766678004002100ccb10eeccecced0007205001995e1dd99d99de001020780332bc3bb33b3b3c001e41380665787766767768004001e00ccaf0eecceceef0007f0400199621ddd9d959e000fa0880332c43bbb3b32bc002140d00665887776766668004002200ccb10eeececccefe09202c01995e1ddd9d999e000fc0880332c43bc33b2b3c002200d00665887786766578003e02800ccb10ef0cecccd000800480199621de19d999dd01840200332bc3bc33b333c002000fc0666877566767778083e02200ccd0eeaececcef0008183e0199a1dd5d9d9d9dfa11506e03333bc2bb3b3bb4001fe1080666877576767768004381b00cccef0aececeef0008303a0199a1dd5d9d9dde060e509a03333bbabb3b3bbbf02380d00666778586767768203d02000ccd0eeb0ceceed0008803401999de1619d9dde00110068033343bac33b3bbc201901600666777586767778183ac2480cccef0ccceccef0107d8420199a1dd999d99de000f209403333bc3333b3bbc001e4128066687766676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004001e00cc910eeccececf000800440199221dd99d9dda0014003803323c3bb33b3bbc002101100664887776766678004001c00cc910ef0cecccf0008003e019961dd5d9d9dde000f80880332bbc3333b3bbc001f01080665877666767778303582900ccaef0cececcef0406d058019961dd9d9d99de000f20940332bbc33b3b3b3bf82240e00665877676767677d04f01100ccaef0cececeed00088038019961dd9d9d9dda000f00880332c3bb3b3b3bbc001e01280665777676767778403202c00ccaef0d0cecceef8094028019961dda19d99de100c80b00332bbc3433b3b3be02300f00665877686767677c04a01800ccaef0d0ceceed08064058019961dda19d9dda000e00a00332bbc3433b3bbc002c00400665877686767778803c02000ccaeeed0ceceef0007b04801995de1d99d99de001120640332c3bbb33b33bc0021c0d80665778776766678103b82400ccb0eeeececccf0806605401995de1e19d999e100dc0980332c3bbc33b333c002001080665887576767768004002200ccb10eaececeef0008003c0199621d999d99de0010007c0332c43b333b3b3c002001100665887666767768004001e00ccb10eccceceef0008803e01995e1d999d9dde001020800332c43b3b3b333c002001080665887676766768004001a00ccb10ecececcef0007a04801995e1d9d9d99de001060780332c43b3b3b3abc001e41300665887676767668004001e00ccb10ececececf0206e05401995e1d9d9d9d9e001040700332c43b3b3b3bac00200130066588767676776) <|
  .cons (nat_lit 9) (nat_lit 56) (nat_lit 2) (nat_lit 11) (nat_lit 0x180600664778676767776014019921dd9d9d9ddd80600664778766767776018019921ddd99d9dde0030066488767676677800c0199221d9d9d9d9e0060066488767676776c00801991e1d9d9d9dde0020066488776676677) <| .nil

/-- The labels of the group 7. -/
def g7 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004e00600ccd0eef0cecced0806405801999ddde19d99da000e009003333bbbc33b33bc002780500666778786767668004f00a00ccd0eef0cececd0406a05801999ddde19d9d9a0010006003333bc3c33b3b3c002000c00666877786767678003802c00ccceeef0cececf0007205401999de1e19d9dd6000e40a8033343bbc33b3bac201d01080666777786767758003802400ccceeef0ceceed0008103e0199a21ddd9d91ddfe10807803333c3bbb3b2bb4002001100666887776765778104001e00cccf0eeececaef0007f0420199a21ddd9d99d5fe10607c03333c3bbb3b33ac002000e00666887776766768103b82800cccf0eeececced0008403c01999e1ddd9d99de000fe08403333c3bbb3b3abc002000f00666887776767668004102000cccf0eeecececd0008403c01999e1ddd9d9d9e001000880333443bbb3b3bac0020c0e00666787776767758003a02a00cccf0eeececeed0007e0440199a21de19d91de001040780333443bc33b2bb4081e01200666787786765768004001800ccd10ef0cecaef0007205401999e1de19d95de001040780333443bc33b33ac002001800666887786766768004e00600cccf0ef0cecced0007a0480199a21de19d9d5a0010607803333c3bc33b3ab4002001400666887786767578004401a00ccd10ef0cececb0207304e01999e1de19d9d960011c05003333c3bc33b3b34002000c00666787786767678003f02200ccd10ef0cecee8fe08803801999e1de19d9dd2001000600333443bc33b3bac001c8180066678778676775) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8203882900ccaf0eeececced000800380199621ddd9d99de000d00a00332bc3bbb3b33bc001fc1100665787776767668004001c00ccb10eeecececf0007804401995e1ddd9d9d9e001060700332bc3bbb3b3bac002001200665887776767768003c02400ccaf0eeececeed000800300199621de19d95de080e40980332bc3bc33b2bbc002001800665887786766768404001400ccaf0ef0cecced0009003801995e1de19d99de000f40900332c43bc33b3a3c002200d00665887786767568004002400ccb10ef0ceceaf0408403401995e1de19d9d5e000fc0880332c43bc33b3b2c002001200665887786767668403702600ccaf0ef0cececd0008003801995e1de19d9d9e001000600332c43bc33b3bac101d81500665787786767758002803400ccaf0ef0ceceed0107c0440199a1dddd9d91de020fa084033343bbbb3b2bb3e82600a80666778776765778104381700ccd0eeeececaef0307284d01999ddddd9d95de040e40a003333bc3bb3b33b4081cc1480666877776766767e844c1c80ccceeeeececced0008c03001999de1dd9d99de000f8070033343bbbb3b33bc101781a00666777776766778003e02400cccef0eecececf0007c0480199a1dddd9d9d9df812405803333bbbbb3b3b3c001f01200666778776767768003e02400ccd0eeeececeecfc08e03601999ddddd9d9dd9fc110070033343bbc33b23bc001c81500666778786765778003903000ccd0eef0cecaef0807404201999ddde19d95de040f0090033343bbc33b33ac00270060066677878676676) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003c02800cc910eeecececd000800380199221ddd9d9d9e000dc0a803323c3bbb3b3b3c002080e00664887776767758004002400cc910eeececeed0007205001991e1ddd9d9dda001000900332443bc33b2bbc002000c00664887786766768003003800cc8f0ef0ceccef000800380199221de19d9d9a000e00a003323c3bc33b3b3c002001200664887786767758004001800cc8f0ef0ceceecfa09502e01995de1dd9d95ddf81260540332c3bbbb3b2bbc181ac1480665778776766768003982a00ccb0eeeececced0008003c01995de1dd9d99de001100780332c3bbbb3b33bc002200d80665777776766778003c02600ccaef0eecececf0007804c019961dddd9d9d9e000f00980332bbc3bb3b3bb4001e01300665877776767768005400e00ccaeeeeececeeef40a202801995de1e19d95de080ec0a80332c3bbc33b2bbc201901600665778786766768404001400ccb0eef0cecced0009003001995de1e19d99de000a00d00332c3bbc33b33bc001401e00665777786766777a05800a00ccaef0f0ceceaf04084034019961dde19d9d5e100cc0a80332bbc3c33b3b33a03080400665877786767668004001c00ccb0eef0cececef00b800801995ddde19d9d9de81440500332bbc3c33b3bac101c81300665877786767758004801800ccaef0f0ceceed00090038019961dde19d9dda000a00f00332bbbbc33b3bb4002080f00665887776765768004002800ccb10eeececaef0008603801995e1ddd9d95de000fc0880332c43bbb3b33ac002000c0066588777676676) <|
  .cons (nat_lit 24) (nat_lit 56) (nat_lit 2) (nat_lit 15) (nat_lit 0x7c01100198dde1dd9d9dddf004400663877776767778000f80198e21ddd9d99de0003e00663887776767678001080198e21ddd9d9dda3003400663787776767777d811001991de1dd9d99de0603f00664877776766777d811001991de1dd9d9d9df604400664877776767678480e801991de1dd9d9dda1203a00664877776767767c011001991de1e19d99de0003c006648777867667778013001991de1e19d9d9df004400664877786767677c011001991de1e19d9dd9e004c0066487778676776a0008001991ddde19d9dddfe04100664887776765778001040199221ddd9d99da0003e006648877767667779811c01991e1ddd9d99de0603e0066488777676757) <| .nil

/-- All labels, one list for each group. -/
def lists : Tabs :=
  .cons g5 <| .cons g6 <| .cons g7 <| .nil

/-- How the labels are read. -/
def rd : Read := .mk (nat_lit 28816552516609911) (nat_lit 72041036939001855) (nat_lit 8) (nat_lit 8) (nat_lit 192) (nat_lit 10) (nat_lit 8) (nat_lit 1152) (nat_lit 79)

/-- The labels and the sizes of the coefficients are in their bounds. -/
theorem fits_ok : checkFits rd (nat_lit 5510443040768) (nat_lit 28825382969370487) (nat_lit 3) (nat_lit 140737488355328) lists = true := by
  decide +kernel

/-- **The trace is the sum of the lists.** -/
theorem check_ok : placeCheck (nat_lit 4609) (nat_lit 3072) (nat_lit 2) rd steps basis k1 k3 pv lineV Start.start lists = true := by
  decide +kernel

/-- **The lists are those of the trace `6`**, for every dimension. -/
theorem pass : PlacePass 6 (TraceModel.tabs lists) :=
  placePass_of_checks (N := 4609) (by norm_num) (by decide) rfl rfl (by decide +kernel)
    (by decide +kernel) le_rfl args_ok Start.start_ok fits_ok check_ok

end QED.FourLoop.LoopC.Traces.Place6

end

end
