/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopCheck
public import QED.FourLoop.LoopC.Traces.Start

/-!
# Traces of group IV(c): the trace 7

The labels of the trace `7`, cut into groups, and the check of the trace by the kernel, with all 150
words of the closed loop.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel

namespace QED.FourLoop.LoopC.Traces.Place7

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
    7 basis k1 k3 pv lineV = true := by
  decide +kernel

/-- The steps. -/
def steps : Steps :=
  .site (nat_lit 4) <| .site (nat_lit 3) <| .prop (nat_lit 0) <| .site (nat_lit 0) <| .prop (nat_lit 1) <| .site (nat_lit 1) <| .prop (nat_lit 2) <| .prop (nat_lit 2) <| .site (nat_lit 2) <| .prop (nat_lit 0) <| .done

/-- The labels of the group 5. -/
def g5 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003f02100ccd10b0ccececf0606b05201999a1e199d9dda000f807803334434333b3bb4002340d80666786866767768004001e00ccd10b0cceceed0009002c01999a1e199d9dde0c0ca0b403332c3c333b3bbc001c01500666786866767777d04f80f00cccd0d0cceceef0007c04801999e16199d9dde000fe084033344343b3b2b3c002101000666886876765777e04781900cccf0d0ececaef000800420199a2161d9d95de00106078033344343b3b32bc001e81200666886876766668003e01c00ccd10d0ececccf0e04607601999e1a1d9d999e0010407c0333442c3b3b333bf81ec1280666687876766768003c02000ccd10d0ececcecf809003c01999e1a1d9d99da001000780333442c3b3b33b4001e01300666687876766778003c02c00cccf0d0ececceefa09b02601999a1a1d9d99de100c00b803333c2c3b3b33bc0020c0f00666886876767568003f82100ccd10d0ecececb0007804a01999a1e1d9d9d9a000f8070033344343b3b3b33d82580d00666786876767668004101f00ccd10b0ecececd0007804c01999a1e1d9d9d9e001000a0033344343b3b3b3c002200e00666786876767678004002400ccd10b0ecececefe08f03001999a1e1d9d9dd600108080033344343b3b3bac101b41380666786876767758004002100ccd10b0ececeeb0007804c01999a1e1d9d9dd9f413604c03332c3c3b3b3bb4002600600666786876767768303083100cccd0d0ececeed0008403801999e161d9d9dda0011006803332c3c3b3b3bbc001c0150066668687676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8103e81f00cccf0cecceceed0007f0420199a215d99d9dda001080740333343bb33b3bbc002000e00666886766767778203702700cccf0cecceceef0008003c0199a215d99d9dde0010207c03334433bb3b2bb4001fe1000666885776765778003fc2100ccd10ceececccd000810420199a219dd9d999e000fe08403334433bb3b33ac002081100666886776766767f844c1a00cccf0ceececced000800410199a215dd9d99da0010007003334433bb3b33bbf82280c80666786776766778004001e00ccd10aeececcef0007f0400199a219dd9d9d5e0010307c03334433bb3b3b2c0020c0f80666886776767667f04601a00cccf0ceecececf0007e0400199a215dd9d9d9e000fc07803334433bb3b3babfc2061040666786776767758004041f80ccd10aeececeeb0007c04401999a1ddd9d9dda0010009003334433bb3b3bb3f82001200666786776767768004002200ccd10aeececeed0007c04601999a19dd9d9dde0011006c03333c2bbb3b3bbc002000f00666886856766777e04301f00cccd0f0aceceef000800440199a21a159d9dddf810c07803333c342b3b3bbc002001080666885856767778004001e00ccd10d0ccecaef0008303c0199a21a199d999e0010008803334434333b33b3e02880800666687866766778004202200ccd10d0ccecceefc09d01e01999e1a199d99de001000880333442c333b33bc001f41100666886866767578004081f00ccd10d0ccececd0008803601999a1e199d9d9e0010808003334434333b3b3c281a8130066678686676767) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8602d02f00ccccf10ecececd0e0460760199a1da1d9d9d9a000f0098033333c43b3b3b3c002200e00666876876767677705d80800ccccf10ececeeafc08f0320199a1da1d9d9dd600120058033333c43b3b3bb3d828c0880666578876767768502c83100ccccef0ececeed000780580199a1da1d9d9dd9f014804003333bb43b3b3bb4201801700666875876767768004401a00cccaf10ececeef00080044019999de1d9d9dde0012005003333bb43b3b3bbc002001040666886566767778004081f80ccd10caececeed0007f8400199a2155d9d9dde0010007e033344332b3b3bbc002000f40666886666766778003fc2100ccd10ccccececf000800410199a219999d9dda0010408003334433333b3bbbfc2260d00666786666767778004002080ccd10accceceef0007e0430199a2199d9d99da001020800333442b3b3b33bc002020f80666886676767668004001f00ccd10ccecececf0007e03c0199a2199d9d9dda020ed09803333c333b3b3bb4002000fc0666885676767768004002200ccd10ccececeef0007c04801999e199d9d9dde001000840333442b3b3b3bbc001fc10c06668867567667780040c1f00ccd10ceacececf0007e0400199a219d59d9dddfe10308203333c33ab3b3bbc002020fc0666885756767778004002100ccd10ceccecaef0008083e0199a219d99d999e0010407603334433b33b33b4001f81100666886766766778083b42600cccf0cecceccef0008003f0199a215d99d99de000fa08803334433b33b3b3400210110066688676676776) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003802c00ccccd10ececeef0008004401999d9e1d9d9dde000e00a8033343343b3b3bbc001fe1080666876576767778083e42080ccd0ecccceceef0008103c0199a1d99d9d99ddfe10707e033343b33b3b3bb4002100e00666876676767778183ac2480ccccf0eaceceef010790480199a1d9d59d9dddfe10707e033343b3b33b33bbe82540b80666678766767767f04701800ccd0ececceceed0008403a019999e1d99d9dddf8104084033343b3b33b3bbc001fe1080666876776765778083e42080ccd0eceececcecfe0840480199a1d9dd9d99de0c0e8090033343b3bb3b3b3c0c1d61240666678776767758083c82400ccd0eceececeeb0007c046019999e1dd9d9dd9fc12c044033343b3bb3b3bb4001d01380666776776767778004002100ccd0eaeececeef0407204c019999e2159d9dde080e4098033343b42b3b3bbbf02480b80666678866766778602d82f00ccd0ed0ccecceef40a6022019999e2199d9d9de4174014033343b4333b3b3c3814c1900666678866767768003f82100ccd0ed0cceceed00078048019999e2199d9dde140ba0bc03332bc4333b3bbbd829c0780666677866767778004001e00ccd0ed0cceceef0805c06001999dda199d9dddf0140048033343ac333b3bbc101b41380666876876765777b04b01a00ccd0ed0ececccf12045070019999e21d9d99d9f0120078033343b43b3b33b4001e01300666678876766777e04401e00ccccef0ececcef000980180199a1da1d9d99ddf014804003333bb43b3b33bc002100e0066687587676677) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004401a00ccd0af0ececeef0008103e0199a19d5d9d9dddfa11506e03333b43333b3bbc0020c0f00666867666767778003f02200ccd0cecececcef0307584901999da19d9d9dda000fa0880333433b3b3b3bb4001f01180666768676767778004002100ccd0cecececeef0307584901999da1d99d99de000fa0880333433bb33b33bbf02380d00666768766767777e04701a00ccd0ceecceceef0008103e0199a19ddd9d95ddfa11506e03333b43bb3b33b40020c0f00666867776766767f04381d00ccced0eececceefe08b0300199a19ddd9d99ddfc10e07403333b43bb3b3b3c181bc1300666867776767678303982300ccced0eececeecfe08b0340199a19ddd9d9dda0010807403333343bb3b3bbc002200d80666767776767778004201c00ccd0cceececeeef609b02e01999da2199d99de1c0aa0c40333433c333b33bbd828c0880666668866767778203c02200cccecf0cceceef0606505a0199a19a199d9ddddc17602003333b443b3b2bbbf823c0c00666867876765778602d02f00ccced10ececccf0007804a0199a19e1d9d999e2408a0e003333b443b3b33b3f81ec1280666867876766768004801600ccced10ececcef0a05d05e019999a21d9d99de000f00980333433c3b3b33bc281641880666767876766778303083100ccd0cd0ececcef0007804c01999da21d9d9d9e000f00980333433c3b3b3b3c001e01300666768876767768502e82f00ccccd10ececeed0007804c0199a19e1d9d9dd9f811007803333b3c3b3b3bb3e826c098066686687676776) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003f02100ccb10acececeef0008003e01996219d59d9dde000f808c0332c433b33b33bc002180e80665886766767678004002100ccb10cecceceed0207504c01995a1dd99d9dde001000780332c433b33b3bbbf02440c80665786766767778004101f00ccb10aecceceef0008004401996219dd9d95de001040780332c433bb3b333c002000f00665886776766768004002200ccb10ceececcef0007704c01995e19dd9d99de0010407c0332c42bbb3b33bc001e81180665886776767667f04581a00ccad0eeececeed0008003c01996219dd9d9dda080de09c0332bc33bb3b3bb4001f81080665885776767768004801400ccad0eeececeef0006805c01995e19dd9d9dde001000700332c434333b33bc002001100665886866767678004002400ccb10d0cceceed0007005001995a1e199d9dde000d00b00332bc34333b3bbc002000e00665886876765778004401800ccb10d0ececccf000800500199621a1d9d99da100e40880332b43c3b3b33bbe02c00400665786876766778003802a00ccb10d0ececeaf000880300199621a1d9d9d9a100ac0d80332b43c3b3b3b3c002001400665886876767678404e00800ccaf0d0ecececf00078048019962161d9d9d9e001000700332c4343b3b3babe02980700665687876767767c04c01c00ccaf0d0ececeed0007005001995a1a1d9d9dde001200600332bc2c3b3b3bbc001f01180666758776767778003e02300ccd0aeeececeeef60a302201999d621d9d99ddf413604c033342bc3b3b33bc002200d0066675887676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003802800cc8d0f0ececeef0006006001991e1a1d9d9dde000ee0980332bb433b3b3bbc0021c0e80665867676767777d04e01200ccaed0ecceceeefe0940280199619dd99d9dde001120680332bb43bb3b33bc001e41180665867776766778303202e00ccaed0eececeed0206c0580199619ddd9d9dda000d00c00332bb43bb3b3bbc001e01300665867776767777805c00800ccaed10cceceeef00b80100199619e199d9dddf011c0780332bb443b3b33bbe02980700665867876766778402b03600ccaed10ecececf0805606c0199619e1d9d9d9e100e40880332bb443b3b3bb4201c81100665867876767768003802800ccacd10ececeef000a002001995d9e1d9d9dde000e00a00332c3343b3b3bbc001ec1100665876676767778303682800ccacf0ecceceef0406305e019961d9d99d9dde0010a0780332c3b3bb3b33bbe824c0c00665678776767767e04e81100ccb0eceececeed00090028019959e1dd9d9dde000f00880332c3b3bb3b3bbc001a01800665678866767778003402c00ccb0ed0cceceef08072044019959e21d9d99ddf01300700332c3b43b3b33bc201581b00665678876767678404e00800ccb0ed0ecececef808e03c019959e21d9d9dd9f01600200332c3b43b3b3bb4002800800665677876767778002803800ccaeed0ececeef00090030019961d61d9d9dde001000840332c432bb3b3bbc002000e80665886676766778003f02200ccb10ccecececf0008403e019962199d9d9dda001000880332c4333b3b3bbc002240d0066578667676777) <|
  .cons (nat_lit 14) (nat_lit 56) (nat_lit 2) (nat_lit 13) (nat_lit 0x7804801991da1dd9d9dde600a00664867776767777005001991da21d9d9dddc014006648678767677768058019921d9dd9d9dddc014006646788767677760060019921da1d9d9dde001100664886676767778003c01992219d99d9dddf01000664886776766778403c01992219dd9d9d9e101000664886776767768803801991e19dd9d9dde00140066488687676767) <| .nil

/-- The labels of the group 6. -/
def g6 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003f81f00ccd10eecceccecff08383c01999e1dd99d99da001000900333443bb33b33bc0020c0f00666787766766778004301c00ccd10eeccececd0007d04401999e1dd99d9d9a001000600333443bb33b3b3c001f81100666887766767757f04401c00cccf0eecceceeb0008003c0199a21dd99d9dd9f810009803333c3bb33b3bb4002201000666787766767778003f82100ccd10eeececccb0008203a0199a21ddd9d999a001000780333443bbb3b333c002001080666887856765778004001e00ccd10f0aceccef0407a04001999e1e159d99de0011006803333c3c2b3b3bbc001fc1080666887866765678003f02000ccd10f0ccecaef0207904601999e1e199d95de001060780333443c333b32bc001fc1080666887866766668004202400ccd10f0ccecccf0007904801999e1e199d999e001000880333443c333b33b4001e41280666787866766768004001c00ccd10f0cceccef0006a06401999e1e199d99de0010c0700333443c333b3abc001f41100666787866767578003c02600ccd10f0ccececcfe08d03201999e1e199d9d9a001000700333443c333b3b3c001c81500666787866767678004101e00ccd10f0cceceeb0207804801999e1e199d9dd6001000900333443c333b3bb4001f81000666787866767768004101e00ccd10f0ececacd000880340199a21e1d9d959e000f40900333443c3b3b32b4001e81200666887876766578004101e00ccd10f0ececccb000780480199a21e1d9d999a0411206403333c3c3b3b333400278050066678787676667) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x7805401300ccceef0cceceed0008803c01999dde199d9dde040e609c033343bc3b3b2b3c0020c0f00666877876766577406600200cccef10ececccd020890320199a1de1d9d999a0013c02803333bc43b3b333c002380a00666877876766678203502c00ccceef0ececccf0008003f0199a21d599d9dda0010007c0333443ab33b3bbc001fe1040666887576767758004002080ccd10ecaceccef000800420199a21d959d9dde0010007e03333c3b2b3b3bbc002001040666887666766768003f82300ccd10eccceccef000808400199a21d999d9d9a001060780333443b333b3b3c001fc0f80666887666767768083ec2100cccf0eccceceed0008003c0199a21d999d9dde000f209403333c3b333b3bbc002040f80666887676766758004081f00ccd10ecececced0008003c0199a21d9d9d99de000ff0800333443b3b3b3b2c001f41180666887676767668004002200ccd10ececececf000810420199a21d9d9d9dd5fe10507e03333c3b3b3b3bac002001100666887676767768004581700cccf0ecececeed0008003c01999e1d9d9d9dde0010107c0333443bab3b2bbc001fa1080666887756766678004081f00ccd10eeaceccef0007f84201999e1dd59d99de000fa0880333443bab3b3b3c002060f80666787756767678004081f00ccd10eeaceceed0107c04401999e1dd59d9dda001000880333443bab3b3bbc0020c0e80666787756767778003f82100ccd10eeccecaed0008103c0199a21dd99d95de001050780333443bb33b3334001f4110066688776676667) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004001f00ccd0eececececefd08a83701999de19d9d9dd600106078033343bb3b3b3bac0022c0c00666778676767768004181b00ccd0eecececeed0307684701999ddd9d9d9dda0010007803333bc33b3b3bbc002000f00666877676767778003e02300ccceeecececeeefd08a83701999de1d59d99ddfe10e070033343bbab3b33bc0021c0d80666778756767778004381b00ccd0eeeaceceef0307284d01999dddd59d9dde020f9088033343bbb33b2bbc002021000666877766766678183ac2480cccef0eccecced0207504c0199a1ddd99d99da0010607803333bc3b33b33bc001fc1000666877766766778183b42380ccceeeecceccef0406406001999de1d99d9dda080c80c0033343bbb33b3bb3e826c0980666777766767768003c02800cccef0ecceceef000780500199a1ddd99d9dde0012005803333bbbb33b3bbc001fe1000666877776766668004102000ccd0eeeececccefc08e03401999de2159d99ddf811c068033343bc2b3b33bc002200d00666778856767778004401a00ccd0ef0aceceef0806405801999dde159d9dddf412206803333bc4333b2bbc0021c0d80666877866765778602d02f00cccef10ccecccefe07e0460199a1de199d999e0c0de09803333bc4333b33b3f023c0c80666877866766768003d02400cccef10cceccef000820340199a1de199d99ddf810c07c03333bbc333b33bc001a81800666778866767678003503000ccd0ef0ccececefc09602801999dde199d9d9e0010c07003333bc4333b3bb4002180e0066687786676776) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003e02100ccaf0eccceceef000800420199621d9d9d99da001040840332c43b3b3b3b34001f81100665887676767758004481900ccaf0ecececeed000800420199621dd59d99de001000880332c43bab3b3bbc002000f80665787756767778004101c00ccb10eeccecaef0007904c0199621dd99d999e001000840332c43bb33b33b4002001300665887766766778004401c00ccaf0eecceccef0008303c0199621dd99d9d5e001020800332c43bb33b3b34002000f00665887766767677f04481c00ccaf0eeccececf000800340199621dd99d9dda080da0b00332bc3bb33b3bb4001e01100665787766767778004281a00ccb10eeececccd000800480199621e199d95de001000780332c43c333b333c002000e00665887866766768004001800ccb10f0cceccef0806405801995e1e199d99de001000600332c43c333b3b3be02300f00665787866767678004002800ccb10f0cceceecf809402801995e1e199d9dda001600200332bc3c333b3bbc001f81100665887876765678004401a00ccb10f0ececcaf0007c0500199621e1d9d999a001000900332c43c3b3b333ba03080400665787876766678004002080ccd0eeacceceef0007f8410199a1dd5d9d9dd9fe107076033343bb333b33bc001fe1000666877666767678183ac2480cccef0ccceceed0007d0440199a1dd999d9dda000f209403333bc3333b3bbc001f41180666877666767777e844c1c80ccceeeccceceef0107d8410199a1dd9d9d99da000f8090033343bb3b3b33bc00202100066687767676766) <|
  .cons (nat_lit 47) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x10007804801991de19d9d9dde00140038033243bb3b3b3bbc001e01200664778766767778004801c00cc90eeecceceef000800440199221d9d9d99de001000780332443b3b3b3b3c002000e00664887676767768003c02400cc8f0ecececeef000800480199221dd99d99de001000780332443bb33b3b3c002000f00664887766767768003c02200cc8f0eecceceef000780500199221ddd9d999e001000700332443c3b3b333c002100e80665877576767778003e02200ccaef0ccceceef0008803e019961dd999d9dde000f209c0332c3bb3b3b33bc002040f00665877676767678003d82400ccaef0cececeed00072050019961dd9d9d9dda001000780332c3bb3b3b3bbbe82780880665778766766777e04a81000ccb0eeecceccef0007904a01995de1d99d9d9e040dc0a80332c3bbb33b3b3c181ac1480665778766767768003d02400ccb0eeecceceed00088040019961ddd99d9dde000f00940332bbbbb33b3bbc001fc1100665877776766677c04a01800ccaef10ccecceef8094038019961de199d99de100c80b00332bbc4333b3b3c201901600665877866767678403202c00ccaef10cceceed08064058019961de199d9dda000e00a00332bbc4333b3bbc001c01400665877866767778803c02000ccaeef0cceceef0806605401995de21d9d999e100dc0980332c3bc3b3b333c002000f80665887576767768004002200ccb10eccceccef0008003e0199621d999d9d9e001000780332c43b333b3bb4002000f0066588766676777) <| .nil

/-- The labels of the group 7. -/
def g7 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8403202c00ccceef0ececced0007004801999dde1d9d99de0013c02803333bc43b3b3b34002780500666877876767668203502c00ccceef0ecececd0008003001999de21d9d9d9e00100060033343bc3b3b3b3c001c01600666777876767678003902a00cccef10ececeeb000720540199a1de1d9d9dd6100e808403333bbc3b3b3bac001c01200666777876767768003f82100ccd10eeececaed000800440199a21ddd9d95de020fa08403333c3bbb3b33ac002000e00666887776766768103982900cccf0eeececced0007c04801999e1ddd9d99de0010207c0333443bbb3b3ab4001f011806668877767676580040c1f00cccf0eeecececb0008004c0199a21ddd9d9d9a040f009403333c3bbb3b3b34001f01200666787776767678004081f00ccd10eeececee90107c04401999e1ddd9d9dd2001000880333443bbb3b3bac0821c0b80666787776767758003e01c00cccf0eeececeed0007e0440199a21e1d9d91de001040780333443c3b3b2bb4081e01200666787876765768004001800ccd10f0ececaef0007205401999e1e1d9d95de001040780333443c3b3b33ac002001800666887876766768004e00600cccf0f0ececced0007a0480199a21e1d9d9d5a0010607803333c3c3b3b3ab4002001400666887876767578004401a00ccd10f0ecececb0207304e01999e1e1d9d9d960011c05003333c3c3b3b3b34002000c00666787876767678003f02200ccd10f0ececee8fe08803801999e1e1d9d9dd2001000600333443c3b3b3bac001c8180066678787676775) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8004002800ccb10eeececeeafc09302a01995e1ddd9d9dd6001000700332c43bbb3b3bb4002200f00665787776767768004001800ccb10f0ececaef0407204c01995e1e1d9d95de001000c00332c43c3b3b33b4202000a00665787876766768004801c00ccaf0f0ececcef0007a0480199621e1d9d9d1e001100680332c43c3b3b3ab4002001200665887876767578204201a00ccaf0f0ececeaf0007e0440199621e1d9d9d96001000900332c43c3b3b3b34201b81300665787876767668004001c00ccaf0f0ecececf000800300199621e1d9d9dd6080ec0a80332bc3c3b3b3bac001401a00665787876767767f84181f00ccd0eeeececaed000830380199a1dddd9d95ddfe108078033343bbbb3b33ac081c81400666778776766768103b82800ccd0eeeececcecfd08983901999ddddd9d99da000f809003333bc3bb3b33bc001d01500666877776766777e04701b00ccceeeeececcef0007f0420199a1dddd9d9d5e040f208c03333bc3bb3b3b33e82480c80666877776767668003e02400cccef0eecececf0008403c0199a1dddd9d9d9df812405803333bbbbb3b3b3be82600a80666778776767758104001e00ccd0eeeececeeb0307284d01999ddddd9d9dd60011806003333bc3bb3b3bb4002100f00666877776767768202f03400ccceeeeececeecfe0880380199a1de1d9d91de000e40a803333bc43b3b2bbc001c81800666877876765778403a02100ccceef0ececaef020780480199a1de1d9d99d60013803003333bc43b3b33b400270030066687787676676) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 13) (nat_lit 0x8003802800cc8f0f0ecececf000800480199221e1d9d9dd60010006003323c3c3b3b3bb40020c0e00665877776765778303582900ccaef0eececced04071052019961dddd9d99da000f00980332bbc3bb3b33bc001e01200665877776766778004381b00ccaef0eecececcfe09202c019961dddd9d9d9a000f00980332bbc3bb3b3b3c001e01100665877776767677d04a81700ccaef0eececeeb00086038019961dddd9d9dd6001000780332bbc3bb3b3bb4001a01400665877776767768004401b00ccaeeeeececeed000a801c01995ddddd9d9ddde81440500332bbc43b3b2bbc101d81500665877876765778403202c00ccaef10ececced08080028019961de1d9d99da001200600332bbc43b3b33bc001401a00665877876766778002803c00ccaeef0ececceef40b001401995de21d9d9d5e081080680332c3bc3b3b3abc201981500665778876767667406100800ccb0ef0ecececd00080038019961de1d9d9d9de01700100332bbbc3b3b3b3bd02880a00665778876767758203902600ccb0ef0ececeeb0009003001995de21d9d9dda001200700332c3bc3b3b3bb4001401e00665777876767768003f02200ccb10eeececaed0008203c0199621ddd9d99d6001000600332c43bbb3b33b4001cc1500665787776766768004002400ccb10eeececcef0007804c01995e1ddd9d99de000fa0880332c43bbb3b3ab4001fc1000665887776767658004002200ccb10eeecececd0207704801995e1ddd9d9d9a001000700332c43bbb3b3b3c001e0130066578777676767) <|
  .cons (nat_lit 34) (nat_lit 56) (nat_lit 2) (nat_lit 15) (nat_lit 0x7c01100198dde1dd9d9dde3003400663877776767778001080198e21ddd9d99de0003e00663887776767678000f80198e21ddd9d9dd9f004400663787776767778480e801991de1dd9d99ddf204400664877776766777d811001991de1dd9d9d9dee04500664877776767677d811001991de1dd9d9dd9e604700664877776767767c011001991de21d9d99de0003c006648778767667778013001991de21d9d9d9df004400664877876767677c011001991de21d9d9dd9e004c0066487787676776a0008001991dde1d9d9dde0203e00664887776765778001040199221ddd9d99da0004200664887776766778480e801991e1ddd9d99de0603e00664887776767578101040199221ddd9d9d9a0003e00664887776767677d811001991e1ddd9d9d9dfe04100664887776767758000f80199221ddd9d9dda0603f00664787776767768001080199221e1d9d95de0003c006648878767667678013001991e1e1d9d99de0003e0066488787676766) <| .nil

/-- All labels, one list for each group. -/
def lists : Tabs :=
  .cons g5 <| .cons g6 <| .cons g7 <| .nil

/-- How the labels are read. -/
def rd : Read := .mk (nat_lit 28816552768268151) (nat_lit 72041036939001855) (nat_lit 8) (nat_lit 8) (nat_lit 192) (nat_lit 10) (nat_lit 8) (nat_lit 1152) (nat_lit 79)

/-- The labels and the sizes of the coefficients are in their bounds. -/
theorem fits_ok : checkFits rd (nat_lit 5510443040768) (nat_lit 28825383221028727) (nat_lit 3) (nat_lit 140737488355328) lists = true := by
  decide +kernel

/-- **The trace is the sum of the lists.** -/
theorem check_ok : placeCheck (nat_lit 4609) (nat_lit 3072) (nat_lit 2) rd steps basis k1 k3 pv lineV Start.start lists = true := by
  decide +kernel

/-- **The lists are those of the trace `7`**, for every dimension. -/
theorem pass : PlacePass 7 (TraceModel.tabs lists) :=
  placePass_of_checks (N := 4609) (by norm_num) (by decide) rfl rfl (by decide +kernel)
    (by decide +kernel) le_rfl args_ok Start.start_ok fits_ok check_ok

end QED.FourLoop.LoopC.Traces.Place7

end

end
