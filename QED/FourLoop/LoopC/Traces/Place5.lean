/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopCheck
public import QED.FourLoop.LoopC.Traces.Start

/-!
# Traces of group IV(c): the trace 5

The labels of the trace `5`, cut into groups, and the check of the trace by the kernel, with all 150
words of the closed loop.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel

namespace QED.FourLoop.LoopC.Traces.Place5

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
    5 basis k1 k3 pv lineV = true := by
  decide +kernel

/-- The steps. -/
def steps : Steps :=
  .site (nat_lit 4) <| .site (nat_lit 3) <| .prop (nat_lit 0) <| .site (nat_lit 0) <| .prop (nat_lit 1) <| .site (nat_lit 1) <| .prop (nat_lit 2) <| .site (nat_lit 2) <| .prop (nat_lit 0) <| .done

/-- The labels of the group 5. -/
def g5 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x8007e0840666885766767678306b0a40666687766767768007c0780666886766767768008d06c0666786766767768008007806668857667677680090058066668776676777830650b4066658776676777800700a80666786766767777d09f03c0666686766767778007c0900666785766767778007f084066688677676567800840800666886776765777e08f06406667867767657780080084066688577676577800830780666886776766578007a0900666886776766668007c070066688677676667870460ec0666786776766678008207c0666885776766677f07b094066668777676676800780800666886776766767c0900780666786776766768008007806668857767667680078098066668777676677800780b00666786776766777d09b04c066668677676677840600b8066678577676677800830780666886776767568007f084066688677676765800780940666687776767668007c0700666886776767667b0960680666786776767668008207c06668857767676680078098066668777676767800800a006668867767676780088070066678677676767800800900666885776767677f08f060066668777676775800840800666886776767758206d09c06667867767677580080084066688577676775800780980666687776767767d09b04c06665877767677680098030066678677676776830610c40666686776767768008407006667857767677680088068066658777676777800700a8066668677676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x8008806806665787767677780080088066667777676777800900500666776776767778008007806668865767677680080088066688657676777820720980666786576767778008008406668855767677780080088066688666676677800800880666886666767767e08e0680666687666767778008007006668866667677780078090066678666676777800800780666885666767778008107c066688667676667800800880666886676766768007c0780666886676766778007f084066678667676677800800780666885676766778007d0880666886676767578008307806668866767676680084080066688667676767790ba0140666786676767678007e08406668856767676780080078066688667676775870550c4066668767676776800840880666886676767768605b0bc0666786676767768008008806668856767677680080078066678667676777830650b40666686676767777c0a0048066678567676777800800780666886756766777e08607c066668775676777800800880666886756767777e086078066678675676777800800840666885756767778008007806668867667657780083078066688676676667800800880666886766766767c0a2040066668776676677800840880666886766766777e09d03c066678676676677800800880666885766766778007d0880666886766767578008107c0666886766767668008806c066668776676767800840800666886766767678506a098066678676676767) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x80080088066676777676777800700a80666866776767777e0860780666876576767777e08e068066667866676777800780900666876666767778008d06c0666876676766778506a0980666876676767677b09b05c0666678676767767e09d03c06668766767677682078088066667767676777800700a80666876676767778405c0c00666776676767778007c09006668756767677782072098066667875676777820720980666876756767777e09205c0666678766766778605b0bc0666876766766777a0a6044066667876676767790ba014066687676676767870530c80666678766767768007f084066687676676776800780900666678766767778505d0bc0666578766767777b0a703c066667776676777800800780666876766767778405c0c00666776766767777c0a00480666875766767778206d09c0666876776765777b096068066687677676667890450e00666678776766767c090078066687677676676800780980666678776766777e088078066667777676677800980300666876776766777c0a4040066677677676677800840700666875776766778605a0bc066667877676766870460ec0666876776767668007809806666787767676780088070066687677676767770bb0200666678776767757e08f064066687677676775800900580666678776767767b0a3044066657877676776850590c4066667777676776800780b00666876776767767c0a4040066677677676776840600b8066687577676776) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x7c098070066578677676776800700a0066568677676777800900600665785776767778505d0bc066675867676777830650b40666857676767777b0a30440666758776766777d09b04c0666857776766778008806806667587767677780088068066685777676777820720980666768576767777e08607c0666867576767777e08e0680666768666767777e08e068066686766676777870530c80666768676766778306b0a40666867676766777a0a60440666768676767678008806c0666867676767677e09205c0666768676767767c0a2040066686767676776800780900666768676767777b0a3044066666867676777800900580666867676767777b0a703c0666767676767777d09f03c0666866676767777b09b05c066676876676677870550c40666867766766777b0a304406666687667677782078088066676776676777830650b4066686676676777770bb0200666768776765777f08f0600666867776765778605a0bc06667687767666780078094066686777676667890450e00666768776766767f07b094066686777676676800900580666768776766778505d0bc06666687767667780078098066686777676677850590c4066676777676677830610c40666866776766778007809806667687767676780078098066686777676767800780980666768776767768505d0bc066666877676776800780980666867776767767e0880780666767776767767d09b04c066686677676776800700b0066666877676777) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x800700a0066586767676777780b8020066576876676777780b80200665867766767777c08e0780665768776766777c0a6038066586777676677840560d8066576877676767840560d80665867776767678407208806657687767677684072088066586777676776800700a0066566877676777800a0040066576777676777800700a0066586677676777780b8020066567867676777800680b0066587667676777800680c0066567876676777800680b0066587676676777840720880665678776766777c098070066587677676677840560d80665678776767678409c0200665876776767677c08e0780665678776767767c0b0020066587677676776800a0040066567777676777800500e006657767767677780090060066587577676777800800900665886676766778008008806658866767676780080070066588667676776780b8020066568767676777800680b0066578667676777800800700665886766766778008008806658867667676780080090066588676676776800700a0066568776676777800680b00665786766767778008007006658867767657780088060066588677676667800800a0066588677676676840720880665687776766777c0b0020066578677676677800700a806658867767675780088060066588677676766840560d8066568777676767800800a00665886776767678409c02006657867767676780078090066588577676767800800700665886776767757c0a6038066568777676776) <|
  .cons (nat_lit 8) (nat_lit 56) (nat_lit 2) (nat_lit 12) (nat_lit 0x700a0066476877676777700a0066486777676777700a0066467877676777600c0066487677676777800a0066488677676767700a0066468777676777600c0066478677676777680c0066576867676777) <| .nil

/-- The labels of the group 6. -/
def g6 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x800800880666887676766767e08f064066678767676676800800900666887676766778008607006667876767667780083078066688767676756800860700666887676767578007f084066688767676765800840900666887676767667f07e08c066678767676766800800700666887676767678006a0c00666787676767678007e0800666887676767758008706c066678767676775800800700666887676767768008206806667876767677680080084066688775676577800800780666887756766778207a080066678775676677800880680666787756767778007f0840666887766765678007e0800666887766765778107908c066678776676577800830780666887766766578007f08406668877667666680084090066688776676667800790900666787766766678008008806668877667667680079094066678776676676800800700666887766766778006a0c8066678776676677800860700666887766767578007d088066678776676757800780980666887766767667f08d06406667877667676680080070066688776676767800720a80666787766767678008207806668877667677581078090066678776676775800800900666887766767768007e08006667877667677680082078066688777676566800880680666887776765678007a0900666887776766568007a0900666887776766578008207806668877767666580078090066688777676666810890640666787776766668009e028066678777676667) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x7d0910680666778676767758107908c0666877676767758007a0900666778676767768006a0c80666877676767767e08607c066677767676776800880780666777676767777e08e0680666778756766777e08e0680666877756766778008806806667787567677780088068066687775676777840640b00666777756767777d0910680666778766765778008706c0666877766765778605a0bc0666778766766677f07e08c0666877766766678306f0980666778766766767e08f0640666877766766768007a090066677876676677800820680666877766766777e08607c0666777766766778006a0c00666778766767678006a0c00666877766767677e0960500666777766767678008607006667787667677680086070066687776676776780a804c066677776676776800880780666777766767778107309c06668777767656780083078066687777676657740cc008066677877676666810890640666877776766668009e0280666778776766678008e0500666877776766678206a0b006667777767666780080084066688757676775800800780666887576767767e08e0680666787576767768008806806667875767677780080078066688766676676800800880666887666766778207209806667876667667780080060066688766676767800800880666887666767767e08608006667876667677680080090066678766676777800820780666887676765778007f08406668876767666680078098066688767676667) <|
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x840640b00665787676766778008007806658876767676680080060066588767676767840640b006657876767676780080090066588767676775800800600665887676767767c094070066578767676776800700a006657876767677780080090066588776676577800800780665887766766678008007006658877667667680080060066588776676677840640b0066578776676677800800600665887766767677c08c078066578776676767800800a00665887766767767c094050066578776676776800b00200665787766767778007e088066588777676567800880680665887776766578007c0a006658877767666680080090066588777676667740c20200665787776766677e08e0680666778576767768207a0800666877576767768008806806667785767677780088068066687757676777840640b0066677757676777820720980666778666766777e0860800666877666766778207209806667786667677682072098066687766676776800700b00666778666767778008009006668776667677780090058066677766676777810780900666877676765777f08d0640666877676766678306f09806667786767667680079094066687767676676800860700666778676766778007e080066687767676677780a804c0666777676766778007d0880666877676767578605a0bc066677867676766800790900666877676767668006a0c0066677867676767800720a80666877676767677e096050066677767676767) <|
  .cons (nat_lit 23) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x80080070066488777676667840640b00665778676766777c094050066587767676677840640b00665778676767677c08c0780665877676767677c094060066577867676776840640b0066587767676776800700a0066577867676777800b0020066587767676777880780800665777676767777c0940600665778766766777c094070066587776676677840640b0066577876676767840640b0066587776676767840640b0066577876676776840640b0066587776676776800700a0066577876676777800700a006658777667677788078080066577776676777840660a80665778776766678406e09806658777767666780080070066588767676676800800a0066588767676677) <| .nil

/-- The labels of the group 7. -/
def g7 : Tab :=
  .cons (nat_lit 48) (nat_lit 56) (nat_lit 3) (nat_lit 12) (nat_lit 0x8008806806658877767675680080090066588777676757820840680665787776767578007e088066588777676765800800900665887776767668406e0980665787776767668008007006657877767676780080060066588777676775820760a8066578777676775800500d00665787776767767f088070066687777676477800720a8066677877676577800720c006668777767657784074084066677777676577810780900666877776766758009c0300666778776766768009c018066687777676676840640b0066677777676676800700900666777776766778009e0280666778776767668009e0280666877776767668206a0b00666777776767668008006006667787767676780080060066687777676767800700b0066677777676767800720a8066677877676775800720a806668777767677584074084066677777676775800700900666777776767768007e088066688777676477800820780666887776765768107809006667877767657680080060066688777676577800720a806667877767657780082078066688777676675800800c00666887776766768009c0180666787776766768007a09006668877767675680083078066678777676756800800a0066688777676757800880680666887776767658107309c0666787776767658008e050066678777676766800800600666787776767678007e0880666887776767747f08807006667877767677480080060066688777676775800720c0066678777676775) <|
  .cons (nat_lit 38) (nat_lit 56) (nat_lit 3) (nat_lit 14) (nat_lit 0x8001f008801991de1dd9d99de0008001e00664877776766778001e009801991de1dd9d9d9e0007c02200664877776767678001f008801991de1dd9d9dda00078026006648777767677680028004001991ddddd9d9dde0008002100664887776765778002000780199221ddd9d99da00078026006647877767667780020007c0199221ddd9d9d9a0007c02200664787776767678002000840199221ddd9d9dd60008001e00664787776767767e822207401995de1dd9d95de0207d82280665877776765778101e408c01995de1dd9d99da0408001d006658777767667680021007801995de1dd9d99de0007402500665877776766778001d009c01995ddddd9d99ddfa08c01a806657787767675780820407a019961dddd9d9d5e0407982280665778776767667d0242068019961dddd9d9d9a0008001f00665877776767677e023806401995ddddd9d9d9dfa08881d00665778776767758081f2086019961dddd9d9dd60008401e006657787767677680021007c019961dddd9d9dda0007402700665777776767768002000780199621ddd9d95de0207c82180665787776765778002000900199621ddd9d99da0408001d006657877767667680021007c01995e1ddd9d99de0007e8210066588777676747) <| .nil

/-- All labels, one list for each group. -/
def lists : Tabs :=
  .cons g5 <| .cons g6 <| .cons g7 <| .nil

/-- How the labels are read. -/
def rd : Read := .mk (nat_lit 28816552499832695) (nat_lit 72041036939001855) (nat_lit 8) (nat_lit 8) (nat_lit 192) (nat_lit 10) (nat_lit 8) (nat_lit 1152) (nat_lit 78)

/-- The labels and the sizes of the coefficients are in their bounds. -/
theorem fits_ok : checkFits rd (nat_lit 5510443040768) (nat_lit 28825382952593271) (nat_lit 3) (nat_lit 140737488355328) lists = true := by
  decide +kernel

/-- **The trace is the sum of the lists.** -/
theorem check_ok : placeCheck (nat_lit 4609) (nat_lit 3072) (nat_lit 2) rd steps basis k1 k3 pv lineV Start.start lists = true := by
  decide +kernel

/-- **The lists are those of the trace `5`**, for every dimension. -/
theorem pass : PlacePass 5 (TraceModel.tabs lists) :=
  placePass_of_checks (N := 4609) (by norm_num) (by decide) rfl rfl (by decide +kernel)
    (by decide +kernel) le_rfl args_ok Start.start_ok fits_ok check_ok

end QED.FourLoop.LoopC.Traces.Place5

end

end
