/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextTableFunctions

/-!
# Steps for the places of a label, 2816 bits, part 8

The functions `fP6` to `fin` written out for the kernel, each with its proof. The file is written by a
program.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.Relations.Next

noncomputable section

/-- Certifies the positive multiplier step for the group of 6 rows. -/
kthm okfP6 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (x : VP T) := okp x (nat_lit 6)
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ H)))))))
/-- Updates the run with the positive multiplier for a group of 6 rows. -/
kdef fP6 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (x : VP T) : VP T := VP.mk
  (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535))
  h3.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 65535)) h4.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q
  (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) x.b)))))) (Nat.add
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 6)))) =: okfP6 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 x
/-- Certifies the negative multiplier step for the group of 6 rows. -/
kthm okfN6 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (x : VL T) := okn x (nat_lit 6)
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ H)))))))
/-- Updates the run with the negative multiplier for a group of 6 rows. -/
kdef fN6 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (x : VL T) : VL T := VL.mk
  (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) x.b (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535))
  h2.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 65535)) h3.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q
  (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) x.a))))))
  (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 6)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 6)))) =: okfN6 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 x
/-- Certifies the positive multiplier step for the group of 7 rows. -/
kthm okfP7 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (x : VP
  T) := okp x (nat_lit 7) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ H))))))))
/-- Updates the run with the positive multiplier for a group of 7 rows. -/
kdef fP7 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (x : VP T) : VP T := VP.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))
  (Nat.shiftLeft (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535))
  h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q
  (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535))
  h7.v) x.b))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 7)))) =: okfP7 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 h7 t7 x
/-- Certifies the negative multiplier step for the group of 7 rows. -/
kthm okfN7 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (x : VL
  T) := okn x (nat_lit 7) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ H))))))))
/-- Updates the run with the negative multiplier for a group of 7 rows. -/
kdef fN7 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (x : VL T) : VL T := VL.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))
  (Nat.shiftLeft (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  x.b (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535))
  h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q
  (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535))
  h7.v) x.a))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 7)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 7)))) =: okfN7 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 h7 t7 x
/-- Certifies the positive multiplier step for the group of 8 rows. -/
kthm okfP8 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (x : VP T) := okp x (nat_lit 8) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ H)))))))))
/-- Updates the run with the positive multiplier for a group of 8 rows. -/
kdef fP8 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (x : VP T) : VP T := VP.mk (T := T) (Nat.add
  (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q
  (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535))
  h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q
  (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) x.b)))))))) (Nat.add
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 8)))) =: okfP8 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 h7 t7 h8 t8 x
/-- Certifies the negative multiplier step for the group of 8 rows. -/
kthm okfN8 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (x : VL T) := okn x (nat_lit 8) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ H)))))))))
/-- Updates the run with the negative multiplier for a group of 8 rows. -/
kdef fN8 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (x : VL T) : VL T := VL.mk (T := T) (Nat.add
  (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q
  (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535))
  h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q
  (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) x.a)))))))) (Nat.add
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 8)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 8)))) =: okfN8 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 h7 t7 h8 t8 x
/-- Certifies the positive multiplier step for the group of 9 rows. -/
kthm okfP9 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (x : VP T) := okp x (nat_lit 9) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ H))))))))))
/-- Updates the run with the positive multiplier for a group of 9 rows. -/
kdef fP9 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (x : VP T) : VP T := VP.mk (T := T)
  (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535))
  h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q
  (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) x.b)))))))))
  (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 9)))) =: okfP9 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 h7 t7 h8 t8 h9 t9 x
/-- Certifies the negative multiplier step for the group of 9 rows. -/
kthm okfN9 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (x : VL T) := okn x (nat_lit 9) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ H))))))))))
/-- Updates the run with the negative multiplier for a group of 9 rows. -/
kdef fN9 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (x : VL T) : VL T := VL.mk (T := T)
  (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535))
  h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q
  (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) x.a)))))))))
  (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 9)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 9)))) =: okfN9 T h1 t1 h2 t2 h3 t3 h4 t4 h5 t5
  h6 t6 h7 t7 h8 t8 h9 t9 x
/-- Certifies the positive multiplier step for the group of 10 rows. -/
kthm okfP10 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (x : VP T) := okp x (nat_lit
  10) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ H)))))))))))
/-- Updates the run with the positive multiplier for a group of 10 rows. -/
kdef fP10 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (x : VP T)
  : VP T := VP.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535))
  h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q
  (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v)
  x.b)))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 10)))) =: okfP10 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 x
/-- Certifies the negative multiplier step for the group of 10 rows. -/
kthm okfN10 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (x : VL T) := okn x (nat_lit
  10) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ H)))))))))))
/-- Updates the run with the negative multiplier for a group of 10 rows. -/
kdef fN10 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (x : VL T)
  : VL T := VL.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535))
  h4.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 65535)) h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q
  (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535))
  h10.v) x.a)))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 10)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 10)))) =: okfN10 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 x
/-- Certifies the positive multiplier step for the group of 11 rows. -/
kthm okfP11 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (x :
  VP T) := okp x (nat_lit 11) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ (pc h11 t11 _
  _ _ H))))))))))))
/-- Updates the run with the positive multiplier for a group of 11 rows. -/
kdef fP11 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (x : VP T) : VP T := VP.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))
  (Nat.shiftLeft (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535))
  h4.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 65535)) h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q
  (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535))
  h10.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 65535)) h11.v) x.b))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 11)))) =: okfP11 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 x
/-- Certifies the negative multiplier step for the group of 11 rows. -/
kthm okfN11 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (x :
  VL T) := okn x (nat_lit 11) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ (nc h11 t11 _ _ _ _ _ H))))))))))))
/-- Updates the run with the negative multiplier for a group of 11 rows. -/
kdef fN11 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (x : VL T) : VL T := VL.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))
  (Nat.shiftLeft (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535))
  h4.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 65535)) h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q
  (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535))
  h10.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 65535)) h11.v) x.a))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 11)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 11)))) =: okfN11 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 x
/-- Certifies the positive multiplier step for the group of 12 rows. -/
kthm okfP12 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (x : VP T) := okp x (nat_lit 12) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ (pc h11 t11 _
  _ _ (pc h12 t12 _ _ _ H)))))))))))))
/-- Updates the run with the positive multiplier for a group of 12 rows. -/
kdef fP12 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (x : VP T) : VP T := VP.mk (T := T)
  (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535))
  h3.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 65535)) h4.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q
  (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535))
  h9.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 65535)) h10.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q
  (Nat.mul (nat_lit 192) t11)) (nat_lit 65535)) h11.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit 65535)) h12.v) x.b))))))))))))
  (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 12)))) =: okfP12 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 x
/-- Certifies the negative multiplier step for the group of 12 rows. -/
kthm okfN12 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (x : VL T) := okn x (nat_lit 12) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ (nc h11 t11 _ _ _ _ _ (nc h12 t12 _ _ _ _ _ H)))))))))))))
/-- Updates the run with the negative multiplier for a group of 12 rows. -/
kdef fN12 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (x : VL T) : VL T := VL.mk (T := T)
  (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) x.b (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535))
  h2.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 65535)) h3.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q
  (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535))
  h8.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 65535)) h9.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h10.q
  (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535)) h11.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit 65535)) h12.v)
  x.a)))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 12)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 12)))) =: okfN12 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 x
/-- Certifies the positive multiplier step for the group of 13 rows. -/
kthm okfP13 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (x : VP T) := okp x (nat_lit 13) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ (pc h11 t11 _
  _ _ (pc h12 t12 _ _ _ (pc h13 t13 _ _ _ H))))))))))))))
/-- Updates the run with the positive multiplier for a group of 13 rows. -/
kdef fP13 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (x : VP T) : VP T := VP.mk
  (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535))
  h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q
  (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535))
  h7.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 65535)) h8.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h9.q
  (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535)) h11.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit 65535)) h12.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13)) (nat_lit 65535))
  h13.v) x.b))))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 13)))) =: okfP13 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 x
/-- Certifies the negative multiplier step for the group of 13 rows. -/
kthm okfN13 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (x : VL T) := okn x (nat_lit 13) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ (nc h11 t11 _ _ _ _ _ (nc h12 t12 _ _ _ _ _ (nc h13 t13 _ _ _ _ _
  H))))))))))))))
/-- Updates the run with the negative multiplier for a group of 13 rows. -/
kdef fN13 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (x : VL T) : VL T := VL.mk
  (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  x.b (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535))
  h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h3.q
  (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535))
  h7.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 65535)) h8.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h9.q
  (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535)) h11.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit 65535)) h12.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13)) (nat_lit 65535))
  h13.v) x.a))))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 13)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 13)))) =: okfN13 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 x
/-- Certifies the positive multiplier step for the group of 14 rows. -/
kthm okfP14 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat) (x : VP T) := okp x
  (nat_lit 14) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ (pc h11 t11 _
  _ _ (pc h12 t12 _ _ _ (pc h13 t13 _ _ _ (pc h14 t14 _ _ _ H)))))))))))))))
/-- Updates the run with the positive multiplier for a group of 14 rows. -/
kdef fP14 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat)
  (x : VP T) : VP T := VP.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))
  (Nat.shiftLeft (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q
  (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535))
  h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q
  (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535)) h11.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit 65535))
  h12.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 65535)) h13.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h14.q
  (Nat.mul (nat_lit 192) t14)) (nat_lit 65535)) h14.v) x.b)))))))))))))) (Nat.add
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 14)))) =: okfP14 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 h14 t14 x
/-- Certifies the negative multiplier step for the group of 14 rows. -/
kthm okfN14 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat) (x : VL T) := okn x
  (nat_lit 14) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ (nc h11 t11 _ _ _ _ _ (nc h12 t12 _ _ _ _ _ (nc h13 t13 _ _ _ _ _
  (nc h14 t14 _ _ _ _ _ H)))))))))))))))
/-- Updates the run with the negative multiplier for a group of 14 rows. -/
kdef fN14 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat)
  (x : VL T) : VL T := VL.mk (T := T) (Nat.add (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))
  (Nat.shiftLeft (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h2.q
  (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535)) h5.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit 65535))
  h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h8.q
  (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535)) h11.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit 65535))
  h12.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 65535)) h13.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h14.q
  (Nat.mul (nat_lit 192) t14)) (nat_lit 65535)) h14.v) x.a)))))))))))))) (Nat.add
  (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 14)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 14)))) =: okfN14 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 h14 t14 x
/-- Certifies the positive multiplier step for the group of 15 rows. -/
kthm okfP15 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat) (h15 : Row T) (t15 : Nat)
  (x : VP T) := okp x (nat_lit 15) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ (pc h11 t11 _
  _ _ (pc h12 t12 _ _ _ (pc h13 t13 _ _ _ (pc h14 t14 _ _ _ (pc h15 t15 _ _ _ H))))))))))))))))
/-- Updates the run with the positive multiplier for a group of 15 rows. -/
kdef fP15 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat)
  (h15 : Row T) (t15 : Nat) (x : VP T) : VP T := VP.mk (T := T) (Nat.add
  (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535))
  h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q
  (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535))
  h11.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 65535)) h12.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q
  (Nat.mul (nat_lit 192) t13)) (nat_lit 65535)) h13.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14)) (nat_lit 65535)) h14.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15)) (nat_lit 65535)) h15.v)
  x.b))))))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 15)))) =: okfP15 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 h14 t14 h15 t15 x
/-- Certifies the negative multiplier step for the group of 15 rows. -/
kthm okfN15 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat) (h15 : Row T) (t15 : Nat)
  (x : VL T) := okn x (nat_lit 15) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ (nc h11 t11 _ _ _ _ _ (nc h12 t12 _ _ _ _ _ (nc h13 t13 _ _ _ _ _
  (nc h14 t14 _ _ _ _ _ (nc h15 t15 _ _ _ _ _ H))))))))))))))))
/-- Updates the run with the negative multiplier for a group of 15 rows. -/
kdef fN15 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat)
  (h15 : Row T) (t15 : Nat) (x : VL T) : VL T := VL.mk (T := T) (Nat.add
  (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft (Nat.add
  (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15)) (nat_lit
  0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535))
  h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q
  (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535))
  h11.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 65535)) h12.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q
  (Nat.mul (nat_lit 192) t13)) (nat_lit 65535)) h13.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14)) (nat_lit 65535)) h14.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15)) (nat_lit 65535)) h15.v)
  x.a))))))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 15)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 15)))) =: okfN15 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 h14 t14 h15 t15 x
/-- Certifies the positive multiplier step for the group of 16 rows. -/
kthm okfP16 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat) (h15 : Row T) (t15 : Nat)
  (h16 : Row T) (t16 : Nat) (x : VP T) := okp x (nat_lit 16) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  _ _ rfl (fun _ H => (pc h1 t1 _ _ _ (pc h2 t2 _ _ _ (pc h3 t3 _ _ _ (pc h4 t4 _ _ _ (pc h5 t5 _ _
  _ (pc h6 t6 _ _ _ (pc h7 t7 _ _ _ (pc h8 t8 _ _ _ (pc h9 t9 _ _ _ (pc h10 t10 _ _ _ (pc h11 t11 _
  _ _ (pc h12 t12 _ _ _ (pc h13 t13 _ _ _ (pc h14 t14 _ _ _ (pc h15 t15 _ _ _ (pc h16 t16 _ _ _
  H)))))))))))))))))
/-- Updates the run with the positive multiplier for a group of 16 rows. -/
kdef fP16 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat)
  (h15 : Row T) (t15 : Nat) (h16 : Row T) (t16 : Nat) (x : VP T) : VP T := VP.mk (T := T)
  (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h16.q (Nat.mul (nat_lit 192) t16))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h1.q
  (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535)) h4.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5)) (nat_lit 65535))
  h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h7.q
  (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535)) h10.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11)) (nat_lit 65535))
  h11.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 65535)) h12.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h13.q
  (Nat.mul (nat_lit 192) t13)) (nat_lit 65535)) h13.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14)) (nat_lit 65535)) h14.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15)) (nat_lit 65535)) h15.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h16.q (Nat.mul (nat_lit 192) t16)) (nat_lit 65535)) h16.v)
  x.b)))))))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 16)))) =: okfP16 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 h14 t14 h15 t15 h16 t16 x
/-- Certifies the negative multiplier step for the group of 16 rows. -/
kthm okfN16 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat) (h4 :
  Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat) (h8 :
  Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T) (t11 : Nat) (h12
  : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat) (h15 : Row T) (t15 : Nat)
  (h16 : Row T) (t16 : Nat) (x : VL T) := okn x (nat_lit 16) (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  _ _ rfl rfl (fun _ _ H => (nc h1 t1 _ _ _ _ _ (nc h2 t2 _ _ _ _ _ (nc h3 t3 _ _ _ _ _ (nc h4 t4 _
  _ _ _ _ (nc h5 t5 _ _ _ _ _ (nc h6 t6 _ _ _ _ _ (nc h7 t7 _ _ _ _ _ (nc h8 t8 _ _ _ _ _ (nc h9 t9
  _ _ _ _ _ (nc h10 t10 _ _ _ _ _ (nc h11 t11 _ _ _ _ _ (nc h12 t12 _ _ _ _ _ (nc h13 t13 _ _ _ _ _
  (nc h14 t14 _ _ _ _ _ (nc h15 t15 _ _ _ _ _ (nc h16 t16 _ _ _ _ _ H)))))))))))))))))
/-- Updates the run with the negative multiplier for a group of 16 rows. -/
kdef fN16 (T : Tr) (h1 : Row T) (t1 : Nat) (h2 : Row T) (t2 : Nat) (h3 : Row T) (t3 : Nat)
  (h4 : Row T) (t4 : Nat) (h5 : Row T) (t5 : Nat) (h6 : Row T) (t6 : Nat) (h7 : Row T) (t7 : Nat)
  (h8 : Row T) (t8 : Nat) (h9 : Row T) (t9 : Nat) (h10 : Row T) (t10 : Nat) (h11 : Row T)
  (t11 : Nat) (h12 : Row T) (t12 : Nat) (h13 : Row T) (t13 : Nat) (h14 : Row T) (t14 : Nat)
  (h15 : Row T) (t15 : Nat) (h16 : Row T) (t16 : Nat) (x : VL T) : VL T := VL.mk (T := T)
  (Nat.add (Nat.land (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h6.q (Nat.mul (nat_lit 192) t6))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h12.q (Nat.mul (nat_lit 192) t12))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft
  (Nat.add (Nat.land (Nat.shiftRight h16.q (Nat.mul (nat_lit 192) t16))
  (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.shiftLeft x.s (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) (nat_lit 192)))
  (nat_lit 192))) (nat_lit 192))) (nat_lit 192))) x.b (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h1.q (Nat.mul (nat_lit 192) t1)) (nat_lit 65535)) h1.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h2.q (Nat.mul (nat_lit 192) t2)) (nat_lit 65535)) h2.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h3.q (Nat.mul (nat_lit 192) t3)) (nat_lit 65535)) h3.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h4.q (Nat.mul (nat_lit 192) t4)) (nat_lit 65535))
  h4.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h5.q (Nat.mul (nat_lit 192) t5))
  (nat_lit 65535)) h5.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h6.q
  (Nat.mul (nat_lit 192) t6)) (nat_lit 65535)) h6.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h7.q (Nat.mul (nat_lit 192) t7)) (nat_lit 65535)) h7.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h8.q (Nat.mul (nat_lit 192) t8)) (nat_lit 65535)) h8.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h9.q (Nat.mul (nat_lit 192) t9)) (nat_lit 65535)) h9.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h10.q (Nat.mul (nat_lit 192) t10)) (nat_lit 65535))
  h10.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h11.q (Nat.mul (nat_lit 192) t11))
  (nat_lit 65535)) h11.v) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h12.q
  (Nat.mul (nat_lit 192) t12)) (nat_lit 65535)) h12.v) (Nat.add (Nat.mul (Nat.land
  (Nat.shiftRight h13.q (Nat.mul (nat_lit 192) t13)) (nat_lit 65535)) h13.v) (Nat.add (Nat.mul
  (Nat.land (Nat.shiftRight h14.q (Nat.mul (nat_lit 192) t14)) (nat_lit 65535)) h14.v) (Nat.add
  (Nat.mul (Nat.land (Nat.shiftRight h15.q (Nat.mul (nat_lit 192) t15)) (nat_lit 65535)) h15.v)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight h16.q (Nat.mul (nat_lit 192) t16)) (nat_lit 65535))
  h16.v) x.a)))))))))))))))) (Nat.add (nat_lit
  0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001)
  (Nat.shiftLeft x.o (Nat.mul (nat_lit 192) (nat_lit 16)))) (Nat.add (nat_lit
  0x400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000)
  (Nat.shiftLeft x.k (Nat.mul (nat_lit 192) (nat_lit 16)))) =: okfN16 T h1 t1 h2 t2 h3 t3 h4 t4 h5
  t5 h6 t6 h7 t7 h8 t8 h9 t9 h10 t10 h11 t11 h12 t12 h13 t13 h14 t14 h15 t15 h16 t16 x
/-- Promotes the packed data to the record used for applying a multiplier. -/
def pn (T : Tr) (x : VP T) : VL T := ⟨x.s, x.b, nat_lit 0, x.o, nat_lit 0, okq x⟩
/-- Applies a packed multiplier to the current run. -/
kdef gv (T : Tr) (d : Nat) (x : VL T) (r : Run T) : Run T := Run.mk (T := T)
  (fun F m => (cnd (Nat.beq (Nat.add (Nat.land x.s (Nat.mul x.o (labelMask% 1))) (Nat.land (Nat.sub (Nat.add x.s
  (Nat.mul x.o (nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffff))) (Nat.shiftRight x.s
  (nat_lit 192))) (Nat.mul x.o (nat_lit 0x800000000000000000000000000000000000000000000000))))
  (Nat.add (Nat.mul (Nat.mul x.o (nat_lit 65536)) (Nat.succ (Nat.add F d))) x.k)) (cnd
  (Nat.ble x.o (Nat.pow (nat_lit 2) (nat_lit 786432))) (r.run (Nat.succ (Nat.add F d))
  (Nat.add m (Nat.mod (Nat.add x.b (Nat.sub (Nat.mul (Nat.land x.a (nat_lit 18446744073709551615))
  (nat_lit
  0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))
  x.a)) (nat_lit
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  =: okv d x r
/-- The final run used by the certificate. -/
def fin (T : Tr) : Run T := ⟨frun, okf T⟩

end

end QED.FourLoop.GroupV.Relations.Next
