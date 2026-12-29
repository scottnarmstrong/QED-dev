/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedPrograms
public import QED.FourLoop.LineTrace.PackedInstructionBlocks
public import QED.FourLoop.LineTrace.PackedLayoutPrograms

/-! # The packed test

If the kernel accepts a part of a program, each stored register has the value of the program: sums
of polynomials with integer coefficients at the keys, nothing modulo a number. `insS` is the meaning
of the instructions, `vals` that of a program; neither depends on the hints, on `N`, or on the lists
of letters and digits.

* `packed_test`: programs of steps;
* `packed_layouts`: programs with changes of the layout.

The conditions on the instructions are tested by `okP` or `okL`, once for each program. The first
registers come from other parts by `Holds.at`, or they are tested by `good`. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound

/-- **The packed test.** -/
theorem packed_test {N : ℕ} (hN : N ≤ 2 ^ PackedTest.K) {l : PackedTest.Prog}
    (hl : PackedTest.okP l = true) {e : PackedTest.Env} (he : EnvFrom e)
    {z : PackedTest.End} (H : PackedTest.test N l e z = true) : Holds N (vals insS l (sts e)) z :=
  test_exact block_insS hN (okP_spec hl) he H

/-- **The packed test with changes of the layout.** -/
theorem packed_layouts {N : ℕ} (hN : N ≤ 2 ^ PackedTest.K) {l : PackedTest.LP}
    (hl : PackedTest.okL l = true) {e : PackedTest.Env} (he : EnvFrom e)
    {z : PackedTest.End} (H : PackedTest.testT N l e z = true) : Holds N (valsL insS l (sts e)) z :=
  testL_exact block_insS hN (okL_spec hl) he H

end QED.FourLoop.LineTrace.PackedSound
