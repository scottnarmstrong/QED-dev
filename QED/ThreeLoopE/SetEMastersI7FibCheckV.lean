/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibData

/-!
# Kernel check of the second fibration
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

theorem i7Fib_checkV₁ :
    (i7FibTabV.okInput i7FibInV₁ &&
      MwordSum.equal (i7FibTabV.expand i7FibInV₁) i7FibOutV₁) = true := by
  decide +kernel

theorem i7Fib_checkV₂ :
    (i7FibTabV.okInput i7FibInV₂ &&
      MwordSum.equal (i7FibTabV.expand i7FibInV₂) i7FibOutV₂) = true := by
  decide +kernel

theorem i7Fib_checkV₃ :
    (i7FibTabV.okInput i7FibInV₃ &&
      MwordSum.equal (i7FibTabV.expand i7FibInV₃) i7FibOutV₃) = true := by
  decide +kernel

theorem i7Fib_tabV_ok : i7FibTabV.ok = true := by decide +kernel

end QED.ThreeLoopE
