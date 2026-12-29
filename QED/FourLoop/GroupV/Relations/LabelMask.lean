/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.Term

/-!
# The mask of the label

A term of a packed row has 192 bits: 16 bits for the coefficient, `labelBits` bits for the label
(14 bytes for the exponents and 5 bits for the host), the number of the place, and the sign in bit
190. The table functions read the label and the sign of up to twelve terms at once with one mask.
`labelMask% n` writes this mask as a numeral when Lean reads the source, so the kernel sees the same
functions as with the numeral written out.
-/

@[expose] public meta section

namespace QED.FourLoop.GroupV.Relations

/-- The number of bits of a label in a packed term. -/
def labelBits : Nat := 117

/-- `labelMask% n` is the numeral with the bits of the label and of the sign in each of `n` terms of
192 bits. -/
elab "labelMask% " n:num : term => do
  let one := (2 ^ labelBits - 1) * 2 ^ 16 + 2 ^ 190
  return .lit (.natVal ((List.range n.getNat).foldl (fun m i => m + one * 2 ^ (192 * i)) 0))

end QED.FourLoop.GroupV.Relations
