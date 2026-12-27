/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRowsCheck

/-!
# The angular certificate of the crossed graph

The common denominator is cleared and the kernel compares the integer coefficients.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space

/-- The numerator of the crossed graph is a combination of the basic averages and of rotations. -/
theorem certificateX : CertificateX :=
  Rows.certificate (n := 24) (m := ![1, 1, 1, 1, 1, 1, 1]) (by decide +kernel) (by decide +kernel)

end QED.ChainPilot.Twin.Space
end
