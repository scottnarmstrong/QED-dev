/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRowsCheck

/-!
# The angular certificate of the corner graph

The common denominator is cleared and the kernel compares the integer coefficients.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space

/-- The numerator of the corner graph is a combination of the basic averages and of rotations. -/
theorem certificateC : CertificateC :=
  Rows.certificate (n := 12) (m := ![1, 2, 1, 1, 1, 1, 0]) (by decide +kernel) (by decide +kernel)

end QED.ChainPilot.Twin.Space
end
