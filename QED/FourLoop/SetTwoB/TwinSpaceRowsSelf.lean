/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRowsCheck

/-!
# The angular certificate of the self-energy graph

The common denominator is cleared and the kernel compares the integer coefficients.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space

/-- The numerator of the self-energy graph is a combination of the basic averages and
of rotations. -/
theorem certificateS : CertificateS :=
  Rows.certificate (n := 6) (m := ![1, 1, 2, 2, 0, 1, 1]) (by decide +kernel) (by decide +kernel)

end QED.ChainPilot.Twin.Space
end
