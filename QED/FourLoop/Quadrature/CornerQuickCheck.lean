/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerLookup
public import QED.FourLoop.Quadrature.CornerA0
public import QED.FourLoop.Quadrature.CornerA1
public import QED.FourLoop.Quadrature.CornerB0
public import QED.FourLoop.Quadrature.CornerB1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational acceptance test with shared logarithmic moments
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def AX : Panels := ⟨a0.poly,a1.poly⟩
def BX : Panels := ⟨b0.poly,b1.poly⟩


theorem ax_fits : AX.fits := by unfold Panels.fits Fits;decide +kernel
theorem bx_fits : BX.fits := by unfold Panels.fits Fits;decide +kernel

theorem numeric :
    -4204822625089622765274703338386680 * scale 159 < 10^34 * Table.total AX BX 159 ∧
    10^34 * Table.total AX BX 159 < -4204822625089622765274703338386679 * scale 159 := by
  decide +kernel

end
end QFT.Corner
end
