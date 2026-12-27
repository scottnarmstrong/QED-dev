/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDigits
public import QED.FourLoop.SetTwoB.TwinSpaceHigh
import QED.FourLoop.SetTwoB.TwinSpaceStartNumber
import QED.FourLoop.SetTwoB.TwinSpaceLow
import QED.FourLoop.SetTwoB.TwinEndFarValue
import Mathlib.Tactic.NormNum

/-!
# The decimals of group II(b), up to the end `u = 1`

The coefficient of `(α / π) ^ 4` of group II(b), with an error of at most `1 / 10 ^ 44`. The proof
puts together the start values at `u = 1 / 3`, the panels from there to `u = 1 / 1024` and to
`u = 63 / 64`, and the end `u = 0`. The integral over `63 / 64 ≤ u < 1` is a hypothesis of
`group_value_of`; `TwinDecimals` proves it.
-/

@[expose] public section
open Real Set MeasureTheory
namespace QED.ChainPilot.Twin.Space
open Value

/-- The approximate value of the coefficient, with 45 decimals. -/
def decimalValue : ℚ := -27675227696748088219826119099300416292261147 / 10 ^ 45

/-- The values at `u = 63 / 64` which the panels give. -/
noncomputable def highValue (i : Fin 54) : ℚ :=
  valueAt 401 372 (Path.Panel13.sol.getD i Quadrature.Residual.nil) ((1 : ℤ) : ℚ)

/-- The number of the integral over `63 / 64 ≤ u < 1` which `decimalValue` assumes. -/
def highIntegral : ℚ := 2 ^ 42 * 0xf9949b163d1911f0e801696a58754c8490e5065269243 / 2 ^ 250

/-- **The coefficient of group II(b), if the integral over `63 / 64 ≤ u < 1` is known.** The group
has a coefficient, and every coefficient of the group agrees with `decimalValue` up to
`1 / 10 ^ 44`. -/
theorem group_value_of (highEnd :
    (∀ i, |Path.pathFun (1 - ((1 / 64 : ℚ) : ℝ)) i - highValue i| ≤
      (((Path.Panel13.wt.getD i 0 : ℕ) : ℚ) : ℝ) *
        (((0x58eb79a81635262d27d3bb96f2b3af8ac114231bbc1d0d2 : ℕ) / 2 ^ 460 : ℚ) : ℝ)) →
      |(∫ y in Ioc (0 : ℝ) 1, ((1 / 64 : ℚ) : ℝ) * density (1 - ((1 / 64 : ℚ) : ℝ) * y)) -
        highIntegral| ≤ (1 / 10 ^ 44 : ℚ)) :
    (∃ A, Coefficient A) ∧ ∀ A, Coefficient A → |A - decimalValue| ≤ 1 / 10 ^ 44 := by
  have high := Path.High.passage
  rw [show (63 / 64 : ℚ) = 1 - 1 / 64 by norm_num] at high
  exact value_of_parts (b₀ := 1 / 1024) (b₁ := 1 / 64) (by norm_num) (by norm_num)
    Start.start_number (m := -5) (n := 9) (E := 2 ^ 25) (by decide +kernel) Path.Low.passage high
    (EndFar.far_end (by decide +kernel)) highEnd (by decide +kernel)

/-- The same statement written out for the group, with the decimals. -/
theorem decimals_of (h : ∀ A, Coefficient A → |A - decimalValue| ≤ 1 / 10 ^ 44) {A : ℝ}
    (hA : FourLoop.IsOrderNineShareLimitAt 1
      (fun C g => FourLoop.IsSetIIb C g ∨ FourLoop.IsLevelOneVPInsertion C g)
      (fun P D s => ThreeLoop.IsVPShareOnShell P (FourLoop.electronFlavors P) D s) A) :
    |A - -0.027675227696748088219826119099300416292261147| ≤ 1 / 10 ^ 44 := by
  have h₁ := h A hA
  rw [decimalValue] at h₁
  norm_num at h₁ ⊢
  exact h₁

end QED.ChainPilot.Twin.Space
end
