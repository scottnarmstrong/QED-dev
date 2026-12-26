/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonicalize subtraction indices before evaluating a row
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

/-- Force a natural index before the expensive row evaluation. -/
def fetch (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | i+1 => f (i+1)

theorem fetch_eq (f : ℕ → ℤ) : fetch f = f := by funext i;cases i <;> rfl

end
end QFT.Corner
end
