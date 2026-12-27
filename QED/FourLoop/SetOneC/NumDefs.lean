module

public import QED.FourLoop.SetOneC.Interfaces

/-!
# Group I(c), decimals: the functions of the first-order system

Definitions only. `K` and `L` are squared Euclidean photon momenta in units of the squared electron
mass, `s > 4` is a squared invariant mass. The inner functions `funE`, `funN`, `funF`, `funQ`, `funA`
are integrals over `s`; the outer functions are integrals of them over `L`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.FourLoop.DressedLoop.Num

/-- The sum `n = s + K + L`. -/
noncomputable def sumN (K L s : ℝ) : ℝ := s + K + L

/-- The root `r = √(n² - 4 K L)`. -/
noncomputable def rootR (K L s : ℝ) : ℝ := √(sumN K L s ^ 2 - 4 * K * L)

/-- The root `w = √(s (s - 4))`. -/
noncomputable def rootW (s : ℝ) : ℝ := √(s * (s - 4))

/-- The denominator `q = r² + s K L`. -/
noncomputable def denQ (K L s : ℝ) : ℝ := rootR K L s ^ 2 + s * K * L

/-- The logarithm `l = log ((n + (w / s) r) / (n - (w / s) r))`. -/
noncomputable def logL (K L s : ℝ) : ℝ :=
  log ((sumN K L s + rootW s / s * rootR K L s) / (sumN K L s - rootW s / s * rootR K L s))

/-- The one-loop function `J(X) = 2 log ((Y + 1) / (Y - 1)) / (X Y)` with `Y = √(1 + 4 / X)`. -/
noncomputable def loopJ (X : ℝ) : ℝ :=
  2 * log ((√(1 + 4 / X) + 1) / (√(1 + 4 / X) - 1)) / (X * √(1 + 4 / X))

/-- `E = ∫ 1 / (r w) ds`. -/
noncomputable def funE (K L : ℝ) : ℝ := ∫ s in Ioi (4 : ℝ), 1 / (rootR K L s * rootW s)

/-- `N = ∫ (n / r - 1) / w ds`. -/
noncomputable def funN (K L : ℝ) : ℝ := ∫ s in Ioi (4 : ℝ), (sumN K L s / rootR K L s - 1) / rootW s

/-- `F = ∫ (n - r) / w ds`. -/
noncomputable def funF (K L : ℝ) : ℝ := ∫ s in Ioi (4 : ℝ), (sumN K L s - rootR K L s) / rootW s

/-- `Q = ∫ s / (r w q) ds`. -/
noncomputable def funQ (K L : ℝ) : ℝ := ∫ s in Ioi (4 : ℝ), s / (rootR K L s * rootW s * denQ K L s)

/-- `A = ∫ l (1 / r - 1 / n) ds`. -/
noncomputable def funA (K L : ℝ) : ℝ := ∫ s in Ioi (4 : ℝ), logL K L s * (1 / rootR K L s - 1 / sumN K L s)

end QED.FourLoop.DressedLoop.Num

end
