/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourPhotonData
public import QED.TwoLoop.UnitXCloseDilog

/-!
# The closed density J₃ of the first set (e) master

After the three photon integrations the density in the electron parameters `y₀, …, y₄` is a sum of
logarithms and dilogarithms. Write `v_i = a_i + b_i x` for the affine forms of `i1LastAffine`,
`r_i = a_i / b_i`, and

`α = y₀y₂ + y₀y₃ + y₁y₃`, `β = y₁y₃ + y₁y₄ + y₂y₄`, `δ = α - β`,

`T(P,Q;i) = log a_i log |r_Q/r_P| + Re Li₂(1 - r_P/r_i) - Re Li₂(1 - r_Q/r_i)`,

`N(P;i) = log a_i / r_P + log |r_P/r_i| / (r_P - r_i)`.

Then

`J₃ = y₂/(2δ) (G_β/β² + G_α/α²) + ∑_row d_row ∑_i ± N(P_row; i)`,

`G_β = T(10,8;0) - T(10,8;2) + T(8,13;4) - T(8,13;6) + T(9,10;1) - T(9,10;3) + T(9,13;7)
  - T(9,13;5)`,

`G_α = T(8,11;0) - T(8,12;2) - T(8,11;4) + T(8,12;6) + T(11,9;1) - T(12,9;3) - T(11,9;5)
  + T(12,9;7)`.

The rows have poles `P = 8, 9, 12, 13` and logarithms `(0,6,2,4)`, `(1,7,3,5)`, `(2,7,3,6)`,
`(4,7,5,6)` with signs `+,+,-,-`.

The only constant form is `v₅`, with `b₅ = 0`. Division by zero makes `r₅ = 0`, `r_P/r₅ = 0`: then
`T` and `N` reduce to `log a₅ log |r_Q/r_P|` and `log a₅ / r_P`, which are the limits `b₅ → 0`.
The function `dilogI` is `Re Li₂` on the whole real line. Arguments above `1` occur for `P = 8`,
whose ratio `r₈` has the sign of `y₁y₃ - y₀y₄`.
-/

@[expose] public section

open Real
open QED.TwoLoop.UnitXClose (dilogI)
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The electron polynomial `α = y₀y₂ + y₀y₃ + y₁y₃`. -/
def i1J3Alpha (y : Fin 8 → ℝ) : ℝ := y 0 * y 2 + y 0 * y 3 + y 1 * y 3

/-- The electron polynomial `β = y₁y₃ + y₁y₄ + y₂y₄`. -/
def i1J3Beta (y : Fin 8 → ℝ) : ℝ := y 1 * y 3 + y 1 * y 4 + y 2 * y 4

/-- The ratio `r_i = a_i / b_i` of an affine form, minus its root; zero for the constant form. -/
noncomputable def i1J3Ratio (y : Fin 8 → ℝ) (i : Fin 14) : ℝ :=
  (i1LastAffine y i).1 / (i1LastAffine y i).2

/-- The weight-two term `T(P,Q;i) = log a_i log |r_Q/r_P| + Re Li₂(1-r_P/r_i) - Re Li₂(1-r_Q/r_i)`,
for positive `r_P`, `r_Q` the integral of `(1/(x+r_P) - 1/(x+r_Q)) log v_i` over `x > 0`. -/
noncomputable def i1J3T (y : Fin 8 → ℝ) (P Q i : Fin 14) : ℝ :=
  log (i1LastAffine y i).1 * log (i1J3Ratio y Q / i1J3Ratio y P) +
    dilogI (1 - i1J3Ratio y P / i1J3Ratio y i) - dilogI (1 - i1J3Ratio y Q / i1J3Ratio y i)

/-- The weight-one term `N(P;i) = log a_i / r_P + log |r_P/r_i| / (r_P - r_i)`, for positive `r_P`
the integral of `log v_i / (x+r_P)²` over `x > 0`. -/
noncomputable def i1J3N (y : Fin 8 → ℝ) (P i : Fin 14) : ℝ :=
  log (i1LastAffine y i).1 / i1J3Ratio y P +
    log (i1J3Ratio y P / i1J3Ratio y i) / (i1J3Ratio y P - i1J3Ratio y i)

/-- The double pole `P` of each of the four rows. -/
def i1J3Pole (row : Fin 4) : Fin 14 := ![8, 9, 12, 13] row

/-- The coefficients `d` of the weight-one terms in the four rows. -/
noncomputable def i1J3D (y : Fin 8 → ℝ) (row : Fin 4) : ℝ :=
  ![(y 3 + y 4) * (i1J3Alpha y + y 2 * y 3) /
      (2 * y 3 ^ 2 * (y 0 + y 1 + y 2) * i1J3Alpha y * i1J3Beta y),
    -((y 2 + y 3) * (y 2 + y 3 + y 4)) /
      (2 * (y 1 + y 2 + y 3) ^ 2 * i1J3Alpha y * i1J3Beta y),
    y 1 * y 3 / (2 * y 0 ^ 2 * (y 1 + y 2 + y 3) ^ 2 * i1J3Alpha y),
    (y 2 + y 3 + y 4) /
      (2 * (y 0 + y 1 + y 2) * (y 1 + y 2 + y 3) ^ 2 * i1J3Beta y)] row

/-- The combination `G_β` of weight-two terms. -/
noncomputable def i1J3GBeta (y : Fin 8 → ℝ) : ℝ :=
  i1J3T y 10 8 0 - i1J3T y 10 8 2 + i1J3T y 8 13 4 - i1J3T y 8 13 6 +
    i1J3T y 9 10 1 - i1J3T y 9 10 3 + i1J3T y 9 13 7 - i1J3T y 9 13 5

/-- The combination `G_α` of weight-two terms. -/
noncomputable def i1J3GAlpha (y : Fin 8 → ℝ) : ℝ :=
  i1J3T y 8 11 0 - i1J3T y 8 12 2 - i1J3T y 8 11 4 + i1J3T y 8 12 6 +
    i1J3T y 11 9 1 - i1J3T y 12 9 3 - i1J3T y 11 9 5 + i1J3T y 12 9 7

/-- The density `J₃ = y₂/(2δ) (G_β/β² + G_α/α²) + ∑_row d_row ∑_i ± N(P_row; i)`, `δ = α - β`. -/
noncomputable def i1J3 (y : Fin 8 → ℝ) : ℝ :=
  y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
      (i1J3GBeta y / i1J3Beta y ^ 2 + i1J3GAlpha y / i1J3Alpha y ^ 2) +
    ∑ row, i1J3D y row *
      ∑ i, i1FourPhotonLogSign i * i1J3N y (i1J3Pole row) (i1FourPhotonLogIndex row i)

/-- Group `0` of `J₃`, the terms with the logarithm of `v₀`:
`y₂/(2δ) (T(10,8;0)/β² + T(8,11;0)/α²) + d₀ N(8;0)`. -/
noncomputable def i1J3GroupZero (y : Fin 8 → ℝ) : ℝ :=
  y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
      (i1J3T y 10 8 0 / i1J3Beta y ^ 2 + i1J3T y 8 11 0 / i1J3Alpha y ^ 2) +
    i1J3D y 0 * i1J3N y 8 0

/-- Groups `1` to `7` of `J₃`: the terms without the logarithm of `v₀`. -/
noncomputable def i1J3GroupRest (y : Fin 8 → ℝ) : ℝ :=
  y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
      ((-i1J3T y 10 8 2 + i1J3T y 8 13 4 - i1J3T y 8 13 6 +
          i1J3T y 9 10 1 - i1J3T y 9 10 3 + i1J3T y 9 13 7 - i1J3T y 9 13 5) / i1J3Beta y ^ 2 +
        (-i1J3T y 8 12 2 - i1J3T y 8 11 4 + i1J3T y 8 12 6 +
          i1J3T y 11 9 1 - i1J3T y 12 9 3 - i1J3T y 11 9 5 + i1J3T y 12 9 7) / i1J3Alpha y ^ 2) +
    i1J3D y 0 * (i1J3N y 8 6 - i1J3N y 8 2 - i1J3N y 8 4) +
    i1J3D y 1 * (i1J3N y 9 1 + i1J3N y 9 7 - i1J3N y 9 3 - i1J3N y 9 5) +
    i1J3D y 2 * (i1J3N y 12 2 + i1J3N y 12 7 - i1J3N y 12 3 - i1J3N y 12 6) +
    i1J3D y 3 * (i1J3N y 13 4 + i1J3N y 13 7 - i1J3N y 13 5 - i1J3N y 13 6)

/-- Split off group `0`. This is a pointwise identity only: integrability is proved for the sum, not
for the two parts. -/
theorem i1J3_eq_groupZero_add_groupRest (y : Fin 8 → ℝ) :
    i1J3 y = i1J3GroupZero y + i1J3GroupRest y := by
  simp only [i1J3, i1J3GroupZero, i1J3GroupRest, i1J3GBeta, i1J3GAlpha, Fin.sum_univ_four,
    i1FourPhotonLogSign, i1FourPhotonLogIndex, i1J3Pole, Matrix.cons_val]
  ring

end QED.ThreeLoopE
