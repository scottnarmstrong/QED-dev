/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneC.NumRelBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: coefficients of the derivatives

The coefficients of the derivatives of the inner functions as functions of `K` and `L`, one name for
each coefficient.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

/-- `J' = j0 + j1 * J`. -/
noncomputable def j0 (X : ℝ) : ℝ := 2 / (X * (X + 4))

/-- `J' = j0 + j1 * J`. -/
noncomputable def j1 (X : ℝ) : ℝ := -(X + 2) / (X * (X + 4))

/-- Coefficient of `1` in the derivative of `E` in `K`. -/
noncomputable def kEOne (K L : ℝ) : ℝ :=
    (K + 3 * L + 4) / ((K - L) * lam K L)

/-- Coefficient of `E` in the derivative of `E` in `K`. -/
noncomputable def kEE (K L : ℝ) : ℝ :=
    -(K + L + 2) * (K + 3 * L + 4) / ((K - L) * lam K L)

/-- Coefficient of `F` in the derivative of `E` in `K`. -/
noncomputable def kEF (K L : ℝ) : ℝ :=
    (3 * K + L + 4) / (2 * K * (K - L) * lam K L)

/-- Coefficient of `N` in the derivative of `E` in `K`. -/
noncomputable def kEN (K L : ℝ) : ℝ :=
    (K + L + 2) * (3 * K + L + 4) / (2 * K * (K - L) * lam K L)

/-- Coefficient of `E` in the derivative of `F` in `K`. -/
noncomputable def kFE (_K L : ℝ) : ℝ :=
    2 * L

/-- Coefficient of `N` in the derivative of `F` in `K`. -/
noncomputable def kFN (_K _L : ℝ) : ℝ :=
    -1

/-- Coefficient of `1` in the derivative of `N` in `K`. -/
noncomputable def kNOne (K L : ℝ) : ℝ :=
    2 * L * (3 * K + L + 4) / ((K - L) * lam K L)

/-- Coefficient of `E` in the derivative of `N` in `K`. -/
noncomputable def kNE (K L : ℝ) : ℝ :=
    -2 * L * (K + L + 2) * (3 * K + L + 4) / ((K - L) * lam K L)

/-- Coefficient of `F` in the derivative of `N` in `K`. -/
noncomputable def kNF (K L : ℝ) : ℝ :=
    (K + 3 * L + 4) / ((K - L) * lam K L)

/-- Coefficient of `N` in the derivative of `N` in `K`. -/
noncomputable def kNN (K L : ℝ) : ℝ :=
    (K + L + 2) * (K + 3 * L + 4) / ((K - L) * lam K L)

/-- Coefficient of `1` in the derivative of `Q` in `K`. -/
noncomputable def kQOne (K L : ℝ) : ℝ :=
    (5 * K - L + 4) / (K * (K + 4) * (K - L) * lam K L)

/-- Coefficient of `E` in the derivative of `Q` in `K`. -/
noncomputable def kQE (K L : ℝ) : ℝ :=
    -2 * (K + 3 * L + 4) * (2 * K^2 + 5 * K + L + 4) / (K * (K + 4) * (K - L) * (K + L + 4) *
    lam K L)

/-- Coefficient of `F` in the derivative of `Q` in `K`. -/
noncomputable def kQF (K L : ℝ) : ℝ :=
    (K^2 + 8 * K * L + 8 * K - L^2 + 16 * L + 16) / (2 * K * L * (K + 4) * (K - L) * (K + L +
    4) * lam K L)

/-- Coefficient of `N` in the derivative of `Q` in `K`. -/
noncomputable def kQN (K L : ℝ) : ℝ :=
    (K^3 + 8 * K^2 * L + 4 * K^2 - K * L^2 + 10 * K * L + 2 * L^2 + 8 * L) / (2 * K^2 * L * (K
    + 4) * (K - L) * lam K L)

/-- Coefficient of `Q` in the derivative of `Q` in `K`. -/
noncomputable def kQQ (K L : ℝ) : ℝ :=
    -(2 * K^2 + K * L + 10 * K + 2 * L + 8) / (K * (K + 4) * (K + L + 4))

/-- Coefficient of `J(K)` in the derivative of `A` in `K`. -/
noncomputable def kAJK (_K _L : ℝ) : ℝ :=
    -1 / 2

/-- Coefficient of `E` in the derivative of `A` in `K`. -/
noncomputable def kAE (_K _L : ℝ) : ℝ :=
    1

/-- Coefficient of `N` in the derivative of `A` in `K`. -/
noncomputable def kAN (K _L : ℝ) : ℝ :=
    -1 / K

/-- Coefficient of `Q` in the derivative of `A` in `K`. -/
noncomputable def kAQ (_K L : ℝ) : ℝ :=
    L * (L + 4)

/-- Coefficient of `1` in the second-order kernel. -/
noncomputable def tOne (_K _L : ℝ) : ℝ :=
    44

/-- Coefficient of `J(K)` in the second-order kernel. -/
noncomputable def tJK (K L : ℝ) : ℝ :=
    2 * (3 * K^2 * L^2 + 4 * K^2 * L - 4 * K^2 + 10 * K * L^2 + 16 * K * L - 8 * K + 4 * L^2 -
    24 * L + 32) / L

/-- Coefficient of `J(L)` in the second-order kernel. -/
noncomputable def tJL (K L : ℝ) : ℝ :=
    2 * (3 * K^2 * L^2 + 10 * K^2 * L + 4 * K^2 + 4 * K * L^2 + 16 * K * L - 24 * K - 4 * L^2
    - 8 * L + 32) / K

/-- Coefficient of `E` in the second-order kernel. -/
noncomputable def tE (K L : ℝ) : ℝ :=
    -4 * (3 * K^3 * L^2 + 4 * K^3 * L - 4 * K^3 + 3 * K^2 * L^3 + 20 * K^2 * L^2 - 16 * K^2 *
    L - 8 * K^2 + 4 * K * L^3 - 16 * K * L^2 + 72 * K * L + 32 * K - 4 * L^3 - 8 * L^2 + 32 *
    L) / (K * L)

/-- Coefficient of `F` in the second-order kernel. -/
noncomputable def tF (K L : ℝ) : ℝ :=
    2 * (6 * K * L - 11 * K - 11 * L + 34) / (K * L)

/-- Coefficient of `N` in the second-order kernel. -/
noncomputable def tN (K L : ℝ) : ℝ :=
    2 * (12 * K^2 * L^2 + 28 * K^2 * L - 13 * K^2 + 28 * K * L^2 + 50 * K * L + 44 * K - 13 *
    L^2 + 44 * L) / (K * L)

/-- Coefficient of `Q` in the second-order kernel. -/
noncomputable def tQ (K L : ℝ) : ℝ :=
    -4 * (K + L + 4) * (3 * K^2 * L^2 + 10 * K^2 * L + 4 * K^2 + 10 * K * L^2 + 40 * K * L +
    24 * K + 4 * L^2 + 24 * L - 64)

/-- Coefficient of `A` in the second-order kernel. -/
noncomputable def tA (K L : ℝ) : ℝ :=
    -16 * (K + L - 2) * (K + L + 2) / (K * L)

theorem derE_eq (K L E N F : ℝ) :
    derE K L E N F =
      kEOne K L + kEE K L * E + kEF K L * F + kEN K L * N := by
  unfold derE kEOne kEE kEF kEN
  ring

theorem derF_eq (K L E N : ℝ) :
    derF K L E N =
      kFE K L * E + kFN K L * N := by
  unfold derF kFE kFN
  ring

theorem derN_eq (K L E N F : ℝ) :
    derN K L E N F =
      kNOne K L + kNE K L * E + kNF K L * F + kNN K L * N := by
  unfold derN kNOne kNE kNF kNN
  ring

theorem derQ_eq (K L E N F Q : ℝ) :
    derQ K L E N F Q =
      kQOne K L + kQE K L * E + kQF K L * F + kQN K L * N + kQQ K L * Q := by
  unfold derQ kQOne kQE kQF kQN kQQ
  ring

theorem derA_eq (K L E N Q JK : ℝ) :
    derA K L E N Q JK =
      kAJK K L * JK + kAE K L * E + kAN K L * N + kAQ K L * Q := by
  unfold derA kAJK kAE kAN kAQ
  ring

end QED.FourLoop.DressedLoop.Num

end
