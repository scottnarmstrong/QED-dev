/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneC.NumRelCoef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the relation for `dressedPol`

The relation is an identity that is linear in the inner functions and polynomial in `loopJ L`. It is
checked coefficient by coefficient; each coefficient is an identity between rational functions.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

namespace RelMain

/-- `piHatTwo L = a0 L + a1 L * loopJ L`. -/
noncomputable def a0 (L : ℝ) : ℝ := -5 / 9 + 4 / (3 * L)

/-- `piHatTwo L = a0 L + a1 L * loopJ L`. -/
noncomputable def a1 (L : ℝ) : ℝ := (L - 2) * (L + 4) / (6 * L)

/-- Coefficient of `1` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gOne (K L : ℝ) : ℝ :=
    (tOne K L - 80 + 48 * (3 / (L + 4))) / K + 12 * (L ^ 2 + 4 * L + 12) / (L * (L + 4) ^ 2) -
    8 * (3 / (L + 4))

/-- Coefficient of `J(K)` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gJK (K L : ℝ) : ℝ :=
    (tJK K L + 48 - 48 * (3 / (L + 4))) / K

/-- Coefficient of `J(L)` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gJL (K L : ℝ) : ℝ :=
    (tJL K L + 48) / K - 72 * (L + 2) / (L * (L + 4) ^ 2)

/-- Coefficient of `E` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gE (K L : ℝ) : ℝ :=
    (tE K L) / K

/-- Coefficient of `F` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gF (K L : ℝ) : ℝ :=
    (tF K L) / K

/-- Coefficient of `N` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gN (K L : ℝ) : ℝ :=
    (tN K L) / K

/-- Coefficient of `Q` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gQ (K L : ℝ) : ℝ :=
    (tQ K L) / K

/-- Coefficient of `A` in the bracket `(T - 16) / K - T1`,
with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def gA (K L : ℝ) : ℝ :=
    (tA K L) / K

/-- Coefficient of the integral of `F * J / (L + 4)`. -/
noncomputable def c1 (K : ℝ) : ℝ :=
    (1829 * K^2 + 4472 * K - 12336) / (27 * K^2 * (K + 4))

/-- Coefficient of the integral of `Q * J`. -/
noncomputable def c2 (K : ℝ) : ℝ :=
    32 * (K + 2) * (7 * K^2 + 76 * K + 216) / (9 * K)

/-- Coefficient of the integral of `JK * J / (L + 4)`. -/
noncomputable def c3 (K : ℝ) : ℝ :=
    -128 / K

/-- Coefficient of the integral of `A * (1 + J) / (L + 4)`. -/
noncomputable def c4 (K : ℝ) : ℝ :=
    -16 * (7 * K^2 + 48 * K - 16) / (9 * K^2)

/-- Coefficient of the integral of `N * J`. -/
noncomputable def c5 (K : ℝ) : ℝ :=
    -(396 * K^3 + 511 * K^2 - 224 * K + 17232) / (27 * K^2 * (K + 4))

/-- Coefficient of the integral of `N * J / (L + 4)`. -/
noncomputable def c6 (K : ℝ) : ℝ :=
    (1743 * K^4 + 114 * K^3 - 84472 * K^2 - 250304 * K - 65536) / (27 * K^2 * (K + 4)^2)

/-- Coefficient of the integral of `J ^ 2`. -/
noncomputable def c7 (K : ℝ) : ℝ :=
    -(475 * K^2 + 3072 * K - 1024) / (36 * K^2)

/-- Coefficient of the integral of `1 / (L + 4) ^ 2`. -/
noncomputable def c8 (K : ℝ) : ℝ :=
    -2 * (607 * K - 4568) / (9 * K)

/-- Coefficient of the integral of `E / (L + 4)`. -/
noncomputable def c9 (K : ℝ) : ℝ :=
    2 * (1667 * K^5 + 50876 * K^4 + 367008 * K^3 + 928736 * K^2 + 405632 * K - 789504) / (81 *
    K^2 * (K + 4)^2)

/-- Coefficient of the integral of `N / (L + 4) ^ 2`. -/
noncomputable def c10 (K : ℝ) : ℝ :=
    -(K + 16) * (1829 * K^2 + 4472 * K - 12336) / (81 * K^2)

/-- Coefficient of the integral of `N / (L + 4)`. -/
noncomputable def c11 (K : ℝ) : ℝ :=
    -2 * (43 * K^4 + 4008 * K^3 + 33224 * K^2 + 94928 * K + 82112) / (27 * K^2 * (K + 4)^2)

/-- Coefficient of the integral of `(Q * J * L ^ 2 - 1 / 2 * JK * J)`. -/
noncomputable def c12 (K : ℝ) : ℝ :=
    4 * (11 * K^2 + 34 * K + 32) / (3 * K)

/-- Coefficient of the integral of `JK / (L + 4) ^ 2`. -/
noncomputable def c13 (K : ℝ) : ℝ :=
    -16 * (383 * K^2 + 1096 * K - 1213) / (27 * K)

/-- Coefficient of the integral of `(E - 1 / 2 * J)`. -/
noncomputable def c14 (K : ℝ) : ℝ :=
    -4 * (27 * K^4 - 2343 * K^3 - 22440 * K^2 - 62176 * K - 42688) / (27 * K^2 * (K + 4)^2)

/-- Coefficient of the integral of `A * J`. -/
noncomputable def c15 (K : ℝ) : ℝ :=
    -8 * (K^2 - 10) / (3 * K^2)

/-- Coefficient of the integral of `J / (L + 4)`. -/
noncomputable def c16 (K : ℝ) : ℝ :=
    2 * (965 * K^3 - 8432 * K^2 - 27376 * K + 98688) / (81 * K^2 * (K + 4))

/-- Coefficient of the integral of `N / L`. -/
noncomputable def c17 (K : ℝ) : ℝ :=
    2 * (K - 20) * (97 * K^2 + 636 * K + 896) / (27 * K^2 * (K + 4))

/-- Coefficient of the integral of `Q * J * L`. -/
noncomputable def c18 (K : ℝ) : ℝ :=
    32 * (20 * K^2 + 99 * K + 172) / (9 * K)

/-- Coefficient of the integral of `E * J`. -/
noncomputable def c19 (K : ℝ) : ℝ :=
    4 * (99 * K^5 - 1147 * K^4 - 11923 * K^3 - 16000 * K^2 + 28400 * K - 6144) / (27 * K^2 *
    (K + 4)^2)

/-- Coefficient of the integral of `E * J / (L + 4)`. -/
noncomputable def c20 (K : ℝ) : ℝ :=
    -4 * (27 * K^4 - 9563 * K^3 - 75012 * K^2 - 140832 * K + 29440) / (27 * K * (K + 4)^2)

/-- Coefficient of `E` in the primitive. -/
noncomputable def bE0 (K L : ℝ) : ℝ :=
    -128 * (K - 2) * (K + 4) / (9 * K) * (1 / L) + 64 * (25 * K^3 + 25 * K^2 + 78 * K + 48) /
    (27 * K^2) * 1 + -2 * (234 * K^4 + 12751 * K^3 + 36908 * K^2 - 79184 * K - 162624) / (81 *
    K^2 * (K + 4)) * L + (39 * K^3 + 156 * K^2 - 814 * K + 488) / (9 * K^2) * L ^ 2 + (39 *
    K^2 + 52 * K - 84) / (9 * K^2) * L ^ 3

/-- The derivative of `bE0` in `L`. -/
noncomputable def bE0' (K L : ℝ) : ℝ :=
    -128 * (K - 2) * (K + 4) / (9 * K) * (-1 / L ^ 2) + 64 * (25 * K^3 + 25 * K^2 + 78 * K +
    48) / (27 * K^2) * 0 + -2 * (234 * K^4 + 12751 * K^3 + 36908 * K^2 - 79184 * K - 162624) /
    (81 * K^2 * (K + 4)) * 1 + (39 * K^3 + 156 * K^2 - 814 * K + 488) / (9 * K^2) * (2 * L ^
    1) + (39 * K^2 + 52 * K - 84) / (9 * K^2) * (3 * L ^ 2)

theorem hasDerivAt_bE0 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bE0 K) (bE0' K L) L :=
    ((((((inv0 hL).const_mul (-128 * (K - 2) * (K + 4) / (9 * K))).fun_add ((pow0 L).const_mul
    (64 * (25 * K^3 + 25 * K^2 + 78 * K + 48) / (27 * K^2)))).fun_add ((pow1 L).const_mul (-2
    * (234 * K^4 + 12751 * K^3 + 36908 * K^2 - 79184 * K - 162624) / (81 * K^2 * (K +
    4))))).fun_add ((pow2 L).const_mul ((39 * K^3 + 156 * K^2 - 814 * K + 488) / (9 *
    K^2)))).fun_add ((pow3 L).const_mul ((39 * K^2 + 52 * K - 84) / (9 * K^2))))

/-- Coefficient of `E * J` in the primitive. -/
noncomputable def bE1 (K L : ℝ) : ℝ :=
    128 * (K - 2) * (K + 4) / (9 * K) * (1 / L) + -64 * (24 * K^3 + 23 * K^2 + 86 * K + 48) /
    (27 * K^2) * 1 + -2 * (213 * K^5 + 10743 * K^4 + 89448 * K^3 + 266064 * K^2 + 287104 * K +
    114688) / (27 * K^2 * (K + 4)^2) * L + -2 * (63 * K^5 + 591 * K^4 + 4929 * K^3 + 28476 *
    K^2 + 65056 * K + 29440) / (27 * K^2 * (K + 4)^2) * L ^ 2 + -(3 * K^3 + 30 * K^2 - 26 * K
    - 16) / (3 * K^2) * L ^ 3 + -(3 * K^2 + 4 * K - 6) / (3 * K^2) * L ^ 4

/-- The derivative of `bE1` in `L`. -/
noncomputable def bE1' (K L : ℝ) : ℝ :=
    128 * (K - 2) * (K + 4) / (9 * K) * (-1 / L ^ 2) + -64 * (24 * K^3 + 23 * K^2 + 86 * K +
    48) / (27 * K^2) * 0 + -2 * (213 * K^5 + 10743 * K^4 + 89448 * K^3 + 266064 * K^2 + 287104
    * K + 114688) / (27 * K^2 * (K + 4)^2) * 1 + -2 * (63 * K^5 + 591 * K^4 + 4929 * K^3 +
    28476 * K^2 + 65056 * K + 29440) / (27 * K^2 * (K + 4)^2) * (2 * L ^ 1) + -(3 * K^3 + 30 *
    K^2 - 26 * K - 16) / (3 * K^2) * (3 * L ^ 2) + -(3 * K^2 + 4 * K - 6) / (3 * K^2) * (4 * L
    ^ 3)

theorem hasDerivAt_bE1 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bE1 K) (bE1' K L) L :=
    (((((((inv0 hL).const_mul (128 * (K - 2) * (K + 4) / (9 * K))).fun_add ((pow0 L).const_mul
    (-64 * (24 * K^3 + 23 * K^2 + 86 * K + 48) / (27 * K^2)))).fun_add ((pow1 L).const_mul (-2
    * (213 * K^5 + 10743 * K^4 + 89448 * K^3 + 266064 * K^2 + 287104 * K + 114688) / (27 * K^2
    * (K + 4)^2)))).fun_add ((pow2 L).const_mul (-2 * (63 * K^5 + 591 * K^4 + 4929 * K^3 +
    28476 * K^2 + 65056 * K + 29440) / (27 * K^2 * (K + 4)^2)))).fun_add ((pow3 L).const_mul
    (-(3 * K^3 + 30 * K^2 - 26 * K - 16) / (3 * K^2)))).fun_add ((pow4 L).const_mul (-(3 * K^2
    + 4 * K - 6) / (3 * K^2))))

/-- Coefficient of `F` in the primitive. -/
noncomputable def bF0 (K L : ℝ) : ℝ :=
    16 * (41 * K - 118) / (27 * K^2) * (1 / L) + (509 * K - 1270) / (9 * K^2) * 1 + -(13 * K -
    35) / (3 * K^2) * L

/-- The derivative of `bF0` in `L`. -/
noncomputable def bF0' (K L : ℝ) : ℝ :=
    16 * (41 * K - 118) / (27 * K^2) * (-1 / L ^ 2) + (509 * K - 1270) / (9 * K^2) * 0 + -(13
    * K - 35) / (3 * K^2) * 1

theorem hasDerivAt_bF0 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bF0 K) (bF0' K L) L :=
    ((((inv0 hL).const_mul (16 * (41 * K - 118) / (27 * K^2))).fun_add ((pow0 L).const_mul
    ((509 * K - 1270) / (9 * K^2)))).fun_add ((pow1 L).const_mul (-(13 * K - 35) / (3 *
    K^2))))

/-- Coefficient of `F * J` in the primitive. -/
noncomputable def bF1 (K L : ℝ) : ℝ :=
    -16 * (41 * K - 118) / (27 * K^2) * (1 / L) + 16 * (170 * K^2 + 471 * K - 956) / (27 * K^2
    * (K + 4)) * 1 + -(19 * K - 44) / (6 * K^2) * L + (2 * K - 5) / (2 * K^2) * L ^ 2

/-- The derivative of `bF1` in `L`. -/
noncomputable def bF1' (K L : ℝ) : ℝ :=
    -16 * (41 * K - 118) / (27 * K^2) * (-1 / L ^ 2) + 16 * (170 * K^2 + 471 * K - 956) / (27
    * K^2 * (K + 4)) * 0 + -(19 * K - 44) / (6 * K^2) * 1 + (2 * K - 5) / (2 * K^2) * (2 * L ^
    1)

theorem hasDerivAt_bF1 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bF1 K) (bF1' K L) L :=
    (((((inv0 hL).const_mul (-16 * (41 * K - 118) / (27 * K^2))).fun_add ((pow0 L).const_mul
    (16 * (170 * K^2 + 471 * K - 956) / (27 * K^2 * (K + 4))))).fun_add ((pow1 L).const_mul
    (-(19 * K - 44) / (6 * K^2)))).fun_add ((pow2 L).const_mul ((2 * K - 5) / (2 * K^2))))

/-- Coefficient of `N` in the primitive. -/
noncomputable def bN0 (K L : ℝ) : ℝ :=
    16 * (7 * K^2 - 56 * K + 48) / (9 * K^2) * (1 / L) + (2803 * K^3 + 20880 * K^2 + 12944 * K
    - 110592) / (27 * K^2 * (K + 4)) * 1 + 2 * (13 * K^2 + 389 * K - 910) / (9 * K^2) * L + -2
    * (39 * K^2 + 91 * K - 75) / (9 * K^2) * L ^ 2 + -(K + 16) * (1829 * K^2 + 4472 * K -
    12336) / (81 * K^2) * (1 / (L + 4))

/-- The derivative of `bN0` in `L`. -/
noncomputable def bN0' (K L : ℝ) : ℝ :=
    16 * (7 * K^2 - 56 * K + 48) / (9 * K^2) * (-1 / L ^ 2) + (2803 * K^3 + 20880 * K^2 +
    12944 * K - 110592) / (27 * K^2 * (K + 4)) * 0 + 2 * (13 * K^2 + 389 * K - 910) / (9 *
    K^2) * 1 + -2 * (39 * K^2 + 91 * K - 75) / (9 * K^2) * (2 * L ^ 1) + -(K + 16) * (1829 *
    K^2 + 4472 * K - 12336) / (81 * K^2) * (-1 / (L + 4) ^ 2)

theorem hasDerivAt_bN0 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bN0 K) (bN0' K L) L :=
    ((((((inv0 hL).const_mul (16 * (7 * K^2 - 56 * K + 48) / (9 * K^2))).fun_add ((pow0
    L).const_mul ((2803 * K^3 + 20880 * K^2 + 12944 * K - 110592) / (27 * K^2 * (K +
    4))))).fun_add ((pow1 L).const_mul (2 * (13 * K^2 + 389 * K - 910) / (9 * K^2)))).fun_add
    ((pow2 L).const_mul (-2 * (39 * K^2 + 91 * K - 75) / (9 * K^2)))).fun_add ((inv1
    hL).const_mul (-(K + 16) * (1829 * K^2 + 4472 * K - 12336) / (81 * K^2))))

/-- Coefficient of `N * J` in the primitive. -/
noncomputable def bN1 (K L : ℝ) : ℝ :=
    -16 * (7 * K^2 - 56 * K + 48) / (9 * K^2) * (1 / L) + 16 * (384 * K^3 + 2577 * K^2 + 4541
    * K + 1748) / (27 * K^2 * (K + 4)) * 1 + (2091 * K^4 + 37758 * K^3 + 211832 * K^2 + 434752
    * K + 207872) / (54 * K^2 * (K + 4)^2) * L + (34 * K^2 + 45 * K + 29) / (3 * K^2) * L ^ 2
    + (12 * K^2 + 28 * K - 21) / (6 * K^2) * L ^ 3

/-- The derivative of `bN1` in `L`. -/
noncomputable def bN1' (K L : ℝ) : ℝ :=
    -16 * (7 * K^2 - 56 * K + 48) / (9 * K^2) * (-1 / L ^ 2) + 16 * (384 * K^3 + 2577 * K^2 +
    4541 * K + 1748) / (27 * K^2 * (K + 4)) * 0 + (2091 * K^4 + 37758 * K^3 + 211832 * K^2 +
    434752 * K + 207872) / (54 * K^2 * (K + 4)^2) * 1 + (34 * K^2 + 45 * K + 29) / (3 * K^2) *
    (2 * L ^ 1) + (12 * K^2 + 28 * K - 21) / (6 * K^2) * (3 * L ^ 2)

theorem hasDerivAt_bN1 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bN1 K) (bN1' K L) L :=
    ((((((inv0 hL).const_mul (-16 * (7 * K^2 - 56 * K + 48) / (9 * K^2))).fun_add ((pow0
    L).const_mul (16 * (384 * K^3 + 2577 * K^2 + 4541 * K + 1748) / (27 * K^2 * (K +
    4))))).fun_add ((pow1 L).const_mul ((2091 * K^4 + 37758 * K^3 + 211832 * K^2 + 434752 * K
    + 207872) / (54 * K^2 * (K + 4)^2)))).fun_add ((pow2 L).const_mul ((34 * K^2 + 45 * K +
    29) / (3 * K^2)))).fun_add ((pow3 L).const_mul ((12 * K^2 + 28 * K - 21) / (6 * K^2))))

/-- Coefficient of `Q` in the primitive. -/
noncomputable def bQ0 (K L : ℝ) : ℝ :=
    64 * (K - 2) * (K + 4) * (5 * K + 28) / (9 * K) * 1 + -8 * (55 * K^3 + 292 * K^2 + 484 * K
    + 1168) / (9 * K) * L + 2 * (13 * K^3 - 56 * K^2 + 36 * K - 576) / (9 * K) * L ^ 2 + (39 *
    K^3 + 312 * K^2 + 796 * K + 280) / (9 * K) * L ^ 3 + 13 * (3 * K^2 + 10 * K + 4) / (9 * K)
    * L ^ 4

/-- The derivative of `bQ0` in `L`. -/
noncomputable def bQ0' (K L : ℝ) : ℝ :=
    64 * (K - 2) * (K + 4) * (5 * K + 28) / (9 * K) * 0 + -8 * (55 * K^3 + 292 * K^2 + 484 * K
    + 1168) / (9 * K) * 1 + 2 * (13 * K^3 - 56 * K^2 + 36 * K - 576) / (9 * K) * (2 * L ^ 1) +
    (39 * K^3 + 312 * K^2 + 796 * K + 280) / (9 * K) * (3 * L ^ 2) + 13 * (3 * K^2 + 10 * K +
    4) / (9 * K) * (4 * L ^ 3)

theorem hasDerivAt_bQ0 (K : ℝ) {L : ℝ} (_hL : 0 < L) : HasDerivAt (bQ0 K) (bQ0' K L) L :=
    ((((((pow0 L).const_mul (64 * (K - 2) * (K + 4) * (5 * K + 28) / (9 * K))).fun_add ((pow1
    L).const_mul (-8 * (55 * K^3 + 292 * K^2 + 484 * K + 1168) / (9 * K)))).fun_add ((pow2
    L).const_mul (2 * (13 * K^3 - 56 * K^2 + 36 * K - 576) / (9 * K)))).fun_add ((pow3
    L).const_mul ((39 * K^3 + 312 * K^2 + 796 * K + 280) / (9 * K)))).fun_add ((pow4
    L).const_mul (13 * (3 * K^2 + 10 * K + 4) / (9 * K))))

/-- Coefficient of `Q * J` in the primitive. -/
noncomputable def bQ1 (K L : ℝ) : ℝ :=
    -64 * (K - 2) * (K + 4) * (5 * K + 28) / (9 * K) * 1 + -32 * (24 * K^3 + 191 * K^2 + 371 *
    K - 132) / (9 * K) * L + -4 * (67 * K^3 + 720 * K^2 + 1814 * K + 336) / (9 * K) * L ^ 2 +
    -4 * (15 * K^3 + 184 * K^2 + 512 * K + 190) / (9 * K) * L ^ 3 + -(K^3 + 14 * K^2 + 40 * K
    + 16) / K * L ^ 4 + -(3 * K^2 + 10 * K + 4) / (3 * K) * L ^ 5

/-- The derivative of `bQ1` in `L`. -/
noncomputable def bQ1' (K L : ℝ) : ℝ :=
    -64 * (K - 2) * (K + 4) * (5 * K + 28) / (9 * K) * 0 + -32 * (24 * K^3 + 191 * K^2 + 371 *
    K - 132) / (9 * K) * 1 + -4 * (67 * K^3 + 720 * K^2 + 1814 * K + 336) / (9 * K) * (2 * L ^
    1) + -4 * (15 * K^3 + 184 * K^2 + 512 * K + 190) / (9 * K) * (3 * L ^ 2) + -(K^3 + 14 *
    K^2 + 40 * K + 16) / K * (4 * L ^ 3) + -(3 * K^2 + 10 * K + 4) / (3 * K) * (5 * L ^ 4)

theorem hasDerivAt_bQ1 (K : ℝ) {L : ℝ} (_hL : 0 < L) : HasDerivAt (bQ1 K) (bQ1' K L) L :=
    (((((((pow0 L).const_mul (-64 * (K - 2) * (K + 4) * (5 * K + 28) / (9 * K))).fun_add
    ((pow1 L).const_mul (-32 * (24 * K^3 + 191 * K^2 + 371 * K - 132) / (9 * K)))).fun_add
    ((pow2 L).const_mul (-4 * (67 * K^3 + 720 * K^2 + 1814 * K + 336) / (9 * K)))).fun_add
    ((pow3 L).const_mul (-4 * (15 * K^3 + 184 * K^2 + 512 * K + 190) / (9 * K)))).fun_add
    ((pow4 L).const_mul (-(K^3 + 14 * K^2 + 40 * K + 16) / K))).fun_add ((pow5 L).const_mul
    (-(3 * K^2 + 10 * K + 4) / (3 * K))))

/-- Coefficient of `A` in the primitive. -/
noncomputable def bA0 (K L : ℝ) : ℝ :=
    128 * (K - 2) * (K + 2) / (9 * K^2) * (1 / L) + 4 * (51 * K^3 + 328 * K^2 - 80 * K - 1920)
    / (9 * K^2 * (K + 4)) * 1 + 16 * (16 * K - 15) / (9 * K^2) * L + 52 / (9 * K^2) * L ^ 2

/-- The derivative of `bA0` in `L`. -/
noncomputable def bA0' (K L : ℝ) : ℝ :=
    128 * (K - 2) * (K + 2) / (9 * K^2) * (-1 / L ^ 2) + 4 * (51 * K^3 + 328 * K^2 - 80 * K -
    1920) / (9 * K^2 * (K + 4)) * 0 + 16 * (16 * K - 15) / (9 * K^2) * 1 + 52 / (9 * K^2) * (2
    * L ^ 1)

theorem hasDerivAt_bA0 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bA0 K) (bA0' K L) L :=
    (((((inv0 hL).const_mul (128 * (K - 2) * (K + 2) / (9 * K^2))).fun_add ((pow0 L).const_mul
    (4 * (51 * K^3 + 328 * K^2 - 80 * K - 1920) / (9 * K^2 * (K + 4))))).fun_add ((pow1
    L).const_mul (16 * (16 * K - 15) / (9 * K^2)))).fun_add ((pow2 L).const_mul (52 / (9 *
    K^2))))

/-- Coefficient of `A * J` in the primitive. -/
noncomputable def bA1 (K L : ℝ) : ℝ :=
    -128 * (K - 2) * (K + 2) / (9 * K^2) * (1 / L) + 128 * (K^2 - 6 * K - 4) / (9 * K^2) * 1 +
    32 * (K^2 - 2) / (3 * K^2) * L + -8 * (2 * K + 1) / (3 * K^2) * L ^ 2 + -4 / (3 * K^2) * L
    ^ 3

/-- The derivative of `bA1` in `L`. -/
noncomputable def bA1' (K L : ℝ) : ℝ :=
    -128 * (K - 2) * (K + 2) / (9 * K^2) * (-1 / L ^ 2) + 128 * (K^2 - 6 * K - 4) / (9 * K^2)
    * 0 + 32 * (K^2 - 2) / (3 * K^2) * 1 + -8 * (2 * K + 1) / (3 * K^2) * (2 * L ^ 1) + -4 /
    (3 * K^2) * (3 * L ^ 2)

theorem hasDerivAt_bA1 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bA1 K) (bA1' K L) L :=
    ((((((inv0 hL).const_mul (-128 * (K - 2) * (K + 2) / (9 * K^2))).fun_add ((pow0
    L).const_mul (128 * (K^2 - 6 * K - 4) / (9 * K^2)))).fun_add ((pow1 L).const_mul (32 *
    (K^2 - 2) / (3 * K^2)))).fun_add ((pow2 L).const_mul (-8 * (2 * K + 1) / (3 *
    K^2)))).fun_add ((pow3 L).const_mul (-4 / (3 * K^2))))

/-- Coefficient of `1` in the primitive. -/
noncomputable def bOne0 (K L : ℝ) : ℝ :=
    -6 * (1 / L) + 184 / (9 * K) * L + -2 * (703 * K - 4568) / (9 * K) * (1 / (L + 4))

/-- The derivative of `bOne0` in `L`. -/
noncomputable def bOne0' (K L : ℝ) : ℝ :=
    -6 * (-1 / L ^ 2) + 184 / (9 * K) * 1 + -2 * (703 * K - 4568) / (9 * K) * (-1 / (L + 4) ^
    2)

theorem hasDerivAt_bOne0 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bOne0 K) (bOne0' K L) L :=
    ((((inv0 hL).const_mul (-6)).fun_add ((pow1 L).const_mul (184 / (9 * K)))).fun_add ((inv1
    hL).const_mul (-2 * (703 * K - 4568) / (9 * K))))

/-- Coefficient of `J` in the primitive. -/
noncomputable def bOne1 (K L : ℝ) : ℝ :=
    12 * (1 / L) + -(355 * K^2 - 384 * K + 512) / (9 * K^2) * 1 + (421 * K^3 + 21356 * K^2 +
    40912 * K - 162624) / (81 * K^2 * (K + 4)) * L + -(13 * K^2 - 77 * K + 244) / (9 * K^2) *
    L ^ 2 + -(39 * K^2 + 52 * K - 84) / (18 * K^2) * L ^ 3 + -64 / 3 * (1 / (L + 4))

/-- The derivative of `bOne1` in `L`. -/
noncomputable def bOne1' (K L : ℝ) : ℝ :=
    12 * (-1 / L ^ 2) + -(355 * K^2 - 384 * K + 512) / (9 * K^2) * 0 + (421 * K^3 + 21356 *
    K^2 + 40912 * K - 162624) / (81 * K^2 * (K + 4)) * 1 + -(13 * K^2 - 77 * K + 244) / (9 *
    K^2) * (2 * L ^ 1) + -(39 * K^2 + 52 * K - 84) / (18 * K^2) * (3 * L ^ 2) + -64 / 3 * (-1
    / (L + 4) ^ 2)

theorem hasDerivAt_bOne1 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bOne1 K) (bOne1' K L) L :=
    (((((((inv0 hL).const_mul (12)).fun_add ((pow0 L).const_mul (-(355 * K^2 - 384 * K + 512)
    / (9 * K^2)))).fun_add ((pow1 L).const_mul ((421 * K^3 + 21356 * K^2 + 40912 * K - 162624)
    / (81 * K^2 * (K + 4))))).fun_add ((pow2 L).const_mul (-(13 * K^2 - 77 * K + 244) / (9 *
    K^2)))).fun_add ((pow3 L).const_mul (-(39 * K^2 + 52 * K - 84) / (18 * K^2)))).fun_add
    ((inv1 hL).const_mul (-64 / 3)))

/-- Coefficient of `J ^ 2` in the primitive. -/
noncomputable def bOne2 (K L : ℝ) : ℝ :=
    -6 * (1 / L) + (401 * K^2 + 1024) / (18 * K^2) * 1 + (4095 * K^4 + 78312 * K^3 + 449712 *
    K^2 + 937984 * K + 458752) / (108 * K^2 * (K + 4)^2) * L + (375 * K^4 + 5847 * K^3 + 30060
    * K^2 + 59008 * K + 29440) / (27 * K^2 * (K + 4)^2) * L ^ 2 + 2 * (5 * K^2 + 4 * K - 4) /
    (3 * K^2) * L ^ 3 + (3 * K^2 + 4 * K - 6) / (6 * K^2) * L ^ 4

/-- The derivative of `bOne2` in `L`. -/
noncomputable def bOne2' (K L : ℝ) : ℝ :=
    -6 * (-1 / L ^ 2) + (401 * K^2 + 1024) / (18 * K^2) * 0 + (4095 * K^4 + 78312 * K^3 +
    449712 * K^2 + 937984 * K + 458752) / (108 * K^2 * (K + 4)^2) * 1 + (375 * K^4 + 5847 *
    K^3 + 30060 * K^2 + 59008 * K + 29440) / (27 * K^2 * (K + 4)^2) * (2 * L ^ 1) + 2 * (5 *
    K^2 + 4 * K - 4) / (3 * K^2) * (3 * L ^ 2) + (3 * K^2 + 4 * K - 6) / (6 * K^2) * (4 * L ^
    3)

theorem hasDerivAt_bOne2 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bOne2 K) (bOne2' K L) L :=
    (((((((inv0 hL).const_mul (-6)).fun_add ((pow0 L).const_mul ((401 * K^2 + 1024) / (18 *
    K^2)))).fun_add ((pow1 L).const_mul ((4095 * K^4 + 78312 * K^3 + 449712 * K^2 + 937984 * K
    + 458752) / (108 * K^2 * (K + 4)^2)))).fun_add ((pow2 L).const_mul ((375 * K^4 + 5847 *
    K^3 + 30060 * K^2 + 59008 * K + 29440) / (27 * K^2 * (K + 4)^2)))).fun_add ((pow3
    L).const_mul (2 * (5 * K^2 + 4 * K - 4) / (3 * K^2)))).fun_add ((pow4 L).const_mul ((3 *
    K^2 + 4 * K - 6) / (6 * K^2))))

/-- Coefficient of `JK` in the primitive. -/
noncomputable def bJK0 (K L : ℝ) : ℝ :=
    64 * (K - 2) * (K + 4) / (9 * K) * (1 / L) + 2 * (13 * K^2 + 22 * K + 60) / (9 * K) * L +
    -13 * (3 * K^2 + 10 * K + 4) / (18 * K) * L ^ 2 + -16 * (383 * K^2 + 1096 * K - 1213) /
    (27 * K) * (1 / (L + 4))

/-- The derivative of `bJK0` in `L`. -/
noncomputable def bJK0' (K L : ℝ) : ℝ :=
    64 * (K - 2) * (K + 4) / (9 * K) * (-1 / L ^ 2) + 2 * (13 * K^2 + 22 * K + 60) / (9 * K) *
    1 + -13 * (3 * K^2 + 10 * K + 4) / (18 * K) * (2 * L ^ 1) + -16 * (383 * K^2 + 1096 * K -
    1213) / (27 * K) * (-1 / (L + 4) ^ 2)

theorem hasDerivAt_bJK0 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bJK0 K) (bJK0' K L) L :=
    (((((inv0 hL).const_mul (64 * (K - 2) * (K + 4) / (9 * K))).fun_add ((pow1 L).const_mul (2
    * (13 * K^2 + 22 * K + 60) / (9 * K)))).fun_add ((pow2 L).const_mul (-13 * (3 * K^2 + 10 *
    K + 4) / (18 * K)))).fun_add ((inv1 hL).const_mul (-16 * (383 * K^2 + 1096 * K - 1213) /
    (27 * K))))

/-- Coefficient of `JK * J` in the primitive. -/
noncomputable def bJK1 (K L : ℝ) : ℝ :=
    -64 * (K - 2) * (K + 4) / (9 * K) * (1 / L) + 32 * (8 * K^2 + 28 * K - 43) / (9 * K) * 1 +
    8 * (10 * K^2 + 38 * K + 19) / (9 * K) * L + (7 * K^2 + 26 * K + 4) / (3 * K) * L ^ 2 + (3
    * K^2 + 10 * K + 4) / (6 * K) * L ^ 3

/-- The derivative of `bJK1` in `L`. -/
noncomputable def bJK1' (K L : ℝ) : ℝ :=
    -64 * (K - 2) * (K + 4) / (9 * K) * (-1 / L ^ 2) + 32 * (8 * K^2 + 28 * K - 43) / (9 * K)
    * 0 + 8 * (10 * K^2 + 38 * K + 19) / (9 * K) * 1 + (7 * K^2 + 26 * K + 4) / (3 * K) * (2 *
    L ^ 1) + (3 * K^2 + 10 * K + 4) / (6 * K) * (3 * L ^ 2)

theorem hasDerivAt_bJK1 (K : ℝ) {L : ℝ} (hL : 0 < L) : HasDerivAt (bJK1 K) (bJK1' K L) L :=
    ((((((inv0 hL).const_mul (-64 * (K - 2) * (K + 4) / (9 * K))).fun_add ((pow0 L).const_mul
    (32 * (8 * K^2 + 28 * K - 43) / (9 * K)))).fun_add ((pow1 L).const_mul (8 * (10 * K^2 + 38
    * K + 19) / (9 * K)))).fun_add ((pow2 L).const_mul ((7 * K^2 + 26 * K + 4) / (3 *
    K)))).fun_add ((pow3 L).const_mul ((3 * K^2 + 10 * K + 4) / (6 * K))))

/-- The coefficient of `E` in the relation. -/
theorem coeff_E0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a0 L * gE K L =
      c9 K / (L + 4) + c14 K + bE0' K L + bE0 K L * kEE L K + bE1 K L * j0 L + bF0 K L *
      kFE L K + bN0 K L * kNE L K + bQ0 K L * kQE L K + bA0 K L * kAE L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a0, bA0, bE0, bE0', bE1, bF0, bN0, bQ0, c14, c9, gE, j0, kAE, kEE, kFE, kNE, kQE,
  tE, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `E * J` in the relation. -/
theorem coeff_E1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a1 L * gE K L =
      c19 K + c20 K / (L + 4) + bE1' K L + bE1 K L * kEE L K + bE1 K L * j1 L + bF1 K L *
      kFE L K + bN1 K L * kNE L K + bQ1 K L * kQE L K + bA1 K L * kAE L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a1, bA1, bE1, bE1', bF1, bN1, bQ1, c19, c20, gE, j1, kAE, kEE, kFE, kNE, kQE, tE,
  h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `F` in the relation. -/
theorem coeff_F0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a0 L * gF K L =
      bE0 K L * kEF L K + bF0' K L + bF1 K L * j0 L + bN0 K L * kNF L K + bQ0 K L * kQF L K
      := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a0, bE0, bF0', bF1, bN0, bQ0, gF, j0, kEF, kNF, kQF, tF, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `F * J` in the relation. -/
theorem coeff_F1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a1 L * gF K L =
      c1 K / (L + 4) + bE1 K L * kEF L K + bF1' K L + bF1 K L * j1 L + bN1 K L * kNF L K +
      bQ1 K L * kQF L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a1, bE1, bF1, bF1', bN1, bQ1, c1, gF, j1, kEF, kNF, kQF, tF, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `N` in the relation. -/
theorem coeff_N0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a0 L * gN K L =
      c10 K / (L + 4) ^ 2 + c11 K / (L + 4) + c17 K / L + bE0 K L * kEN L K + bF0 K L *
      kFN L K + bN0' K L + bN0 K L * kNN L K + bN1 K L * j0 L + bQ0 K L * kQN L K + bA0 K L
      * kAN L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a0, bA0, bE0, bF0, bN0, bN0', bN1, bQ0, c10, c11, c17, gN, j0, kAN, kEN, kFN, kNN,
  kQN, tN, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `N * J` in the relation. -/
theorem coeff_N1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a1 L * gN K L =
      c5 K + c6 K / (L + 4) + bE1 K L * kEN L K + bF1 K L * kFN L K + bN1' K L + bN1 K L *
      kNN L K + bN1 K L * j1 L + bQ1 K L * kQN L K + bA1 K L * kAN L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a1, bA1, bE1, bF1, bN1, bN1', bQ1, c5, c6, gN, j1, kAN, kEN, kFN, kNN, kQN, tN, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `Q` in the relation. -/
theorem coeff_Q0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a0 L * gQ K L =
      bQ0' K L + bQ0 K L * kQQ L K + bQ1 K L * j0 L + bA0 K L * kAQ L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a0, bA0, bQ0, bQ0', bQ1, gQ, j0, kAQ, kQQ, tQ]
  field_simp
  ring

/-- The coefficient of `Q * J` in the relation. -/
theorem coeff_Q1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a1 L * gQ K L =
      c2 K + c12 K * L ^ 2 + c18 K * L + bQ1' K L + bQ1 K L * kQQ L K + bQ1 K L * j1 L +
      bA1 K L * kAQ L K := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a1, bA1, bQ1, bQ1', c12, c18, c2, gQ, j1, kAQ, kQQ, tQ]
  field_simp
  ring

/-- The coefficient of `A` in the relation. -/
theorem coeff_A0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a0 L * gA K L =
      c4 K / (L + 4) + bA0' K L + bA1 K L * j0 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a0, bA0', bA1, c4, gA, j0, tA]
  field_simp
  ring

/-- The coefficient of `A * J` in the relation. -/
theorem coeff_A1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a1 L * gA K L =
      c4 K / (L + 4) + c15 K + bA1' K L + bA1 K L * j1 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a1, bA1, bA1', c15, c4, gA, j1, tA]
  field_simp
  ring

/-- The coefficient of `1` in the relation. -/
theorem coeff_One0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a0 L * gOne K L =
      c8 K / (L + 4) ^ 2 + bE0 K L * kEOne L K + bN0 K L * kNOne L K + bQ0 K L * kQOne L K +
      bOne0' K L + bOne1 K L * j0 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a0, bE0, bN0, bOne0', bOne1, bQ0, c8, gOne, j0, kEOne, kNOne, kQOne, tOne, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `J` in the relation. -/
theorem coeff_One1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) :
    a0 L * gJL K L + a1 L * gOne K L =
      -(1 / 2) * c14 K + c16 K / (L + 4) + bE1 K L * kEOne L K + bN1 K L * kNOne L K +
      bQ1 K L * kQOne L K + bA0 K L * kAJK L K + bOne1' K L + bOne1 K L * j1 L + bOne2 K L *
      2 * j0 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  have h7 : lam K L ≠ 0 := (lam_pos hK hL).ne'
  have h8 : lam L K = lam K L := lam_comm K L
  have h9 : L - K ≠ 0 := fun h => hKL (by linarith)
  simp only [a0, a1, bA0, bE1, bN1, bOne1, bOne1', bOne2, bQ1, c14, c16, gJL, gOne, j0, j1,
  kAJK, kEOne, kNOne, kQOne, tJL, tOne, h8]
  field_simp
  unfold lam
  ring

/-- The coefficient of `J ^ 2` in the relation. -/
theorem coeff_One2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a1 L * gJL K L =
      c7 K + bA1 K L * kAJK L K + bOne2' K L + bOne2 K L * 2 * j1 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a1, bA1, bOne2, bOne2', c7, gJL, j1, kAJK, tJL]
  field_simp
  ring

/-- The coefficient of `JK` in the relation. -/
theorem coeff_JK0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a0 L * gJK K L =
      c13 K / (L + 4) ^ 2 + bJK0' K L + bJK1 K L * j0 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a0, bJK0', bJK1, c13, gJK, j0, tJK]
  field_simp
  ring

/-- The coefficient of `JK * J` in the relation. -/
theorem coeff_JK1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (_hKL : K - L ≠ 0) :
    a1 L * gJK K L =
      c3 K / (L + 4) + -(1 / 2) * c12 K + bJK1' K L + bJK1 K L * j1 L := by
  have h1 : K ≠ 0 := hK.ne'
  have h2 : L ≠ 0 := hL.ne'
  have h3 : K + 4 ≠ 0 := by positivity
  have h4 : L + 4 ≠ 0 := by positivity
  have h5 : K + L + 4 ≠ 0 := by positivity
  have h6 : L + K + 4 ≠ 0 := by positivity
  simp only [a1, bJK1, bJK1', c12, c3, gJK, j1, tJK]
  field_simp
  ring

/-- The relation: the bracket is a combination of the
integrands plus the derivative in `L` of the primitive. Here
`dE, ..., dJ` are the derivatives in `L`. -/
theorem relation {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0)
    {E F N Q A J JK dE dF dN dQ dA dJ : ℝ} (hJ : dJ = j0 L + j1 L * J)
    (hE : dE =
      kEOne L K + kEE L K * E + kEF L K * F + kEN L K * N)
    (hF : dF =
      kFE L K * E + kFN L K * N)
    (hN : dN =
      kNOne L K + kNE L K * E + kNF L K * F + kNN L K * N)
    (hQ : dQ =
      kQOne L K + kQE L K * E + kQF L K * F + kQN L K * N + kQQ L K * Q)
    (hA : dA =
      kAJK L K * J + kAE L K * E + kAN L K * N + kAQ L K * Q) :
    (a0 L + a1 L * J) * (gOne K L + gJK K L * JK + gJL K L * J + gE K L * E + gF K L * F +
    gN K L * N + gQ K L * Q + gA K L * A) =
      c1 K * (F * J / (L + 4)) + c2 K * (Q * J) + c3 K * (JK * J / (L + 4)) + c4 K * (A * (1
      + J) / (L + 4)) + c5 K * (N * J) + c6 K * (N * J / (L + 4)) + c7 K * (J ^ 2) + c8 K *
      (1 / (L + 4) ^ 2) + c9 K * (E / (L + 4)) + c10 K * (N / (L + 4) ^ 2) + c11 K * (N / (L
      + 4)) + c12 K * (Q * J * L ^ 2 - 1 / 2 * JK * J) + c13 K * (JK / (L + 4) ^ 2) + c14 K
      * (E - 1 / 2 * J) + c15 K * (A * J) + c16 K * (J / (L + 4)) + c17 K * (N / L) + c18 K
      * (Q * J * L) + c19 K * (E * J) + c20 K * (E * J / (L + 4)) +
      (bE0' K L * E + bE0 K L * dE + bE1' K L * (E * J) + bE1 K L * dE * J + bE1 K L * E *
      dJ + bF0' K L * F + bF0 K L * dF + bF1' K L * (F * J) + bF1 K L * dF * J + bF1 K L * F
      * dJ + bN0' K L * N + bN0 K L * dN + bN1' K L * (N * J) + bN1 K L * dN * J + bN1 K L *
      N * dJ + bQ0' K L * Q + bQ0 K L * dQ + bQ1' K L * (Q * J) + bQ1 K L * dQ * J + bQ1 K L
      * Q * dJ + bA0' K L * A + bA0 K L * dA + bA1' K L * (A * J) + bA1 K L * dA * J +
      bA1 K L * A * dJ + bOne0' K L + bOne1' K L * J + bOne1 K L * dJ + bOne2' K L * (J ^ 2)
      + bOne2 K L * (2 * J) * dJ + bJK0' K L * JK + bJK1' K L * (JK * J) + bJK1 K L * JK *
      dJ) := by
  subst hJ hE hF hN hQ hA
  linear_combination
    (E) * coeff_E0 hK hL hKL + (E * J) * coeff_E1 hK hL hKL + (F) * coeff_F0 hK hL hKL + (F *
    J) * coeff_F1 hK hL hKL + (N) * coeff_N0 hK hL hKL + (N * J) * coeff_N1 hK hL hKL + (Q) *
    coeff_Q0 hK hL hKL + (Q * J) * coeff_Q1 hK hL hKL + (A) * coeff_A0 hK hL hKL + (A * J) *
    coeff_A1 hK hL hKL + coeff_One0 hK hL hKL + (J) * coeff_One1 hK hL hKL + (J ^ 2) *
    coeff_One2 hK hL hKL + (JK) * coeff_JK0 hK hL hKL + (JK * J) * coeff_JK1 hK hL hKL

/-- The combination of the integrands. -/
noncomputable def comb (K L : ℝ) : ℝ :=
    c1 K * intF K L + c2 K * intQ0 K L + c3 K * intKJ K L + c4 K * intS K L + c5 K * intV0 K L
    + c6 K * intV1 K L + c7 K * intJJ K L + c8 K * intOne K L + c9 K * intE K L + c10 K *
    intN2 K L + c11 K * intN1 K L + c12 K * intX K L + c13 K * intK K L + c14 K * intZero K L
    + c15 K * intB0 K L + c16 K * intJ K L + c17 K * intNL K L + c18 K * intQL K L + c19 K *
    intU0 K L + c20 K * intU1 K L

/-- The primitive in `L`. -/
noncomputable def cert (K L : ℝ) : ℝ :=
    funE K L * bE0 K L + funE K L * loopJ L * bE1 K L + funF K L * bF0 K L + funF K L * loopJ
    L * bF1 K L + funN K L * bN0 K L + funN K L * loopJ L * bN1 K L + funQ K L * bQ0 K L +
    funQ K L * loopJ L * bQ1 K L + funA K L * bA0 K L + funA K L * loopJ L * bA1 K L + 1 *
    bOne0 K L + 1 * loopJ L * bOne1 K L + 1 * loopJ L ^ 2 * bOne2 K L + loopJ K * bJK0 K L +
    loopJ K * loopJ L * bJK1 K L

/-- The value of the `s`-integral of the kernel in terms of the inner functions. -/
noncomputable def kernelT (K L : ℝ) : ℝ :=
    tOne K L + tJK K L * loopJ K + tJL K L * loopJ L + tE K L * funE K L + tF K L * funF K L +
    tN K L * funN K L + tQ K L * funQ K L + tA K L * funA K L

/-- The outer integrand of the density, with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def bracket (K L : ℝ) : ℝ :=
  (-5 / 9 + 4 / (3 * L) + (L - 2) * (L + 4) * loopJ L / (6 * L)) *
    ((kernelT K L - 80 + 48 * loopJ K + 48 * loopJ L - 48 * (3 / (L + 4)) * (loopJ K - 1)) / K -
      ((-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * loopJ L) / (L * (L + 4) ^ 2) +
        8 * (3 / (L + 4))))

/-- **The relation.** The primitive is differentiable in `L`, and
the integrand is the
combination plus this derivative. -/
theorem rel {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (cert K) L ∧
      bracket K L = comb K L + deriv (cert K) L := by
  have hd :=
    (((((((((((((((mono0 (h.LE) (hasDerivAt_bE0 K hL)).fun_add (mono1 (h.LE) h.LJ
    (hasDerivAt_bE1 K hL))).fun_add (mono0 (h.LF) (hasDerivAt_bF0 K hL))).fun_add (mono1
    (h.LF) h.LJ (hasDerivAt_bF1 K hL))).fun_add (mono0 (h.LN) (hasDerivAt_bN0 K hL))).fun_add
    (mono1 (h.LN) h.LJ (hasDerivAt_bN1 K hL))).fun_add (mono0 (h.LQ) (hasDerivAt_bQ0 K
    hL))).fun_add (mono1 (h.LQ) h.LJ (hasDerivAt_bQ1 K hL))).fun_add (mono0 (h.LA)
    (hasDerivAt_bA0 K hL))).fun_add (mono1 (h.LA) h.LJ (hasDerivAt_bA1 K hL))).fun_add (mono0
    (pow0 L) (hasDerivAt_bOne0 K hL))).fun_add (mono1 (pow0 L) h.LJ (hasDerivAt_bOne1 K
    hL))).fun_add (mono2 (pow0 L) h.LJ (hasDerivAt_bOne2 K hL))).fun_add (mono0
    (hasDerivAt_const L (loopJ K)) (hasDerivAt_bJK0 K hL))).fun_add (mono1 (hasDerivAt_const L
    (loopJ K)) h.LJ (hasDerivAt_bJK1 K hL)))
  have hc : HasDerivAt (cert K) _ L := hd
  have r := relation hK hL hKL (E := funE K L) (F := funF K L) (N := funN K L) (Q := funQ K L)
    (A := funA K L) (J := loopJ L) (JK := loopJ K) (dJ := derJ L (loopJ L))
    (by simp only [derJ, j0, j1]; ring)
    (derE_eq L K _ _ _)
    (derF_eq L K _ _)
    (derN_eq L K _ _ _)
    (derQ_eq L K _ _ _ _)
    (derA_eq L K _ _ _ _)
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  simp only [bracket, kernelT, comb, intF, intQ0, intKJ, intS, intV0, intV1, intJJ, intOne,
  intE, intN2, intN1, intX, intK, intZero, intB0, intJ, intNL, intQL, intU0, intU1]
  simp only [a0, a1, gOne, gJK, gJL, gE, gF, gN, gQ, gA] at r
  linear_combination r

end RelMain

end QED.FourLoop.DressedLoop.Num

end
