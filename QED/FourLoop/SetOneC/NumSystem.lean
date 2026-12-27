/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumBoundDefs
public import QED.Polylog.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the first-order system

The function `loopJ` and the fourteen outer functions satisfy a linear system of first order in `K`
with rational coefficients, and the dressed polarization is a combination of them with rational
coefficients. This file contains the statements, as definitions, and the matrix form of the system.
The statements are proved in other files: `SystemStatement` as `Outer.systemStatement` in
NumOuterSystem.lean, `PolarizationStatement` as `polarizationStatement` in NumMain.lean, and
`StartStatement` as `startStatement` in NumStartStatement.lean.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog

namespace QED.FourLoop.DressedLoop.Num

noncomputable section

/-- The fifteen functions of the system, in the order `J, e, n2, n1, nl, u0, u1, v0, v1, f, ql, xx,
q0, b0, sg`. -/
def outer (K : ℝ) : Fin 15 → ℝ :=
  ![loopJ K, outE K, outN2 K, outN1 K, outNl K, outU0 K, outU1 K, outV0 K, outV1 K, outF K,
    outQl K, outXx K, outQ0 K, outB0 K, outSg K]

/-- The right side of the system, for the values `y` of the functions at `K`. -/
def sysRow (K : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
  ![-(K + 2) / (K * (K + 4)) * y 0 + 2 / (K * (K + 4)),
    -1 / (2 * K) * y 2,
    2 * (K ^ 2 + 6 * K - 4) / (K * (K + 4) * (K + 16)) * y 1 + -2 * (K + 10) / ((K + 4) * (K +
      16)) * y 2 + -6 / ((K + 4) * (K + 16)) + 4 / (K * (K + 4) * (K + 16)) * (2 * log 2),
    2 * (K - 2) / (3 * K) * y 1 + -(K - 8) / (3 * K) * y 2 + 2 / (3 * K) * (2 * log 2),
    1 * y 0,
    6 / (K + 4) * y 1 + -3 / (K * (K + 4)) * y 3 + -1 / (K + 4) * y 5 + 6 / (K + 4) * y 6 + -3 /
      (K * (K + 4)) * y 8,
    4 * (5 * K - 4) / (K * (K + 4) * (K + 16)) * y 1 + -15 / (K * (K + 4) * (K + 16)) * y 3 + -(7
      * K - 8) / (K * (K + 4) * (K + 16)) * y 5 + -(K ^ 2 - 30 * K + 32) / (K * (K + 4) * (K +
      16)) * y 6 + 3 / (2 * K * (K + 4) * (K + 16)) * y 7 + 3 * (K - 12) / (2 * K * (K + 4) * (K +
      16)) * y 8 + 3 / (2 * K * (K + 4) * (K + 16)) * y 9 + (K - 8) / (K * (K + 4) * (K + 16)) *
      (2 * log 2),
    4 * y 1 + 4 * y 6,
    24 * (K + 2) / ((K + 4) * (K + 16)) * y 1 + -16 * (K + 1) / (K * (K + 4) * (K + 16)) * y 3 +
      -6 * (K - 4) / ((K + 4) * (K + 16)) * y 5 + 48 * K / ((K + 4) * (K + 16)) * y 6 + (K - 8) /
      (K * (K + 4) * (K + 16)) * y 7 + (K - 26) / ((K + 4) * (K + 16)) * y 8 + (K - 8) / (K * (K +
      4) * (K + 16)) * y 9 + -24 / ((K + 4) * (K + 16)) * (2 * log 2),
    2 * y 5 + -8 * y 6 + -1 * y 8,
    4 * (K - 2) / (K * (K + 4) ^ 2) * y 1 + -2 * (K - 2) / (K ^ 2 * (K + 4) ^ 2) * y 3 + 1 / (K ^
      2 * (K + 4)) * y 4 + 4 / (K * (K + 4) ^ 2) * y 5 + 4 * (K - 2) / (K * (K + 4) ^ 2) * y 6 +
      -2 * (K - 2) / (K ^ 2 * (K + 4) ^ 2) * y 8 + -2 * (K + 3) / (K * (K + 4)) * y 10,
    -2 * (K - 12) / (K * (K + 4)) * y 1 + 4 * (K - 1) / (K ^ 2 * (K + 4)) * y 3 + -1 / K ^ 2 * y 4
      + -6 / (K * (K + 4)) * y 5 + -2 * (K - 12) / (K * (K + 4)) * y 6 + -1 / (K ^ 2 * (K + 4)) *
      y 7 + 4 * (K - 1) / (K ^ 2 * (K + 4)) * y 8 + 4 / K * y 10 + -(K + 2) / (K * (K + 4)) * y 11,
    1 / (2 * K * (K + 4)) * y 0 + -(K ^ 3 - 24 * K ^ 2 - 24 * K + 64) / (3 * K ^ 2 * (K + 4) ^ 3)
      * y 1 + (K + 16) / (6 * K ^ 2 * (K + 4)) * y 2 + -(7 * K + 16) / (K ^ 2 * (K + 4) ^ 3) * y 3
      + -2 / (K ^ 2 * (K + 4) ^ 2) * y 4 + 4 / (K * (K + 4) ^ 3) * y 5 + 6 / (K + 4) ^ 3 * y 6 +
      -1 / (2 * K ^ 2 * (K + 4) ^ 2) * y 7 + -(K ^ 2 + 16 * K + 24) / (2 * K ^ 2 * (K + 4) ^ 3) *
      y 8 + -1 / (2 * K ^ 2 * (K + 4) ^ 2) * y 9 + 1 / (K * (K + 4)) * y 10 + -2 * (K + 1) / (K *
      (K + 4)) * y 12 + -(K - 8) / (3 * K ^ 2 * (K + 4) ^ 2) * (2 * log 2),
    1 * y 5 + -1 / K * y 7 + 4 * y 10 + 1 * y 11,
    12 / (K + 4) * y 1 + (K - 8) / (2 * K * (K + 4)) * y 3 + -1 / (2 * K) * y 4 + -2 / (K + 4) *
      y 5 + 12 / (K + 4) * y 6 + (K - 8) / (2 * K * (K + 4)) * y 8 + 1 * y 10]

/-- The matrix of the system. -/
def sysMat (K : ℝ) : Fin 15 → Fin 15 → ℝ :=
  ![![-(K + 2) / (K * (K + 4)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1 / (2 * K), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2 * (K ^ 2 + 6 * K - 4) / (K * (K + 4) * (K + 16)), -2 * (K + 10) / ((K + 4) * (K + 16)),
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2 * (K - 2) / (3 * K), -(K - 8) / (3 * K), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 6 / (K + 4), 0, -3 / (K * (K + 4)), 0, -1 / (K + 4), 6 / (K + 4), 0, -3 / (K * (K + 4)),
        0, 0, 0, 0, 0, 0],
    ![0, 4 * (5 * K - 4) / (K * (K + 4) * (K + 16)), 0, -15 / (K * (K + 4) * (K + 16)), 0, -(7 * K
        - 8) / (K * (K + 4) * (K + 16)), -(K ^ 2 - 30 * K + 32) / (K * (K + 4) * (K + 16)), 3 / (2
        * K * (K + 4) * (K + 16)), 3 * (K - 12) / (2 * K * (K + 4) * (K + 16)), 3 / (2 * K * (K +
        4) * (K + 16)), 0, 0, 0, 0, 0],
    ![0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 24 * (K + 2) / ((K + 4) * (K + 16)), 0, -16 * (K + 1) / (K * (K + 4) * (K + 16)), 0, -6 *
        (K - 4) / ((K + 4) * (K + 16)), 48 * K / ((K + 4) * (K + 16)), (K - 8) / (K * (K + 4) * (K
        + 16)), (K - 26) / ((K + 4) * (K + 16)), (K - 8) / (K * (K + 4) * (K + 16)), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, -8, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 4 * (K - 2) / (K * (K + 4) ^ 2), 0, -2 * (K - 2) / (K ^ 2 * (K + 4) ^ 2), 1 / (K ^ 2 * (K
        + 4)), 4 / (K * (K + 4) ^ 2), 4 * (K - 2) / (K * (K + 4) ^ 2), 0, -2 * (K - 2) / (K ^ 2 *
        (K + 4) ^ 2), 0, -2 * (K + 3) / (K * (K + 4)), 0, 0, 0, 0],
    ![0, -2 * (K - 12) / (K * (K + 4)), 0, 4 * (K - 1) / (K ^ 2 * (K + 4)), -1 / K ^ 2, -6 / (K *
        (K + 4)), -2 * (K - 12) / (K * (K + 4)), -1 / (K ^ 2 * (K + 4)), 4 * (K - 1) / (K ^ 2 * (K
        + 4)), 0, 4 / K, -(K + 2) / (K * (K + 4)), 0, 0, 0],
    ![1 / (2 * K * (K + 4)), -(K ^ 3 - 24 * K ^ 2 - 24 * K + 64) / (3 * K ^ 2 * (K + 4) ^ 3), (K +
        16) / (6 * K ^ 2 * (K + 4)), -(7 * K + 16) / (K ^ 2 * (K + 4) ^ 3), -2 / (K ^ 2 * (K + 4)
        ^ 2), 4 / (K * (K + 4) ^ 3), 6 / (K + 4) ^ 3, -1 / (2 * K ^ 2 * (K + 4) ^ 2), -(K ^ 2 + 16
        * K + 24) / (2 * K ^ 2 * (K + 4) ^ 3), -1 / (2 * K ^ 2 * (K + 4) ^ 2), 1 / (K * (K + 4)),
        0, -2 * (K + 1) / (K * (K + 4)), 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1 / K, 0, 0, 4, 1, 0, 0, 0],
    ![0, 12 / (K + 4), 0, (K - 8) / (2 * K * (K + 4)), -1 / (2 * K), -2 / (K + 4), 12 / (K + 4),
        0, (K - 8) / (2 * K * (K + 4)), 0, 1, 0, 0, 0, 0]]

/-- The inhomogeneous term of the system. -/
def sysInh (K : ℝ) : Fin 15 → ℝ :=
  ![2 / (K * (K + 4)), 0, -6 / ((K + 4) * (K + 16)) + 4 / (K * (K + 4) * (K + 16)) * (2 * log 2),
    2 / (3 * K) * (2 * log 2), 0, 0, (K - 8) / (K * (K + 4) * (K + 16)) * (2 * log 2), 0, -24 /
    ((K + 4) * (K + 16)) * (2 * log 2), 0, 0, 0, -(K - 8) / (3 * K ^ 2 * (K + 4) ^ 2) * (2 * log
    2), 0, 0]

theorem sysRow_eq (K : ℝ) (y : Fin 15 → ℝ) (i : Fin 15) :
    sysRow K y i = ∑ j, sysMat K i j * y j + sysInh K i := by
  fin_cases i <;> simp [sysRow, sysMat, sysInh, Fin.sum_univ_succ] <;> ring

/-- **The first-order system**, as a statement. It is proved as `Outer.systemStatement` in
NumOuterSystem.lean. -/
def SystemStatement : Prop :=
  ∀ K : ℝ, 0 < K → ∀ i, HasDerivAt (fun x => outer x i) (sysRow K (outer K) i) K

/-- The combination of the fifteen functions that gives the dressed polarization, without the
multiple of `π ^ 2`. -/
def polRow (K : ℝ) (y : Fin 15 → ℝ) : ℝ :=
  (383 * K ^ 2 + 1096 * K - 1888) / (324 * K) * y 0 + -(1667 * K ^ 5 + 50876 * K ^ 4 + 367008 * K
    ^ 3 + 928736 * K ^ 2 + 405632 * K - 789504) / (1944 * K ^ 2 * (K + 4) ^ 2) * y 1 + (K + 16) *
    (1829 * K ^ 2 + 4472 * K - 12336) / (3888 * K ^ 2) * y 2 + (43 * K ^ 4 + 4008 * K ^ 3 + 33224
    * K ^ 2 + 94928 * K + 82112) / (648 * K ^ 2 * (K + 4) ^ 2) * y 3 + -(K - 20) * (97 * K ^ 2 +
    636 * K + 896) / (648 * K ^ 2 * (K + 4)) * y 4 + -(99 * K ^ 5 - 1147 * K ^ 4 - 11923 * K ^ 3 -
    16000 * K ^ 2 + 28400 * K - 6144) / (324 * K ^ 2 * (K + 4) ^ 2) * y 5 + (27 * K ^ 4 - 9563 * K
    ^ 3 - 75012 * K ^ 2 - 140832 * K + 29440) / (324 * K * (K + 4) ^ 2) * y 6 + (396 * K ^ 3 + 511
    * K ^ 2 - 224 * K + 17232) / (1296 * K ^ 2 * (K + 4)) * y 7 + -(1743 * K ^ 4 + 114 * K ^ 3 -
    84472 * K ^ 2 - 250304 * K - 65536) / (1296 * K ^ 2 * (K + 4) ^ 2) * y 8 + -(1829 * K ^ 2 +
    4472 * K - 12336) / (1296 * K ^ 2 * (K + 4)) * y 9 + -2 * (20 * K ^ 2 + 99 * K + 172) / (27 *
    K) * y 10 + -(11 * K ^ 2 + 34 * K + 32) / (36 * K) * y 11 + -2 * (K + 2) * (7 * K ^ 2 + 76 * K
    + 216) / (27 * K) * y 12 + (K ^ 2 - 10) / (18 * K ^ 2) * y 13 + (7 * K ^ 2 + 48 * K - 16) /
    (27 * K ^ 2) * y 14 + (307 * K - 2768) / (864 * K) + -(K - 8) * (1829 * K ^ 2 + 4472 * K -
    12336) / (1944 * K ^ 2 * (K + 4)) * (2 * log 2) + (475 * K ^ 2 + 3072 * K - 1024) / (1728 * K
    ^ 2) * (7 * zeta3)

/-- The coefficient of `π ^ 2` in the dressed polarization. -/
def polPi (K : ℝ) (y : Fin 15 → ℝ) : ℝ := 2 / 3 * (y 0 - 1) / K + 1 / 9

/-- **The dressed polarization in terms of the system**, as a statement. It is proved as
`polarizationStatement` in NumMain.lean. -/
def PolarizationStatement : Prop :=
  ∀ K : ℝ, 0 < K → dressedPol K = polRow K (outer K) + π ^ 2 * polPi K (outer K)

/-- The functions divided by their order at `K = 0`: `(e - log 2) / K`, `y / K` for `n2, n1, nl, v0,
v1, f, b0, sg`, and the other functions unchanged. -/
def scaled (K : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
  ![y 0, (y 1 - log 2) / K, y 2 / K, y 3 / K, y 4 / K, y 5, y 6, y 7 / K, y 8 / K, y 9 / K, y 10,
    y 11, y 12, y 13 / K, y 14 / K]

/-- **The start values**, as a statement: the scaled functions are bounded near `K = 0`, and `u0`
has the limit `7 ζ(3) / 2`. The system determines all other limits. It is proved as
`startStatement` in NumStartStatement.lean. -/
def StartStatement : Prop :=
  (∃ C, ∀ K ∈ Ioc (0 : ℝ) 1, ∀ i, |scaled K (outer K) i| ≤ C) ∧
    Tendsto outU0 (𝓝[>] 0) (𝓝 (7 / 2 * zeta3))

end

end QED.FourLoop.DressedLoop.Num

end
