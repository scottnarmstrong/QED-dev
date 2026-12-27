/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreNear
public import QED.FourLoop.SetThree.Num.ConstantsStart
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Path
public import QED.FourLoop.SetThree.Num.EndRows.Inner
public import QED.FourLoop.SetThree.Num.EndRows.SolConditions
public import QED.FourLoop.SetThree.Num.NumbersStart
public import QED.FourLoop.SetThree.Num.PathEnds
public import QED.FourLoop.SetThree.Num.PathSolves
public import QED.Quadrature.ColumnEnd
public import QED.Quadrature.EndSolSound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group III, decimals: the numbers of the closed system

`NumData.quadrature` is the statement `Quadrature startValue [] v ε` for the closed system with any
finite set of excluded points. The finished parts are put in, and each part that is a computation
with stored numbers is one hypothesis about the stored data `NumData`. No enclosures of the solution
at single points are needed, so the list of the boxes is empty.

## The proof

The functions are `Z i T = 3072 * W i T`, where `W` is the continued solution: `0` to `49` are the
functions of the system, and `50` is the integral with the weight `rho`, divided by `v`.

1. At `T = 4` the solution is `∑ c, x c * column c` with `26` real coefficients. The columns `0` to
   `23` are solutions of the homogeneous system, `24` is the one for the free constant of the
   vertex, and `25` is the stored approximate solution, with `x 25 = 2 ^ (-300)`. The other `25`
   coefficients are unknown. They are the same on both paths.
2. Upwards, with the `51` functions: `4 + 7/16 → 23/4 → 9 → 23 → 40`, in the discs with the centres
   `4`, `59/8`, `16` and `63/2`. Downwards, with the `50` functions: `4 - 7/16 → 9/4 → 13/8 → 3/8`,
   in the discs with the centres `4`, `31/16` and `1`.
3. The conditions of an admitted solution are linear equations for the coefficients: the relation of
   the point `16` at `T = 9`, the two relations of the point `1` at `T = 13/8`, the three start
   values and the row at infinity at `T = 23/4`, the conditions at `T = 40` for `T → ∞`, and the
   conditions at `T = 3/8` for `T → 0`. One of the latter contains the value of the vertex at
   `T = 0`. The conditions at infinity have the chains `c < 4` and the powers `j < 6` of the
   logarithm, those at zero `c < 3` and `j < 4`.
4. An approximate inverse of this system gives bounds of all coefficients. This is the proof that
   the conditions fix the solution.
5. One more condition at `T = 40`, the one with `c = 3` and `j = 0`, contains the limit of the
   integral, the wanted number. It is a linear form of the coefficients, so the system gives its
   value. The number `N` of decimals occurs only in the last test, `System.result`.

## The parts

| part | declaration |
|---|---|
| continuation to `Re T > 0` | `Final.exists_meromorphic` |
| coefficients at `T = 4`, start of both paths | `Final.near_four` |
| the system on the discs | `Continued.solvesOn` |
| start values and row at infinity at every point | `start_const`, `far_const` |
| decimals of the constants | `Constants.startValue_near`, `Constants.total_near` |
| conditions at `T = 40` and `T = 3/8` | `Continued.infinity_row`, `Continued.zero_row` |
| relations of the points `16` and `1` | `sixteen_row`, `one_row_a`, `one_row_b` |
| approximate solutions there | `AtInfinity.solPassed`, `AtZero.solPassed` |
| from conditions to equations | `NearCols.row` |
| the linear system | `SysD.le_bound`, `SysD.form` |

The hypotheses of `NumData.quadrature`, all of them about the stored numbers:

| hypothesis | content |
|---|---|
| `Up`, `Down` | the columns on the two paths |
| `Conditions` | the tests of the equations at `T = 23/4`, `40` and `3/8` |
| `Links` | the panels, the weights and the entries of the rows fit together |
| `System` | the tests of the linear system |
-/

@[expose] public section

open Finset Filter Topology
open QED.TwoLoop.VPUnit (rho)
open QED.Quadrature QED.Quadrature.ComplexPanel
open QED.Quadrature.EndRow (Cert Single)

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (startValue)
open QED.FourLoop.SetThree.Num.Constants (startInt totalInt)
open QED.FourLoop.SetThree.Num.Final (sysRows IsFinal wtUp base4 base4Down disc4 path4 path4Down
  startUnit)
open QED.FourLoop.SetThree.Num.EndRows

/-! ### Equations for the coefficients -/

/-- **An equation for the coefficients** `x` from the numbers `R` of one condition, with the right
side `b` and the error `β`. This is the conclusion of `NearCols.row` for `26` columns. -/
def Equation (R : CondD) (x : ℕ → ℝ) (b β : ℝ) : Prop :=
  |∑ c ∈ range 26, x c * (R.M.getD c 0 : ℤ) - 2 ^ R.r / 2 ^ R.h * b| ≤
    2 ^ R.r / 2 ^ R.h * β + ∑ c ∈ range 26, |x c| * (R.δ.getD c 0 : ℕ)

/-- **A linear relation for the functions themselves** at one point, with an error that is a
multiple of their size in units of the weights `D.u`. -/
def Relation (D : EndD) (R : CondD) (N : ℕ) (Y : ℕ → ℂ) : Prop :=
  ∀ M : ℝ, (∀ i < N, ‖Y i‖ ≤ (D.u.getD i 0 : ℝ) * M) →
    ‖∑ i ∈ range N, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * Y i‖ ≤ R.ε / 2 ^ R.r * M

/-- An equation for the coefficients times `2 ^ σ`. -/
theorem Equation.scale {R : CondD} {x : ℕ → ℝ} {b β : ℝ} (h : Equation R x b β) (σ : ℕ) {y β' : ℝ}
    {M : ℕ → ℤ} {δ : ℕ → ℕ} (hM : ∀ c < 26, M c = R.M.getD c 0) (hδ : ∀ c < 26, R.δ.getD c 0 ≤ δ c)
    (hb : |2 ^ σ * (2 ^ R.r / 2 ^ R.h * b) - y| + 2 ^ σ * (2 ^ R.r / 2 ^ R.h * β) ≤ β') :
    |∑ c ∈ range 26, 2 ^ σ * x c * M c - y| ≤ β' + ∑ c ∈ range 26, |2 ^ σ * x c| * δ c := by
  have hσ : (0 : ℝ) < 2 ^ σ := by positivity
  have e1 : ∑ c ∈ range 26, 2 ^ σ * x c * M c =
      2 ^ σ * ∑ c ∈ range 26, x c * (R.M.getD c 0 : ℤ) := by
    rw [mul_sum]
    exact sum_congr rfl fun c hc => by rw [hM c (mem_range.1 hc)]; ring
  have e2 : 2 ^ σ * ∑ c ∈ range 26, |x c| * ((R.δ.getD c 0 : ℕ) : ℝ) ≤
      ∑ c ∈ range 26, |2 ^ σ * x c| * (δ c : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    have h1 : ((R.δ.getD c 0 : ℕ) : ℝ) ≤ δ c := by exact_mod_cast hδ c (mem_range.1 hc)
    rw [abs_mul, abs_of_pos hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hσ.le
  have h1 := mul_le_mul_of_nonneg_left h hσ.le
  have e3 : 2 ^ σ * ∑ c ∈ range 26, x c * (R.M.getD c 0 : ℤ) - y =
      2 ^ σ * (∑ c ∈ range 26, x c * (R.M.getD c 0 : ℤ) - 2 ^ R.r / 2 ^ R.h * b) +
        (2 ^ σ * (2 ^ R.r / 2 ^ R.h * b) - y) := by ring
  rw [e1, e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hσ]
  linarith

/-- An equation whose right side is known: `q.2.1` is its value up to the error `q.2.2`, and this
error contains the error of the equation. -/
def Good (x : ℕ → ℝ) (q : CondD × ℚ × ℚ) : Prop :=
  ∃ b β : ℝ, Equation q.1 x b β ∧ |b - (q.2.1 : ℚ)| + β ≤ (q.2.2 : ℚ)

/-- The test of the right side of an equation in the units of the linear system. -/
def rhsTest (σ : ℕ) (q : CondD × ℚ × ℚ) (y : ℤ) (β : ℕ) : Bool :=
  decide (|2 ^ σ * (2 ^ q.1.r / 2 ^ q.1.h * q.2.1) - (y : ℚ)| +
    2 ^ σ * (2 ^ q.1.r / 2 ^ q.1.h * q.2.2) ≤ (β : ℚ))

/-- The equation number `k` of the system is the equation `q`. -/
def eqTest (Y : SysD) (σ k : ℕ) (q : CondD × ℚ × ℚ) : Bool :=
  and (allN 26 fun c => and (decide ((Y.M.getD c []).getD k 0 = q.1.M.getD c 0))
    (Nat.ble (q.1.δ.getD c 0) ((Y.δ.getD c []).getD k 0)))
    (rhsTest σ q (Y.b.getD k 0) (Y.β.getD k 0))

theorem Good.holds {x : ℕ → ℝ} {q : CondD × ℚ × ℚ} (h : Good x q) {Y : SysD} {σ k : ℕ}
    (t : eqTest Y σ k q = true) : |∑ c ∈ range 26, 2 ^ σ * x c * ((Y.M.getD c []).getD k 0 : ℤ) -
      (Y.b.getD k 0 : ℤ)| ≤ (Y.β.getD k 0 : ℕ) +
        ∑ c ∈ range 26, |2 ^ σ * x c| * ((Y.δ.getD c []).getD k 0 : ℕ) := by
  obtain ⟨b, β, h, hb⟩ := h
  rw [eqTest, Bool.and_eq_true, rhsTest, decide_eq_true_eq] at t
  obtain ⟨t1, t2⟩ := t
  have t3 (c : ℕ) (hc : c < 26) := by
    have := allN_get t1 c hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have t4 : |2 ^ σ * (2 ^ q.1.r / 2 ^ q.1.h * ((q.2.1 : ℚ) : ℝ)) - (Y.b.getD k 0 : ℤ)| +
      2 ^ σ * (2 ^ q.1.r / 2 ^ q.1.h * ((q.2.2 : ℚ) : ℝ)) ≤ (Y.β.getD k 0 : ℕ) := by
    have := (Rat.cast_le (K := ℝ)).2 t2
    push_cast at this
    exact this
  refine h.scale σ (fun c hc => (t3 c hc).1) (fun c hc => Nat.le_of_ble_eq_true (t3 c hc).2)
    (le_trans ?_ t4)
  set κ : ℝ := 2 ^ σ * (2 ^ q.1.r / 2 ^ q.1.h) with hκ
  have hκ0 : 0 < κ := by positivity
  have e (z : ℝ) : 2 ^ σ * (2 ^ q.1.r / 2 ^ q.1.h * z) = κ * z := by rw [hκ]; ring
  rw [e, e, e, e]
  have h1 : κ * b - (Y.b.getD k 0 : ℤ) =
      (κ * ((q.2.1 : ℚ) : ℝ) - (Y.b.getD k 0 : ℤ)) + κ * (b - ((q.2.1 : ℚ) : ℝ)) := by ring
  have h2 := mul_le_mul_of_nonneg_left hb hκ0.le
  rw [h1]
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul κ, abs_of_pos hκ0]
  linarith

/-! ### The stored data -/

/-- **The stored numbers.** The names of the discs are those of their centres. -/
structure NumData where
  /-- The disc around `59 / 8`. -/
  base59 : Panel
  path59 : List Leg
  /-- The disc around `16`. -/
  base16 : Panel
  path16 : List Leg
  /-- The disc around `63 / 2`. -/
  base63 : Panel
  path63 : List Leg
  disc63 : List Column
  /-- The disc around `31 / 16`. -/
  base31 : Panel
  path31 : List Leg
  /-- The disc around `1`. -/
  base1 : Panel
  path1 : List Leg
  disc1 : List Column
  /-- The errors at `T = 23 / 4`, at `T = 40` and at `T = 3 / 8`. -/
  errUp4 : List ℕ
  errUp : List ℕ
  errDown : List ℕ
  /-- The points with conditions: `T = 23 / 4`, `9`, `13 / 8`, `40` and `3 / 8`. -/
  end4 : EndD
  end9 : EndD
  end13 : EndD
  end40 : EndD
  end38 : EndD
  /-- The relation of the point `16` and the two relations of the point `1`. -/
  row16 : CondD
  row1a : CondD
  row1b : CondD
  /-- The functions `1`, `3`, `6` and the row at infinity. -/
  row1 : CondD
  row3 : CondD
  row6 : CondD
  rowFar : CondD
  /-- The conditions at `T = 40` and at `T = 3 / 8`, with the numbers of the chain and of the power
  of the logarithm. -/
  rowsInf : List (ℕ × ℕ × CondD)
  rowsZero : List (ℕ × ℕ × CondD)
  /-- The condition with the limit of the integral. -/
  rowLast : CondD
  /-- The quotients of the weights at `T = 9`, `13 / 8`, `40` and `3 / 8` and those of the rows. -/
  l16 : ℕ
  l1 : ℕ
  lInf : ℕ
  lZero : ℕ
  /-- The linear system for the coefficients times `2 ^ σ`. -/
  σ : ℕ
  sys : SysD
  /-- The equations of the system, as numbers in the list of all equations. -/
  pick : List ℕ
  /-- The combination of the equations for the last condition, its scale, the error of the condition
  and the error of the result. -/
  g : ℕ
  y : List ℤ
  β₀ : ℕ
  e : ℕ

namespace NumData
variable (D : NumData)

/-! ### The parts that are computations with the stored numbers -/

/-- **The path upwards**, from `T = 4 + 7 / 16` to `T = 40`, with the values at `T = 23 / 4` and the
equation from the relation of the point `16` at `T = 9`. -/
def Up : Prop := ∀ (Z : ℕ → ℂ → ℂ) (x : ℕ → ℝ),
  NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 4) startUnit →
  SolvesOn base4 sysRows 51 path4 Z → SolvesOn D.base59 sysRows 51 D.path59 Z →
  SolvesOn D.base16 sysRows 51 D.path16 Z → SolvesOn D.base63 sysRows 51 D.path63 Z →
  Relation D.end9 D.row16 51 (fun i => Z i 9) →
  NearCols base4 51 disc4 Z x (pnt ⟨1, 0⟩ 1) D.errUp4 ∧ Equation D.row16 x 0 0 ∧
    NearCols D.base63 51 D.disc63 Z x (pnt ⟨1, 0⟩ 1) D.errUp

/-- **The path downwards**, from `T = 4 - 7 / 16` to `T = 3 / 8`, with the equations from the two
relations of the point `1` at `T = 13 / 8`. -/
def Down : Prop := ∀ (Z : ℕ → ℂ → ℂ) (x : ℕ → ℝ),
  NearCols base4Down 50 disc4 Z x (pnt ⟨-1, 0⟩ 4) startUnit →
  SolvesOn base4Down sysRows 50 path4Down Z →
  SolvesOn D.base31 sysRows 50 D.path31 Z → SolvesOn D.base1 sysRows 50 D.path1 Z →
  Relation D.end13 D.row1a 50 (fun i => Z i (13 / 8)) →
  Relation D.end13 D.row1b 50 (fun i => Z i (13 / 8)) →
  Equation D.row1a x 0 0 ∧ Equation D.row1b x 0 0 ∧
    NearCols D.base1 50 D.disc1 Z x (pnt ⟨-1, 0⟩ 1) D.errDown

/-- **The tests of the equations** at `T = 23 / 4`, `T = 40` and `T = 3 / 8`. -/
structure Conditions : Prop where
  passed4 : D.end4.Passed 51 wtUp disc4 1 D.errUp4
  row1 : D.row1.test D.end4 51 26 wtUp D.errUp4 = true
  row3 : D.row3.test D.end4 51 26 wtUp D.errUp4 = true
  row6 : D.row6.test D.end4 51 26 wtUp D.errUp4 = true
  rowFar : D.rowFar.test D.end4 51 26 wtUp D.errUp4 = true
  passed40 : D.end40.Passed 51 D.base63.wt D.disc63 1 D.errUp
  rowsInf : ∀ r ∈ D.rowsInf, r.2.2.test D.end40 51 26 D.base63.wt D.errUp = true
  rowLast : D.rowLast.test D.end40 51 26 D.base63.wt D.errUp = true
  passed38 : D.end38.Passed 50 D.base1.wt D.disc1 (-1) D.errDown
  rowsZero : ∀ r ∈ D.rowsZero, r.2.2.test D.end38 50 26 D.base1.wt D.errDown = true

/-- The point `u` of the disc `B` is the real number `a / b`. -/
def _root_.QED.Quadrature.ComplexPanel.Panel.isAt (B : Panel) (u a : ℤ) (b : ℕ) : Bool :=
  and (and (decide (B.α.im = 0)) (decide (B.η.im = 0))) (and (and (Nat.ble 1 B.m) (Nat.ble 1 b))
    (decide ((B.α.re + B.η.re * u) * b = a * B.m)))

/-- The entries of a condition for a row of the end with the data `C`: the integers `q` of the row,
and the error `l / 2 ^ s` in units of the size, times the denominator `Δ`. -/
def rowLink (C : Cert) (N s l c j : ℕ) (R : CondD) : Bool :=
  and (and (Nat.beq R.r 0) (and (Nat.blt 0 (C.ch c).Δ)
    (Nat.ble (Nat.mul (C.ch c).Δ l) (Nat.mul R.ε (Nat.pow 2 s)))))
    (allN N fun i => decide (R.m.getD i 0 = stairVal 1 (C.qs c j i)))

/-- The condition is the function number `k` itself. -/
def unitLink (k : ℕ) (R : CondD) : Bool :=
  and (Nat.beq R.r 0) (allN 51 fun i => decide (R.m.getD i 0 = if i = k then 1 else 0))

/-- The condition is the row at infinity. -/
def farLink (R : CondD) : Bool := and (Nat.beq R.r 0) (allN 51 fun i =>
  decide (R.m.getD i 0 = if i = 4 then 54 else if i = 5 then -48 else if i = 7 then 1 else 0))

/-- The entries of a relation for one of the rows at the points `1` and `16`: the integers of the
row, and the error `κ * l` in units of the size, where `l` is the quotient of the weights. -/
def innerLink (r : Single) (wt : List ℕ) (N κ l : ℕ) (D : EndD) (R : CondD) : Bool :=
  and (and (Nat.blt 0 (D.u.getD 0 0)) (Nat.ble (Nat.mul κ l) R.ε)) (and
    (allN N fun i => decide (R.m.getD i 0 = rowInt r i))
    (allN 49 fun i => Nat.ble (Nat.mul (D.u.getD (i + 1) 0) (Nat.pow 2 40))
      (Nat.mul l (wt.getD i 0))))

/-- The weights `u` of the conditions are at most `l` times those of the end with the data `C`. -/
def weightLink (C : Cert) (N l : ℕ) (u : List ℕ) : Bool := and (Nat.blt 0 (u.getD 0 0))
  (allN N fun i => Nat.ble (Nat.mul (u.getD i 0) (Nat.pow 2 C.σ)) (Nat.mul l (C.wt.getD i 0)))

/-- **The data fit together**: the panels are in the right half plane, the ends of the paths are
`T = 40` and `T = 3 / 8`, only the column `25` has a known vector, which is the approximate solution
at the end, and the conditions have the entries of the rows at both ends. -/
structure Links : Prop where
  right59 : Final.rightTest D.base59 = true
  right16 : Final.rightTest D.base16 = true
  right63 : Final.rightTest D.base63 = true
  right31 : Final.rightTest D.base31 = true
  right1 : Final.rightTest D.base1 = true
  at40 : D.base63.isAt 1 40 1 = true
  at38 : D.base1.isAt (-1) 3 8 = true
  length63 : D.disc63.length = 26
  length1 : D.disc1.length = 26
  empty4 : D.end4.V = []
  weight4 : ∀ i < 51, 0 < D.end4.u.getD i 0
  empty40 : ∀ c < 25, D.end40.V.getD c [] = []
  empty38 : ∀ c < 25, D.end38.V.getD c [] = []
  ones40 : D.end40.V.getD 25 [] = AtInfinity.solOnes
  ones38 : D.end38.V.getD 25 [] = AtZero.solOnes
  one : unitLink 1 D.row1 = true
  three : unitLink 3 D.row3 = true
  six : unitLink 6 D.row6 = true
  far : farLink D.rowFar = true
  sixteen : innerLink AtSixteen.row AtSixteen.cert.wt 51 (2 ^ 37) D.l16 D.end9 D.row16 = true
  oneA : innerLink AtOne.rowA AtOne.cert.wt 50 (2 ^ 33) D.l1 D.end13 D.row1a = true
  oneB : innerLink AtOne.rowB AtOne.cert.wt 50 (2 ^ 32) D.l1 D.end13 D.row1b = true
  weightInf : weightLink AtInfinity.cert 51 D.lInf D.end40.u = true
  rowsInf : ∀ r ∈ D.rowsInf, r.1 < 4 ∧ r.2.1 < 6 ∧ ¬(r.1 = 3 ∧ r.2.1 = 0) ∧
      rowLink AtInfinity.cert 51 15 D.lInf r.1 r.2.1 r.2.2 = true
  rowLast : rowLink AtInfinity.cert 51 15 D.lInf 3 0 D.rowLast = true
  weightZero : weightLink AtZero.cert 50 D.lZero D.end38.u = true
  rowsZero : ∀ r ∈ D.rowsZero, r.1 < 3 ∧ r.2.1 < 4 ∧
    rowLink AtZero.cert 50 20 D.lZero r.1 r.2.1 r.2.2 = true

/-- At infinity the chain `3` contains the limit of the integral. -/
theorem k_inf : ∀ c < 4, ((AtInfinity.cert.ch c).k = 3 ↔ c = 3) := by decide +kernel

/-- At zero the chain `2` contains the value of the vertex at `T = 0`. -/
theorem k_zero : ∀ c < 3, ((AtZero.cert.ch c).k = 3 ↔ c = 2) := by decide +kernel

/-- The error of a condition at `T = 40`, from the residual of the approximate solution. -/
def errInf (c : ℕ) : ℚ :=
  3072 * (AtInfinity.cert.ch c).Δ * (1 / 2 ^ 288 / 2 ^ 15 + 2 ^ 82 * (1 / 2 ^ 288))

/-- The error of a condition at `T = 3 / 8`, from the residual of the approximate solution. -/
def errZero (c : ℕ) : ℚ :=
  3072 * (AtZero.cert.ch c).Δ * (1 / 2 ^ 289 / 2 ^ 20 + 2 ^ 68 * (1 / 2 ^ 289))

/-- The right side of a condition at `T = 3 / 8`, and its error: one condition contains the value of
the vertex at `T = 0`. -/
def rhsZero (c j : ℕ) : ℚ × ℚ :=
  if c = 2 ∧ j = 0 then
    ((AtZero.cert.ch c).Δ * (totalInt / 2 ^ 330 - AtZero.solLimit / 2 ^ 300),
      (AtZero.cert.ch c).Δ / 2 ^ 330 + errZero c)
  else (0, errZero c)

/-- **The equations for the coefficients** with their right sides, without `x 25 = 2 ^ (-300)`. -/
def eqs : List (CondD × ℚ × ℚ) :=
  ([(D.row16, 0, 0), (D.row1a, 0, 0), (D.row1b, 0, 0),
    (D.row1, (startInt 0 : ℚ) / 2 ^ 330, 1 / 2 ^ 330),
    (D.row3, (startInt 1 : ℚ) / 2 ^ 330, 1 / 2 ^ 330),
    (D.row6, (startInt 2 : ℚ) / 2 ^ 330, 1 / 2 ^ 330), (D.rowFar, 0, 0)] :
      List (CondD × ℚ × ℚ)) ++
  D.rowsInf.map (fun r => (r.2.2, 0, errInf r.1)) ++
  D.rowsZero.map (fun r => (r.2.2, rhsZero r.1 r.2.1))

/-- The factor of the last condition: the condition is this factor times the integral, minus a known
number. -/
def scaleLast : ℚ :=
  2 ^ D.σ * (2 ^ D.rowLast.r / 2 ^ D.rowLast.h) * (3072 * (AtInfinity.cert.ch 3).Δ)

/-- The equation number `k` of the system is a multiple of `x 25 = 2 ^ (-300)`. -/
def vecTest (Y : SysD) (σ k : ℕ) : Bool :=
  and (and (Nat.ble 300 σ)
      (decide (Y.b.getD k 0 = (Y.M.getD 25 []).getD k 0 * 2 ^ (σ - 300))))
    (allN 25 fun c => decide ((Y.M.getD c []).getD k 0 = 0))

/-- The equation number `k` of the system: `pick` says which one it is, with the number `0` for
`x 25 = 2 ^ (-300)` and the number `n + 1` for the equation number `n` of `eqs`. -/
def pickTest (k : ℕ) : Bool :=
  if D.pick.getD k 0 = 0 then vecTest D.sys D.σ k else
    and (Nat.ble (D.pick.getD k 0) D.eqs.length)
      (eqTest D.sys D.σ k (D.eqs.getD (D.pick.getD k 0 - 1) (D.rowFar, 0, 0)))

/-- **The tests of the linear system** and of the result `v` with the error `ε`. -/
structure System (v ε : ℚ) : Prop where
  size : D.sys.C = 26
  eqs : ∀ k < D.sys.K, D.pickTest k = true
  bound : allN D.sys.C D.sys.boundRow = true
  last : 2 ^ D.σ * (2 ^ D.rowLast.r / 2 ^ D.rowLast.h * errInf 3) ≤ (D.β₀ : ℚ)
  form : D.sys.formTest D.g D.y D.rowLast.M D.β₀ D.rowLast.δ D.e = true
  result : |dotZ D.y D.sys.b / 2 ^ D.g / D.scaleLast + AtInfinity.solLimit / (3072 * 2 ^ 300) - v| +
    D.e / 2 ^ D.g / D.scaleLast ≤ ε

/-! ### The proofs -/

theorem isAt_eq {B : Panel} {u a : ℤ} {b : ℕ} (h : B.isAt u a b = true) :
    B.ptC (pnt ⟨u, 0⟩ 1) = a / b := by
  simp only [Panel.isAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have hm : (B.m : ℂ) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (Nat.le_of_ble_eq_true h3)
  have hb : (b : ℂ) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (Nat.le_of_ble_eq_true h4)
  have h6 : ((B.α.re : ℂ) + B.η.re * u) * b = a * B.m := by exact_mod_cast h5
  rw [pnt_int, Panel.ptC, h1, h2, div_eq_div_iff hm hb]
  simpa using h6

theorem disc4_length : disc4.length = 26 := rfl

theorem base4_one : base4.ptC (pnt ⟨1, 0⟩ 1) = (23 / 4 : ℝ) := by
  rw [pnt_int, Panel.ptC, base4, Final.centre]
  push_cast
  norm_num

/-- **A condition at a point without a known vector** gives an equation. -/
theorem equation_unit {B : Panel} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ}
    {D : EndD} {R : CondD} (h : NearCols B 51 Cs Z x (pnt ⟨1, 0⟩ 1) E) (hC : Cs.length = 26)
    (H : D.Passed 51 B.wt Cs 1 E) (hV : D.V = []) (hu : ∀ i < 51, 0 < D.u.getD i 0)
    (hR : R.test D 51 26 B.wt E = true) {b β : ℝ}
    (hb : ‖∑ i ∈ range 51, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * Z i (B.ptC (pnt ⟨1, 0⟩ 1)) -
      b‖ ≤ β) : Equation R x b β := by
  have key := h.row H (R := R) (by rw [hC]; exact hR) (b := b) (β := β) fun M hM => ?_
  · rw [hC] at key; exact key
  · have e (i : ℕ) : ∑ c ∈ range Cs.length, (x c : ℂ) * ((D.V.getD c []).getD i 0 : ℤ) = 0 :=
      sum_eq_zero fun c _ => by rw [hV]; simp
    simp only [e, sub_zero] at hM ⊢
    have hM0 : 0 ≤ M := by
      have h1 := (norm_nonneg _).trans (hM 0 (by norm_num))
      exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hu 0 (by norm_num))
    exact hb.trans (le_add_of_nonneg_left (by positivity))

theorem sum_unit {R : CondD} {k : ℕ} (hk : k < 51) (h : unitLink k R = true) (Y : ℕ → ℂ) :
    ∑ i ∈ range 51, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * Y i = Y k := by
  rw [unitLink, Bool.and_eq_true] at h
  have hr : R.r = 0 := Nat.eq_of_beq_eq_true h.1
  rw [sum_eq_single k (fun i hi hne => ?_) fun h => absurd (mem_range.2 hk) h]
  · rw [of_decide_eq_true (allN_get h.2 k hk), hr]; simp
  · rw [of_decide_eq_true (allN_get h.2 i (mem_range.1 hi)), ite_eq_right hne]; simp

theorem sum_far {R : CondD} (h : farLink R = true) (Y : ℕ → ℂ) :
    ∑ i ∈ range 51, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * Y i =
      54 * Y 4 - 48 * Y 5 + Y 7 := by
  rw [farLink, Bool.and_eq_true] at h
  have hr : R.r = 0 := Nat.eq_of_beq_eq_true h.1
  have e (i : ℕ) (hi : i ∈ range 51) : (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * Y i =
      (if i = 4 then 54 * Y i else 0) + (if i = 5 then -48 * Y i else 0) +
        (if i = 7 then Y i else 0) := by
    rw [of_decide_eq_true (allN_get h.2 i (mem_range.1 hi)), hr]
    by_cases a : i = 4
    · subst a; norm_num
    by_cases b : i = 5
    · subst b; norm_num
    by_cases d : i = 7
    · subst d; norm_num
    simp [a, b, d]
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq',
    ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
    ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
  ring

/-- The known vector of the column `25` at an end is the approximate solution there. -/
theorem sum_ones {V : List (List ℤ)} {l : List ℤ} (hV : ∀ c < 25, V.getD c [] = [])
    (h1 : V.getD 25 [] = l) {x : ℕ → ℝ} (hx : x 25 = (2 ^ 300)⁻¹) (i : ℕ) :
    ∑ c ∈ range 26, (x c : ℂ) * ((V.getD c []).getD i 0 : ℤ) = (l.getD i 0 : ℤ) / 2 ^ 300 := by
  rw [sum_range_succ, sum_eq_zero fun c hc => by rw [hV c (mem_range.1 hc)]; simp, zero_add, h1, hx,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_comm, ← div_eq_mul_inv]

section
variable {S : SysData} {w : ℝ → Fin S.reduction.J → ℝ} {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
  {W : ℕ → ℂ → ℂ}

/-- What the test `rowLink` says. -/
theorem rowLink_iff {C : Cert} {N s l c j : ℕ} {R : CondD} (h : rowLink C N s l c j R = true) :
    R.r = 0 ∧ 0 < (C.ch c).Δ ∧ ((C.ch c).Δ * (l / 2 ^ s) : ℝ) ≤ R.ε ∧
      ∀ i < N, R.m.getD i 0 = stairVal 1 (C.qs c j i) := by
  simp only [rowLink, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, ?_,
    fun i hi => of_decide_eq_true (allN_get h4 i hi)⟩
  have h5 : ((C.ch c).Δ * l : ℝ) ≤ R.ε * 2 ^ s := by exact_mod_cast Nat.le_of_ble_eq_true h3
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact h5

theorem weightLink_iff {C : Cert} {N l : ℕ} {u : List ℕ} (h : weightLink C N l u = true) :
    0 < u.getD 0 0 ∧ ∀ i < N, u.getD i 0 * 2 ^ C.σ ≤ l * C.wt.getD i 0 := by
  rw [weightLink, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, fun i hi => Nat.le_of_ble_eq_true (allN_get h.2 i hi)⟩

/-- **A relation from a row at an inner singular point**, for the functions `3072 * W` at `T`. -/
theorem relation_of_row (hS : IsFinal S) (hW : Continued S F g W) {r : Single} {wt : List ℕ}
    {N κ l : ℕ} (hN : N = 51 ∨ N = 50) {D : EndD} {R : CondD}
    (hL : innerLink r wt N κ l D R = true) (h50 : rowInt r 50 = 0) {T : ℝ} (hT : 0 < T)
    (hs : T ∉ S.sing) (h : ∀ {M : ℝ}, (∀ i < 49, |allFun F g T (i + 1)| ≤
      (wt.getD i 0 : ℝ) / 2 ^ 40 * M) →
        |∑ i ∈ range 50, (rowInt r i : ℝ) * allFun F g T i| ≤ κ * M) :
    Relation D R N fun i => ((3072 : ℝ) : ℂ) * W i T := by
  simp only [innerLink, Bool.and_eq_true] at hL
  obtain ⟨⟨hu0, hε⟩, hm, hu⟩ := hL
  replace hu0 : 0 < D.u.getD 0 0 := Nat.le_of_ble_eq_true hu0
  have hε' : (κ * l : ℝ) ≤ R.ε := by exact_mod_cast Nat.le_of_ble_eq_true hε
  intro M hM
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hM 0 (by omega)))
    (by exact_mod_cast hu0)
  have hY (i : ℕ) (hi : i < 50) : ((3072 : ℝ) : ℂ) * W i T = ((3072 * allFun F g T i : ℝ) : ℂ) := by
    rw [hW.eq_allFun hS hT hs (.inl hi), ← Complex.ofReal_mul]
  have h1 := h (M := l * M / 3072) fun i hi => by
    have h2 : ‖((3072 : ℝ) : ℂ) * W (i + 1) T‖ ≤ _ := hM (i + 1) (by omega)
    rw [hY _ (by omega), Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num)] at h2
    have h3 : (D.u.getD (i + 1) 0 : ℝ) * 2 ^ 40 ≤ l * wt.getD i 0 := by
      exact_mod_cast Nat.le_of_ble_eq_true (allN_get hu i hi)
    have h4 : (D.u.getD (i + 1) 0 : ℝ) ≤ wt.getD i 0 / 2 ^ 40 * l := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (l : ℝ)]; exact h3
    have h5 := h2.trans (mul_le_mul_of_nonneg_right h4 hM0)
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    linarith
  have e1 : ∑ i ∈ range N, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * (((3072 : ℝ) : ℂ) * W i T) =
      ((3072 / 2 ^ R.r * ∑ i ∈ range 50, (rowInt r i : ℝ) * allFun F g T i : ℝ) : ℂ) := by
    have e2 : ∑ i ∈ range 50, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) *
        (((3072 : ℝ) : ℂ) * W i T) =
        ((3072 / 2 ^ R.r * ∑ i ∈ range 50, (rowInt r i : ℝ) * allFun F g T i : ℝ) : ℂ) := by
      rw [mul_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [hY i hi, of_decide_eq_true (allN_get hm i (by omega)), ← Complex.ofReal_mul]
      congr 1; ring
    rcases hN with rfl | rfl
    · rw [sum_range_succ, e2, of_decide_eq_true (allN_get hm 50 (by norm_num)), h50]
      simp
    · exact e2
  rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have e3 : 3072 / 2 ^ R.r * (κ * (l * M / 3072)) = (κ * l) / 2 ^ R.r * M := by ring
  rw [e3]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε' (by positivity)) hM0

/-- **The relation of the point `16`** at `T = 9`. -/
theorem relation_sixteen {D : NumData} (hL : D.Links) (hS : IsFinal S)
    (hF : S.reduction.Admissible w F g) (hW : Continued S F g W) :
    Relation D.end9 D.row16 51 fun i => ((3072 : ℝ) : ℂ) * W i 9 := by
  have h := relation_of_row hS hW (.inl rfl) hL.sixteen rowInt_last.1 (T := 9) (by norm_num)
    (by rw [hS.sing]; norm_num) fun h => by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact sixteen_row hS hF h
  simpa only [Complex.ofReal_ofNat] using h

/-- **The first relation of the point `1`** at `T = 13 / 8`. -/
theorem relation_one_a {D : NumData} (hL : D.Links) (hS : IsFinal S)
    (hF : S.reduction.Admissible w F g) (hW : Continued S F g W) :
    Relation D.end13 D.row1a 50 fun i => ((3072 : ℝ) : ℂ) * W i (13 / 8) := by
  have h := relation_of_row hS hW (.inr rfl) hL.oneA rowInt_last.2.1 (T := 13 / 8) (by norm_num)
    (by rw [hS.sing]; norm_num) fun h => by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact one_row_a hS hF h
  simpa only [Complex.ofReal_ofNat, Complex.ofReal_div] using h

/-- **The second relation of the point `1`** at `T = 13 / 8`. -/
theorem relation_one_b {D : NumData} (hL : D.Links) (hS : IsFinal S)
    (hF : S.reduction.Admissible w F g) (hW : Continued S F g W) :
    Relation D.end13 D.row1b 50 fun i => ((3072 : ℝ) : ℂ) * W i (13 / 8) := by
  have h := relation_of_row hS hW (.inr rfl) hL.oneB rowInt_last.2.2 (T := 13 / 8) (by norm_num)
    (by rw [hS.sing]; norm_num) fun h => by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact one_row_b hS hF h
  simpa only [Complex.ofReal_ofNat, Complex.ofReal_div] using h

/-- The equation from one condition at `T = 40`. -/
theorem equation_inf {D : NumData} (hL : D.Links) (hC : D.Conditions) (hS : IsFinal S)
    (hF : S.reduction.Admissible w F g) (hW : Continued S F g W) {x : ℕ → ℝ}
    (hx : x 25 = (2 ^ 300)⁻¹)
    (h : NearCols D.base63 51 D.disc63 (fun i T => ((3072 : ℝ) : ℂ) * W i T) x (pnt ⟨1, 0⟩ 1)
      D.errUp) {c j : ℕ} (hc : c < 4) (hj : j < 6) {R : CondD}
    (hR : rowLink AtInfinity.cert 51 15 D.lInf c j R = true)
    (ht : R.test D.end40 51 26 D.base63.wt D.errUp = true) :
    Equation R x (3072 * (AtInfinity.cert.ch c).Δ * (if c = 3 ∧ j = 0 then
        (∫ v in Set.Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2))) -
          AtInfinity.solLimit / (3072 * 2 ^ 300) else 0)) (errInf c : ℚ) := by
  obtain ⟨hr, hΔ, hε, hm⟩ := rowLink_iff hR
  obtain ⟨hu0, hu⟩ := weightLink_iff hL.weightInf
  have key := h.row hC.passed40 (R := R) (by rw [hL.length63]; exact ht)
    (b := 3072 * (AtInfinity.cert.ch c).Δ * (if c = 3 ∧ j = 0 then
        (∫ v in Set.Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2))) -
          AtInfinity.solLimit / (3072 * 2 ^ 300) else 0))
    (β := (errInf c : ℚ)) fun M hM => ?_
  · rw [hL.length63] at key; exact key
  rw [hL.length63] at hM ⊢
  have hpt : D.base63.ptC (pnt ⟨1, 0⟩ 1) = 40 := by rw [isAt_eq hL.at40]; norm_num
  simp only [hpt, sum_ones hL.empty40 hL.ones40 hx, Complex.ofReal_ofNat] at hM ⊢
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hM 0 (by norm_num)))
    (by exact_mod_cast hu0)
  have h1 := hW.infinity_row hS hF hc hj (u := fun i => D.end40.u.getD i 0)
    (l := D.lInf) hu0 hu hΔ M hM
  simp only [k_inf c hc] at h1
  rw [hr]
  refine le_trans (le_of_eq ?_) (h1.trans (add_le_add ?_ (le_of_eq ?_)))
  · congr 2
    exact sum_congr rfl fun i hi => by rw [hm i (mem_range.1 hi)]
  · rw [pow_zero, div_one]
    exact mul_le_mul_of_nonneg_right hε hM0
  · simp only [errInf, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one]

/-- The equation from one condition at `T = 3 / 8`. -/
theorem equation_zero {D : NumData} (hL : D.Links) (hC : D.Conditions) (hS : IsFinal S)
    (hF : S.reduction.Admissible w F g) (hW : Continued S F g W) {x : ℕ → ℝ}
    (hx : x 25 = (2 ^ 300)⁻¹)
    (h : NearCols D.base1 50 D.disc1 (fun i T => ((3072 : ℝ) : ℂ) * W i T) x (pnt ⟨-1, 0⟩ 1)
      D.errDown) {c j : ℕ} (hc : c < 3) (hj : j < 4) {R : CondD}
    (hR : rowLink AtZero.cert 50 20 D.lZero c j R = true)
    (ht : R.test D.end38 50 26 D.base1.wt D.errDown = true) :
    Equation R x (3072 * (AtZero.cert.ch c).Δ * (if c = 2 ∧ j = 0 then
        3 * QED.ThreeLoop.a1SixSetE - AtZero.solLimit / (3072 * 2 ^ 300) else 0))
      (errZero c : ℚ) := by
  obtain ⟨hr, hΔ, hε, hm⟩ := rowLink_iff hR
  obtain ⟨hu0, hu⟩ := weightLink_iff hL.weightZero
  have key := h.row hC.passed38 (R := R) (by rw [hL.length1]; exact ht)
    (b := 3072 * (AtZero.cert.ch c).Δ * (if c = 2 ∧ j = 0 then
        3 * QED.ThreeLoop.a1SixSetE - AtZero.solLimit / (3072 * 2 ^ 300) else 0))
    (β := (errZero c : ℚ)) fun M hM => ?_
  · rw [hL.length1] at key; exact key
  rw [hL.length1] at hM ⊢
  have hpt : D.base1.ptC (pnt ⟨-1, 0⟩ 1) = 3 / 8 := by rw [isAt_eq hL.at38]; norm_num
  simp only [hpt, sum_ones hL.empty38 hL.ones38 hx, Complex.ofReal_ofNat] at hM ⊢
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hM 0 (by norm_num)))
    (by exact_mod_cast hu0)
  have h1 := hW.zero_row hS hF hc hj (u := fun i => D.end38.u.getD i 0)
    (l := D.lZero) hu0 hu hΔ M hM
  simp only [k_zero c hc] at h1
  rw [hr]
  refine le_trans (le_of_eq ?_) (h1.trans (add_le_add ?_ (le_of_eq ?_)))
  · congr 2
    exact sum_congr rfl fun i hi => by rw [hm i (mem_range.1 hi)]
  · rw [pow_zero, div_one]
    exact mul_le_mul_of_nonneg_right hε hM0
  · simp only [errZero, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one]

end

/-! ### The linear system -/

/-- The picked equations are the linear system for the coefficients times `2 ^ σ`. -/
theorem holds {D : NumData} {v ε : ℚ} (hs : D.System v ε) {x : ℕ → ℝ}
    (hx : x 25 = (2 ^ 300)⁻¹) (h : ∀ q ∈ D.eqs, Good x q) : D.sys.Holds fun c => 2 ^ D.σ * x c := by
  intro k hk
  rw [hs.size]
  have ht := hs.eqs k hk
  rw [pickTest] at ht
  by_cases h0 : D.pick.getD k 0 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), vecTest, Bool.and_eq_true, Bool.and_eq_true] at ht
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    replace h1 := Nat.le_of_ble_eq_true h1
    have e : ∑ c ∈ range 26, 2 ^ D.σ * x c * (((D.sys.M.getD c []).getD k 0 : ℤ) : ℝ) =
        ((D.sys.b.getD k 0 : ℤ) : ℝ) := by
      have e2 : (2 : ℝ) ^ D.σ * (2 ^ 300)⁻¹ = 2 ^ (D.σ - 300) := by
        rw [← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel h1]
      rw [sum_range_succ, sum_eq_zero fun c hc => by
        rw [of_decide_eq_true (allN_get h3 c (mem_range.1 hc)), Int.cast_zero, mul_zero], zero_add,
        hx, e2, of_decide_eq_true h2, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_comm]
    rw [e, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right h0, Bool.and_eq_true] at ht
    have hk' : D.pick.getD k 0 - 1 < D.eqs.length := by
      have := Nat.le_of_ble_eq_true ht.1
      omega
    refine (h _ ?_).holds ht.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.getElem_mem hk'

/-- **The value of the last condition** from the linear system: an equation for `rowLast` with the
factor `3072 Δ` and the number `I` gives the value of `I`. -/
theorem result_le {D : NumData} {v ε : ℚ} (hs : D.System v ε) {x : ℕ → ℝ}
    (hx : x 25 = (2 ^ 300)⁻¹) (h : ∀ q ∈ D.eqs, Good x q) (hΔ : 0 < (AtInfinity.cert.ch 3).Δ)
    {I : ℝ} (hI : Equation D.rowLast x
      (3072 * (AtInfinity.cert.ch 3).Δ * (I - AtInfinity.solLimit / (3072 * 2 ^ 300)))
      (errInf 3 : ℚ)) : |I - v| ≤ ε := by
  have hC := hs.size
  have hsys := holds hs hx h
  have h1 := (Rat.cast_le (K := ℝ)).2 hs.last
  push_cast at h1
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = AtInfinity.solLimit / (3072 * 2 ^ 300) := ⟨_, rfl⟩
  rw [← hz] at hI
  have h2 := hI.scale D.σ (y := (D.scaleLast : ℚ) * (I - z)) (β' := D.β₀)
    (M := fun c => D.rowLast.M.getD c 0) (δ := fun c => D.rowLast.δ.getD c 0) (fun _ _ => rfl)
    (fun _ _ => le_rfl) (by
      have e : (2 : ℝ) ^ D.σ * (2 ^ D.rowLast.r / 2 ^ D.rowLast.h *
          (3072 * (AtInfinity.cert.ch 3).Δ * (I - z))) - (D.scaleLast : ℚ) * (I - z) = 0 := by
        simp only [scaleLast, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
          Rat.cast_ofNat]
        ring
      rw [e, abs_zero, zero_add]
      exact h1)
  have h3 := D.sys.form hsys (D.sys.le_bound hsys hs.bound) (by rw [hC]; exact h2) hs.form
  have hκ : (0 : ℝ) < (D.scaleLast : ℚ) := by
    have : (0 : ℝ) < (AtInfinity.cert.ch 3).Δ := by exact_mod_cast hΔ
    rw [scaleLast]; push_cast; positivity
  have h4 := (Rat.cast_le (K := ℝ)).2 hs.result
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_abs, Rat.cast_pow,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat, ← hz] at h4
  set κ : ℝ := ((D.scaleLast : ℚ) : ℝ)
  set d : ℝ := dotZ D.y D.sys.b / 2 ^ D.g
  have e : I - v = (κ * (I - z) - d) / κ + (d / κ + z - v) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans ((add_comm _ _).trans_le h4))
  rw [abs_div, abs_of_pos hκ]
  exact div_le_div_of_nonneg_right h3 hκ.le

/-! ### The final theorem -/

theorem good_zero {R : CondD} {x : ℕ → ℝ} (h : Equation R x 0 0) : Good x (R, 0, 0) :=
  ⟨0, 0, h, by simp⟩

/-- The equation from a start value. -/
theorem good_start {D : NumData} {S : Finset ℝ} {F : ℝ → Fin (dataOf S).n → ℝ} {g : ℝ → ℝ}
    {W : ℕ → ℂ → ℂ} (hF : (system S).Admissible startValue F g) (hW : Continued (dataOf S) F g W)
    (hC : D.Conditions) (hL : D.Links) {x : ℕ → ℝ}
    (h : NearCols base4 51 disc4 (fun i T => ((3072 : ℝ) : ℂ) * W i T) x
      (pnt ⟨1, 0⟩ 1) D.errUp4) (j : Fin 3) {R : CondD} (hR : unitLink (startFun j) R = true)
    (ht : R.test D.end4 51 26 wtUp D.errUp4 = true) :
    Good x (R, (startInt j : ℚ) / 2 ^ 330, 1 / 2 ^ 330) := by
  have hj : startFun j < 51 := by fin_cases j <;> decide
  refine ⟨3072 * startValue (23 / 4) j, 0, equation_unit h disc4_length hC.passed4 hL.empty4
    hL.weight4 ht ?_, ?_⟩
  · rw [sum_unit hj hR, base4_one, start_const hF hW j (by norm_num) (by
      change _ ∉ ({1, 4, 16} : Finset ℝ); norm_num)]
    push_cast
    simp
  · have h1 := Constants.startValue_near (23 / 4) j
    have e (a n q : ℝ) (hq : 0 < q) (h : |q * a - n| ≤ 1) : |a - n / q| + 0 ≤ 1 / q := by
      have : a - n / q = (q * a - n) / q := by field_simp
      rw [this, abs_div, abs_of_pos hq, add_zero]
      exact div_le_div_of_nonneg_right h hq.le
    have h2 := e _ _ _ (by positivity) h1
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
    exact h2

/-- **The equations of an admitted solution** on both paths. -/
theorem good_eqs {D : NumData} (hC : D.Conditions) (hL : D.Links)
    {S : Finset ℝ} {F : ℝ → Fin (dataOf S).n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}
    (hF : (system S).Admissible startValue F g) (hW : Continued (dataOf S) F g W) {x : ℕ → ℝ}
    (hx : x 25 = (2 ^ 300)⁻¹) (h16 : Equation D.row16 x 0 0) (h1a : Equation D.row1a x 0 0)
    (h1b : Equation D.row1b x 0 0)
    (h4 : NearCols base4 51 disc4 (fun i T => ((3072 : ℝ) : ℂ) * W i T) x
      (pnt ⟨1, 0⟩ 1) D.errUp4)
    (h40 : NearCols D.base63 51 D.disc63 (fun i T => ((3072 : ℝ) : ℂ) * W i T) x (pnt ⟨1, 0⟩ 1)
      D.errUp)
    (h38 : NearCols D.base1 50 D.disc1 (fun i T => ((3072 : ℝ) : ℂ) * W i T) x (pnt ⟨-1, 0⟩ 1)
      D.errDown) : ∀ q ∈ D.eqs, Good x q := by
  have hS := isFinal_dataOf S
  intro q hq
  simp only [eqs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
  · exact good_zero h16
  · exact good_zero h1a
  · exact good_zero h1b
  · exact good_start hF hW hC hL h4 0 hL.one hC.row1
  · exact good_start hF hW hC hL h4 1 hL.three hC.row3
  · exact good_start hF hW hC hL h4 2 hL.six hC.row6
  · refine good_zero (equation_unit h4 disc4_length hC.passed4 hL.empty4 hL.weight4 hC.rowFar ?_)
    have h1 := far_const hF hW (T := 23 / 4) (by norm_num) (by
      change _ ∉ ({1, 4, 16} : Finset ℝ); norm_num)
    rw [sum_far hL.far, base4_one, Complex.ofReal_zero, sub_zero]
    refine le_of_eq (norm_eq_zero.2 ?_)
    linear_combination ((3072 : ℝ) : ℂ) * h1
  · obtain ⟨h1, h2, h3, h5⟩ := hL.rowsInf r hr
    refine ⟨_, _, equation_inf hL hC hS hF hW hx h40 h1 h2 h5 (hC.rowsInf r hr), ?_⟩
    rw [ite_eq_right h3]
    simp
  · obtain ⟨h1, h2, h5⟩ := hL.rowsZero r hr
    refine ⟨_, _, equation_zero hL hC hS hF hW hx h38 h1 h2 h5 (hC.rowsZero r hr), ?_⟩
    by_cases h3 : r.1 = 2 ∧ r.2.1 = 0
    · rw [rhsZero, ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      have h4 := Constants.total_near
      have hΔ : (0 : ℝ) ≤ (AtZero.cert.ch r.1).Δ := Nat.cast_nonneg _
      have e (Δ a n z p q : ℝ) (hΔ : 0 ≤ Δ) (hp : 0 < p) (hq : 0 < q)
          (h : |q * (3072 * a) - n| ≤ 1) :
          |3072 * Δ * (a - z / (3072 * p)) - Δ * (n / q - z / p)| ≤ Δ / q := by
        have : 3072 * Δ * (a - z / (3072 * p)) - Δ * (n / q - z / p) =
            Δ / q * (q * (3072 * a) - n) := by field_simp; ring
        rw [this, abs_mul, abs_of_nonneg (div_nonneg hΔ hq.le)]
        exact mul_le_of_le_one_right (div_nonneg hΔ hq.le) h
      have h6 := e _ _ _ AtZero.solLimit (2 ^ 300) _ hΔ (by positivity) (by positivity) h4
      simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
      exact add_le_add_left h6 _
    · rw [rhsZero, ite_eq_right h3, ite_eq_right h3]
      simp

/-- **The numbers of the closed system.** The integral of an admitted solution is `v` up to `ε`, for
each finite set `S` of excluded points. The conditions of an admitted solution fix its `25` free
coefficients at `T = 4`: they are equations with an approximate inverse, `System.bound`. -/
theorem quadrature_of (D : NumData) (hup : D.Up) (hdown : D.Down)
    (hC : D.Conditions) (hL : D.Links) {v ε : ℚ} (hs : D.System v ε) (S : Finset ℝ) :
    (system S).Quadrature startValue [] v ε := by
  intro F g hF _
  have hS := isFinal_dataOf S
  obtain ⟨W, hW⟩ := Final.exists_meromorphic hS hF
  obtain ⟨x, hx, up0, down0⟩ :=
    Final.near_four hS hW (t := 3072) (by norm_num) ((2 ^ 300 : ℝ)⁻¹)
  obtain ⟨h4, h5, h40⟩ := hup _ _ up0 (hW.solvesOn hS 3072 rfl (.inl rfl) _)
    (hW.solvesOn hS 3072 hL.right59 (.inl rfl) _) (hW.solvesOn hS 3072 hL.right16 (.inl rfl) _)
    (hW.solvesOn hS 3072 hL.right63 (.inl rfl) _) (relation_sixteen hL hS hF hW)
  obtain ⟨h6, h7, h38⟩ := hdown _ _ down0 (hW.solvesOn hS 3072 rfl (.inr rfl) _)
    (hW.solvesOn hS 3072 hL.right31 (.inr rfl) _) (hW.solvesOn hS 3072 hL.right1 (.inr rfl) _)
    (relation_one_a hL hS hF hW) (relation_one_b hL hS hF hW)
  have h8 := equation_inf hL hC hS hF hW hx h40 (c := 3) (by norm_num) (j := 0) (by norm_num)
    hL.rowLast hC.rowLast
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)] at h8
  exact result_le hs hx (good_eqs hC hL hF hW hx h5 h6 h7 h4 h40 h38)
    (rowLink_iff hL.rowLast).2.1 h8

/-- **The numbers with `N` decimals**, in the form for the coefficient of group III. -/
theorem quadrature (D : NumData) (hup : D.Up) (hdown : D.Down)
    (hC : D.Conditions) (hL : D.Links) {v : ℚ} {N : ℕ} (hs : D.System v (1 / 10 ^ N))
    (S : Finset ℝ) : (system S).Quadrature startValue [] v (10 ^ (-(N : ℤ))) := by
  have h := D.quadrature_of hup hdown hC hL hs S
  have e : (((1 / 10 ^ N : ℚ)) : ℝ) = 10 ^ (-(N : ℤ)) := by
    push_cast; rw [zpow_neg, zpow_natCast, one_div]
  rwa [e] at h

end NumData

end QED.FourLoop.SetThree.Num
end
