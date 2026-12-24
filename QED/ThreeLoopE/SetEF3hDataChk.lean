/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hDataVal
public import QED.ThreeLoopE.SetEThmRF3hDat
import Mathlib.Tactic.IntervalCases

/-! # The data of f3h: the kernel checks against the expressions of `SetEThmRF3hSrc` -/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3h.R

open ThmR ThmR.Ex

/-- The atoms of a term with the pair `j`, as expressions. -/
def atE (j a : ℕ) : Ex :=
  if a = 6 + 2 * j then c 2 * v 4 else if a = 7 + 2 * j then v 5 else
    [c 2 * v 0, v 1, c 2 * v 2, v 3, v 6, v 7].getD a (v 10)

/-- A numerator of the data as an expression. -/
def numE (j : ℕ) (l : List (List ℤ × List (ℕ × ℕ))) : Ex :=
  bal 10 (l.map fun m => xPoly m.1 * m.2.foldr (fun p e => pw (atE j p.1) p.2 * e) (c 1))

/-- The number of the pair, the pair and the shells of the term `k`. -/
def kd (k : ℕ) : ℕ × (Bool × Bool) × Bool × Bool :=
  let x := kinds.getD k default
  (x.1, bts.getD x.1 default, x.2)

/-- The check of one numerator. -/
noncomputable def numOK (k : ℕ) : Bool :=
  ((data.tm k).num.all fun m => m.2.all fun p =>
    p.1 < 6 || p.1 == 6 + 2 * (kd k).1 || p.1 == 7 + 2 * (kd k).1) &&
  exZ (numE (kd k).1 (data.tm k).num -
    yNum (kd k).2.1.1 (kd k).2.1.2 (kd k).2.2.1 (kd k).2.2.2)

theorem numOK_0 : numOK 0 = true := by decide +kernel
theorem numOK_1 : numOK 1 = true := by decide +kernel
theorem numOK_2 : numOK 2 = true := by decide +kernel
theorem numOK_3 : numOK 3 = true := by decide +kernel
theorem numOK_4 : numOK 4 = true := by decide +kernel
theorem numOK_5 : numOK 5 = true := by decide +kernel
theorem numOK_6 : numOK 6 = true := by decide +kernel
theorem numOK_7 : numOK 7 = true := by decide +kernel
theorem numOK_8 : numOK 8 = true := by decide +kernel

theorem numOK_all : ∀ k < 9, numOK k = true := by
  intro k hk
  interval_cases k
  exacts [numOK_0, numOK_1, numOK_2, numOK_3, numOK_4, numOK_5, numOK_6, numOK_7, numOK_8]

theorem geoP : data.P = polys.map col := by decide +kernel
theorem geoA : data.atoms = atoms.map fun a => (col a.1, a.2) := by decide +kernel
theorem geoN : data.nu = [1, 1, 1, 4, 2, 2] := by decide +kernel

/-- The `U` and the exponents of the terms. -/
theorem geoT : (data.terms.map fun X => (X.u, X.ex)) = (List.range 9).map fun k =>
    (4 * (kd k).1, [(4 * (kd k).1 + 2, 4 * (kd k).1 + 3),
      if (kd k).2.2.1 then (18, 16) else (20, 22),
      if (kd k).2.2.2 then (19, 17) else (21, 22)]) := by
  decide +kernel

end QED.ThreeLoopE.SetEF3h.R
