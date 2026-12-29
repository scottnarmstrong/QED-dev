/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.MatrixEntries
public import QED.FourLoop.GroupV.@@NS@@.PathBoundTrees
public import QED.FourLoop.GroupV.@@NS@@.PathEnds
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.AtInfinity
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.Bounds
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.Derivatives
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.Limit
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.Row
public import QED.FourLoop.GroupV.@@NS@@.RowChange
@@if real@@
public import QED.FourLoop.Passage.RowToRealLimit
@@fi@@

/-!
# The row for `t > 1` from `t = 1` to infinity

`tests` collects all data and all tests of the row: its legs and joints, the change from the
functions of the path, the bounds, the sum of the errors, and the limit at infinity. There is no
hypothesis about the numbers left. The bounds of the functions of the path have the form of
`boundedOnLeg_after_one` and `boundedFrom_after_one`.

@@if real@@
The limit of the row is a combination of the limits of the functions of the path. These limits are
real numbers that are known up to an error. `abs_limit_sub_le` shows that the limit of the row is
within `limitError` of `limitValue`, if the limits of the functions with a weight are within
`infinityError` of the numbers `infinityCentre`.
@@else@@
The row gives a combination of the limits of the functions of the path. Only the limit of the
@@constant_name@@ has a weight that is not zero, and `sum_pathWeight` shows that the limit of the row is
`limitValue`.
@@fi@@
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.RowAbove

open Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### The bounds and the errors -/

/-- The bound of the function `j` on the leg `k`, from the list of the numbers. -/
theorem b_row (k j : ℕ) : row.b k j =
    ((functionBounds.getD k []).getD j 0 : ℚ) / ((2 ^ boundExponent : ℕ) : ℚ) := by
  rw [Stored.b, Nat.cast_pow]
  rfl

/-- The bounds of the functions of the row on a leg, from the test `legBoundTest`. -/
theorem sum_taylorBound_le_of_test {k u v : ℕ} (hv : 0 < v)
    (h : legBoundTest pathBounds u v (2 ^ boundExponent) functionMatrix
      (functionBounds.getD k []) = true)
    (h₀ : 0 ≤ row.x k) (h₁ : row.x k ≤ (u : ℚ) / v) (h₂ : row.x (k + 1) = (u : ℚ) / v)
    (j : Fin size) :
    ∑ i, taylorBound (functions.S j i) (row.x k) (row.x (k + 1)) *
      (fnBnd (pathFunction i) * row.x (k + 1) ^ numPow (pathFunction i)) ≤ row.b k j := by
  have h3 := legBoundTest_sound (n := @@NF@@) h hv (by decide) h₀ h₁ j
  rw [b_row, h₂]
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) h3
  rw [ITree.boundAt, pathBounds_above]
  rfl

/-- **The bounds of the functions of the row** on the finite legs. -/
theorem sum_taylorBound_le : ∀ k < row.K, ∀ j : Fin size,
    ∑ i, taylorBound (functions.S j i) (row.x k) (row.x (k + 1)) *
      (fnBnd (pathFunction i) * row.x (k + 1) ^ numPow (pathFunction i)) ≤ row.b k j := by
  intro k hk
  have hk : k < @@last@@ := hk
  interval_cases k
@@leg_cases@@

/-- **The bounds of the functions of the row** on the last leg. -/
theorem sum_abs_constEntry_le (j : Fin size) :
    ∑ i : Fin @@NF@@, |constEntry functionMatrix j i| * (fnBnd (pathFunction i) : ℚ) ≤
      row.b row.K j := by
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_)
    (le_of_le_of_eq (farBoundTest_sound (n := @@NF@@) legBounds@@last@@ (by decide) j) (b_row @@last@@ j).symm)
  rw [pathBounds_above]

/-- **The sum of the errors of the row.** -/
theorem totalQ_row_le : row.totalQ size ≤ errorBound :=
  le_of_eq_of_le (SameNum.totalQ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ size) totalQ_le_errorBound

/-! ### The functions at infinity -/

/-- The rates of the functions of the path in a function of the row are at least the rate of that
function, and the limits of these functions are zero, if the row does not use the limit. -/
theorem rates_test : ((List.range size).all fun j => (functionMatrix.getD j []).all fun e =>
    decide (functionExponents.get j ≤ bif fnCst (pathFunctionList.getD e.1 0) then 1000000
      else fnRate (pathFunctionList.getD e.1 0)) &&
      (limits.get j || !fnCst (pathFunctionList.getD e.1 0))) = true := by
  decide +kernel

/-- The rates and the limits of the functions of the path in the function `j` of the row. -/
theorem rate_le (j : Fin size) (i : Fin @@NF@@) (h : constEntry functionMatrix j i ≠ 0) :
    functionExponents.get j ≤ sizesAtInfinity.q i ∧
      (limits.get j = false → sizesAtInfinity.known i = some 0) := by
  obtain ⟨e, he, h1, -⟩ := exists_mem_of_constEntry_ne_zero h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 rates_test j (List.mem_range.2 j.2)) e he
  rw [h1] at h2
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
  refine ⟨of_decide_eq_true h3, fun h5 => ?_⟩
  rw [h5, Bool.false_or, Bool.not_eq_true'] at h4
  change (bif fnCst (pathFunction i) then _ else some 0) = some 0
  rw [show fnCst (pathFunction i) = false from h4, Bool.cond_false]

/-- The further rows that the row uses are among those with a certificate. -/
theorem lt_of_lt_length_used {a : ℕ} (ha : a < further.used.length) : a < derivativeRows.n :=
  (ha.trans_eq length_used).trans_le (by decide +kernel)

/-- The function of the path and the number of the derivatives in the further row `a`. -/
def furtherIndex (a : Fin further.used.length) : Fin @@NF@@ × ℕ :=
  (⟨derivativeRows.index a, DerivativeRows.index_lt numbers_test (lt_of_lt_length_used a.2)⟩,
    derivativeRows.order a)

/-- The orders of the derivatives and their rates at infinity. -/
theorem furtherExponents_test : ∀ a : Fin further.used.length, (furtherIndex a).2 ≤ 4 ∧
    furtherExponents.get a ≤ sizesAtInfinity.pow (furtherIndex a).1 (furtherIndex a).2 := by
  decide +kernel

/-! ### The limit at infinity -/

/-- The weight of the limit of the function `j` of the row. -/
def limitWeight (j : ℕ) : ℚ := limitWeights.get j / (@@end@@.den * 2 ^ @@block@@.P *
  @@Q@@ ^ (@@block@@.L.D + (@@block@@.L.U.get j).a) * @@R@@ ^ @@d@@)

/-- The weight of the limit of the function `i` of the path. -/
def pathWeight (i : ℕ) : ℚ := (((List.range size).filter fun j => limits.get j).map fun j =>
  limitWeight j * constEntry functionMatrix j i).sum

/-- The weight as a sum over all functions of the row. -/
theorem sum_farCon (i : Fin @@NF@@) : ∑ j : Fin size, (if limits.get j then
    farCon ((row.far.map Prod.fst).zip [@@ends@@]) @@R@@ @@Q@@ @@M@@ @@d@@ further.used
      (fun j => .bd (functionExponents.get j) 16) limits.get j * constEntry functionMatrix j i
      else 0) = pathWeight i := by
  have h1 (j : Fin size) : (if limits.get j then
      farCon ((row.far.map Prod.fst).zip [@@ends@@]) @@R@@ @@Q@@ @@M@@ @@d@@ further.used
        (fun j => .bd (functionExponents.get j) 16) limits.get j * constEntry functionMatrix j i
        else 0) = if limits.get j then limitWeight j * constEntry functionMatrix j i else 0 := by
    split_ifs
    · exact congrArg (· * constEntry functionMatrix j i) (farCon_eq j j.2)
    · rfl
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => if limits.get j then
    limitWeight j * constEntry functionMatrix j i else 0) size, ← sum_filter, pathWeight,
    ← List.sum_toFinset _ (List.nodup_range.filter _)]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp

@@if exact@@
/-- The constant functions of the path except the @@constant_name@@ have the weight zero. -/
theorem pathWeight_eq_zero : ∀ i : Fin @@NF@@, sizesAtInfinity.known i = none →
    pathWeight i = 0 := by
  have h : ∀ i : Fin @@NF@@, (fnCst (pathFunction i) && !Nat.beq (pathFunction i) @@constant@@) = true →
      pathWeight i = 0 := by
    decide +kernel
  intro i h1
  refine h i ?_
  change (bif fnCst (pathFunction i) then (bif Nat.beq (pathFunction i) @@constant@@ then some (@@value@@)
    else none) else some (0 : ℚ)) = none at h1
  cases h2 : fnCst (pathFunction i) <;> cases h3 : Nat.beq (pathFunction i) @@constant@@ <;>
    simp_all

@@fi@@
/-! ### The row -/

/-- **All data and all tests of the row for `t > 1`.** -/
@@if real@@
def tests : RowToRealLimitTests pathValue functions (fun i t => (pathLead i).aeval t)
@@else@@
def tests : RowToInfinityTests pathValue functions (fun i t => (pathLead i).aeval t)
@@fi@@
    (fun i j t => (pathCoefficient i j).aeval t) exceptionalPoints sizesAtInfinity
    (fun k i => fnBnd (pathFunction i) * row.x (k + 1) ^ numPow (pathFunction i))
    (fun i => numPow (pathFunction i)) (fun i => fnBnd (pathFunction i)) where
  ε := errorBound
  change := RowAbove.isChange rfl row_sys rfl
  legs := checkedOffFinite
  err := decide_eq_true totalQ_row_le
  first := by
    change ((row.x 0 : ℚ) : ℝ) = 1
    rw [show row.x 0 = 1 by decide +kernel, Rat.cast_one]
  hB := sum_taylorBound_le
  c j i := constEntry functionMatrix j i
  one := (by decide +kernel : (1 : ℚ) ≤ row.x @@last@@)
  hS := storedMatrix_eq_C isConstant_functionMatrix
  hA j i h := by
    have h1 := farExponentTest_sound farExponents_ok j i h
    rwa [pathBounds_above] at h1
  hB' := sum_abs_constEntry_le
  Es := [@@ends@@]
  R := @@R@@
  Q := @@Q@@
  M := @@M@@
  d := @@d@@
  P := functionExponents.get
  con := limits.get
  hP j i h := (rate_le j i h).1
  hcon j h1 i h2 := (rate_le j i h2).2 h1
  Xs := further.used
  ix := furtherIndex
  order a := (furtherExponents_test a).1
  cert a := (getElem_used a a.2).symm ▸ certificate rfl row_sys rfl a (lt_of_lt_length_used a.2)
  T := furtherExponents.get
  hT a := (furtherExponents_test a).2
  len := rfl
  hR := one_pos
  hQ := by norm_num
  fin := row_sys.symm ▸ farCon_atInfinity
@@if exact@@
  w i := pathWeight i
  hw := sum_farCon
  hw0 := pathWeight_eq_zero
@@fi@@

@@if real@@
/-- The weight of the limit of the function `i` of the path in the row. -/
theorem weight_tests (i : Fin @@NF@@) : tests.weight i = pathWeight i := sum_farCon i

/-- **The test of the limit at infinity.** The errors of the limits of the functions of the path,
with their weights, and the distance of the sum of the numbers `infinityCentre` from `limitValue`
are together at most `limitError`. -/
theorem limitError_test : ∑ i : Fin @@NF@@, |pathWeight i| * infinityError i +
    |∑ i : Fin @@NF@@, pathWeight i * infinityCentre i - limitValue| ≤ limitError := by
  decide +kernel

/-- **The limit of the row at infinity** is within `limitError` of `limitValue`. The hypothesis `hv`
says that the limits of the functions of the path with a weight are within `infinityError` of the
numbers `infinityCentre`. -/
theorem abs_limit_sub_le (hG : Solution (fun i t => (pathLead i).aeval t)
      (fun i j t => (pathCoefficient i j).aeval t) pathValue)
    (hc : Coeffs (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      exceptionalPoints)
    (near : ∀ k < row.K, BoundedOnLeg pathValue (fun _ => 0)
      (fun i => fnBnd (pathFunction i) * row.x (k + 1) ^ numPow (pathFunction i)) (row.x k)
      (row.x (k + 1)))
    (far : BoundedFrom pathValue (fun i => numPow (pathFunction i))
      (fun i => fnBnd (pathFunction i)) (row.x row.K))
    (hv : ∀ i : Fin @@NF@@, pathWeight i ≠ 0 →
      |sizesAtInfinity.v i - infinityCentre i| ≤ infinityError i) :
    |(tests.row hG hc near far).limit - limitValue| ≤ limitError := by
  refine tests.abs_limit_sub_le hG hc near far (w := fun i => pathWeight i) (η := fun _ => 0)
    (q := fun i => infinityCentre i) (ρ := fun i => infinityError i)
    (fun i => by rw [weight_tests, sub_self, abs_zero])
    (fun i h => hv i (h.resolve_right fun h => h rfl)) ?_
  simpa only [zero_mul, add_zero] using limitError_test
@@else@@
/-- **The limit of the row at infinity.** -/
theorem sum_pathWeight :
    ∑ i, tests.w i * (sizesAtInfinity.known i).getD 0 = limitValue := by
  decide +kernel
@@fi@@

end

end QED.FourLoop.GroupV.@@NS@@.RowAbove
