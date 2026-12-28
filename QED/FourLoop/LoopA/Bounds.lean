/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Functions
import QED.FourLoop.LoopA.BoundTable
import QED.FourLoop.LoopA.DropLoop
import QED.FourLoop.LoopA.Tadpole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Explicit bounds of the 57 functions

* `bB`: the bounds;
* `abs_fn_le`: **the function with the number `i` is at most `bB i` for `T ≤ 1`, and at most
  `bB i * T ^ pow i` for `T ≥ 1`**.

The number 47 needs two integrals, the numbers 49 and 53 an integral with three loops, and the
number 56 is constant.
-/

public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.LoopA

/-- The regions of the integral with three loops for the functions number 49 and 53. -/
private def dropCert : List RegCert := [
  ⟨[3, 0, 0, 0], 0, [], [0, 0, 0, 0], [(158, 784), (50, 800), (48, 801)], [[1, 0, 0]],
  [0, 0, 0, 0], [4, 4, 4, 4]⟩]

private theorem dropCert_ok :
    dropOk (labels.getD 49 0) (powAt 49) (zeroCert 49) 1 dropCert = true ∧
      dropOk (labels.getD 53 0) (powAt 53) (zeroCert 53) 3 dropCert = true := by decide +kernel

/-- The bounds as natural numbers. -/
@[expose] def boundList : List ℕ := [
  13057, 17428, 5825, 4366, 3083, 4336, 137, 8632, 8563, 244, 18044, 570, 622, 8563, 1298, 624,
  2354, 18044, 5316, 2354, 1544, 18044, 8563, 863, 871, 603, 115, 605, 41, 738, 189, 694, 4171, 139,
  234, 273, 11, 2354, 4366, 659, 29, 1556, 128, 10, 1541, 863, 10, 891, 4, 1, 31, 258, 478, 3, 31,
  20, 1]

private theorem boundList_eq : ∀ i < 56, i = 47 ∨ i = 49 ∨ i = 53 ∨
    ∃ e ∈ boundTable, e.1 = i ∧ e.2.1 = boundList.getD i 0 := by decide +kernel

/-- **The bounds of the functions.** -/
@[expose] def bB (i : Fin 57) : ℚ := boundList.getD i 0

private theorem abs_fn_le_nat {i : ℕ} (hi : i < 56) {T : ℝ} (hT : 0 < T) :
    |T ^ powAt i * labVal T (labels.getD i 0)| ≤
      (boundList.getD i 0 : ℕ) * if T ≤ 1 then 1 else T ^ powAt i := by
  have h := zeroTable_ok i hi
  rcases boundList_eq i hi with rfl | rfl | rfl | ⟨e, he, rfl, h1⟩
  · exact abs_le_of_pairOk h pairCert_ok hT
  · exact abs_le_of_dropOk h dropCert_ok.1 hT
  · exact abs_le_of_dropOk h dropCert_ok.2 hT
  · rw [← h1]
    exact abs_le_of_bndOk h (boundTable_ok e he) hT

/-- **The bounds of the functions**, for all `T`. -/
theorem abs_fn_le (i : Fin 57) {T : ℝ} (hT : 0 < T) :
    |fn T i| ≤ bB i * if T ≤ 1 then 1 else T ^ pow i := by
  by_cases hi : (i : ℕ) < 56
  · have h := abs_fn_le_nat hi hT
    have h1 : powAt i = pow i := dite_eq_left i.2
    rw [h1] at h
    rw [bB, Rat.cast_natCast]
    exact h
  · obtain rfl : i = 56 := Fin.ext (by have := i.2; change (i : ℕ) = 56; omega)
    have h1 : bB 56 = 1 := by
      have h2 : boundList.getD ((56 : Fin 57) : ℕ) 0 = 1 := by decide +kernel
      rw [bB, h2, Nat.cast_one]
    have h2 : (1 : ℝ) ≤ if T ≤ 1 then 1 else T ^ pow 56 := by
      split
      · exact le_rfl
      · next h => exact one_le_pow₀ (not_le.1 h).le
    rw [fn_tadpole hT, h1, Rat.cast_one, one_mul, abs_of_nonneg (by norm_num)]
    linarith

end QED.FourLoop.LoopA

end
