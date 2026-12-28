/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopPlace

/-!
# Group IV(c): the scalar products with integer coefficients

The computation of the traces works with the variables `x i = X i / 2` for the eleven lines and
`x i = X i` for the three numerators. All scalar products then have integer coefficients.

* `xv`: these variables; `Mon`, `Mon.val`: monomials as lists of variables, and sums of them;
* `gramZ`: the scalar products as sums of monomials;
* `missingZ`, `missing_loop`: the lines that are missing in the four products of the closed loop.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Table
open MvPolynomial (C X)

namespace QED.FourLoop.LoopC

/-- The variables of the computation. The number `14` is the constant `1`. -/
noncomputable def xv (i : ℕ) : MvPolynomial (Fin 14) ℝ :=
  if h : i < 14 then (if i < 11 then C (1 / 2) * X ⟨i, h⟩ else X ⟨i, h⟩) else 1

/-- A sum of monomials with integer coefficients. A monomial is a list of variables. -/
abbrev Mon := List (ℤ × List ℕ)

namespace Mon

/-- The product of two sums. -/
def mul (A B : Mon) : Mon := A.flatMap fun a => B.map fun b => (a.1 * b.1, a.2 ++ b.2)

/-- A multiple of a sum. -/
def smul (c : ℤ) (s : List ℕ) (A : Mon) : Mon := A.map fun a => (c * a.1, s ++ a.2)

section Value

variable {R : Type*} [CommRing R] (x : ℕ → R)

/-- The value of a sum of monomials at the variables `x`. -/
def val (A : Mon) : R := (A.map fun a => (a.1 : R) * (a.2.map x).prod).sum

theorem val_smul (c : ℤ) (s : List ℕ) (A : Mon) :
    (A.smul c s).val x = c * (s.map x).prod * A.val x := by
  rw [val, smul, List.map_map, val, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, List.map_append, List.prod_append, Int.cast_mul]
  ring

theorem val_flatMap {ι : Type*} (l : List ι) (f : ι → Mon) :
    val x (l.flatMap f) = (l.map fun i => (f i).val x).sum := by
  rw [val, sum_flatMap]; rfl

theorem val_mul (A B : Mon) : (A.mul B).val x = A.val x * B.val x := by
  rw [mul, val_flatMap, val, ← List.sum_map_mul_right]
  exact congrArg _ (List.map_congr_left fun a _ => val_smul x a.1 a.2 B)

theorem map_val {S : Type*} [CommRing S] (φ : R →+* S) {y : ℕ → S} (h : ∀ i, φ (x i) = y i)
    (A : Mon) : φ (A.val x) = A.val y := by
  rw [val, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  rw [Function.comp_apply, map_mul, map_intCast, map_list_prod, List.map_map]
  exact congrArg _ (congrArg _ (List.map_congr_left fun i _ => h i))

end Value

end Mon

/-- The scalar products of `k₁, k₃, r, l` and the external momentum. -/
def gramZ (F : Fin 3) (a b : Fin 5) : Mon :=
  let p1 : Mon := ![[(1, [11])], [(1, [6]), (-1, [0])], [(1, [4]), (-1, [0])]] F
  let p3 : Mon := [(1, [7]), (-1, [2])]
  let pr : Mon := ![[(1, [4]), (-1, [3])], [(1, [4]), (-1, [3])], [(1, [11])]] F
  let pl : Mon := ![[(1, [12])], [(1, [11])], [(1, [12])]] F
  let k13 : Mon := [(1, [0]), (1, [2]), (-1, [1])]
  let l1 : Mon := [(1, [9]), (-1, [8]), (-1, [0])]
  let l3 : Mon := [(1, [10]), (-1, [8]), (-1, [2])]
  let r1 : Mon := ![[(1, [5]), (-1, [0]), (-1, [4]), (-1, [11])], [(1, [5]), (-1, [6]), (-1, [4])],
    [(1, [5]), (-1, [3]), (-1, [4]), (-1, [11])]] F
  let r3 : Mon := ![[(1, [6]), (-1, [7]), (-1, [4])], [(1, [12])],
    [(1, [6]), (-1, [3]), (-1, [7]), (-1, [11])]] F
  let one : Mon := [(-1, [])]
  (![![[(2, [0])], k13, r1, l1, p1], ![k13, [(2, [2])], r3, l3, p3],
    ![r1, r3, [(2, [3])], [(1, [13])], pr], ![l1, l3, [(1, [13])], [(2, [8]), (-1, [])], pl],
    ![p1, p3, pr, pl, one]] : Fin 5 → Fin 5 → Mon) a b

theorem gramZ_val (F : Fin 3) (a b : Fin 5) : gramF F 1 X a b = (gramZ F a b).val xv := by
  have h2 : (C (1 / 2) * 2 : MvPolynomial (Fin 14) ℝ) = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin 14) ℝ) 2, ← map_mul]; norm_num
  fin_cases F <;> fin_cases a <;> fin_cases b <;>
    simp [gramF, gramZ, Mon.val, xv, MvPolynomial.algebraMap_eq, -map_inv₀, -one_div] <;>
    first
      | ring1
      | linear_combination -(X 0 : MvPolynomial (Fin 14) ℝ) * h2
      | linear_combination -(X 2 : MvPolynomial (Fin 14) ℝ) * h2
      | linear_combination -(X 3 : MvPolynomial (Fin 14) ℝ) * h2
      | linear_combination -(X 8 : MvPolynomial (Fin 14) ℝ) * h2

/-- The lines of the closed loop that are missing in the product number `q`, in the family. -/
def missingZ (q : ℕ) : List ℕ :=
  [[8, 8, 10, 10], [8, 8, 9, 9], [8, 8, 9, 10], [9, 9, 10, 10]].getD q []

theorem missing_loop (k : Fin 8) {q : ℕ} (hq : q < 4) :
    missing (placeTop k) (loopPowers k q) = 16 * ((missingZ q).map xv).prod := by
  have h2 : (C (1 / 2) * 2 : MvPolynomial (Fin 14) ℝ) = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin 14) ℝ) 2, ← map_mul]; norm_num
  have h : ∀ k : Fin 8, ∀ q < 4, ∀ h : Fin 14, placeTop k h - loopPowers k q h =
      (missingZ q).count h.val := by decide +kernel
  have h4 : (C (1 / 2) ^ 4 * 16 : MvPolynomial (Fin 14) ℝ) = 1 := by
    linear_combination (C (1 / 2) ^ 3 * 8 + C (1 / 2) ^ 2 * 4 + C (1 / 2) * 2 + 1) * h2
  rw [missing]
  simp only [h k q hq, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_succ, Fin.val_zero]
  interval_cases q
  · simp [missingZ, xv, -map_inv₀, -one_div]
    linear_combination -(X 8 ^ 2 * X 10 ^ 2 : MvPolynomial (Fin 14) ℝ) * h4
  · simp [missingZ, xv, -map_inv₀, -one_div]
    linear_combination -(X 8 ^ 2 * X 9 ^ 2 : MvPolynomial (Fin 14) ℝ) * h4
  · simp [missingZ, xv, -map_inv₀, -one_div]
    linear_combination -(X 8 ^ 2 * X 9 * X 10 : MvPolynomial (Fin 14) ℝ) * h4
  · simp [missingZ, xv, -map_inv₀, -one_div]
    linear_combination -(X 9 ^ 2 * X 10 ^ 2 : MvPolynomial (Fin 14) ℝ) * h4

end QED.FourLoop.LoopC

end
