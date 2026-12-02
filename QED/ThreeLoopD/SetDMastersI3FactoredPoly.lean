/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3ActivePoly

/-!
# Factorization of the six-line Symanzik polynomial

The two bubble parameters form the sum and product `S` and `P`.
The outside photon and electron parameters form the pair sums `D`
and `E`. This form of the polynomial permits projectivizing each
pair before integrating the overall scale.
-/

public section

open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.Sector

namespace QED.ThreeLoopD

private def i3ZVar (i : Fin 6) : ZPoly := [
  ((List.finRange 6).map (fun j => if j = i then 1 else 0), 1)]

private theorem eval_i3ZVar (i : Fin 6) (x : Fin 6 → ℝ) :
    ZPoly.eval (i3ZVar i) x = x i := by
  rw [i3ZVar, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_one, one_mul, add_zero]
  have h : mono ((List.finRange 6).map fun j => if j = i then 1 else 0) x =
      mono (unitExp i) x := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [getD_map_finRange, ZPoly.getD_unitExp, Fin.val_inj]
  rw [h, mono_unitExp]

private def i3ZFactored : ZPoly :=
  let D := i3ZVar 0 ++ i3ZVar 2
  let E := i3ZVar 1 ++ i3ZVar 3
  let S := i3ZVar 4 ++ i3ZVar 5
  let P := ZPoly.mul (i3ZVar 4) (i3ZVar 5)
  let W := i3ZVar 2 ++ i3ZVar 3
  let U := ZPoly.mul (ZPoly.mul S D) E ++ ZPoly.mul P (D ++ E)
  ZPoly.mul U ((List.replicate 6 0, 1) :: S) ++ ZPoly.mul (ZPoly.mul P W) W ++
    ZPoly.mul S (ZPoly.mul (ZPoly.mul (i3ZVar 2) (i3ZVar 2)) E ++
      ZPoly.mul (ZPoly.mul (i3ZVar 3) (i3ZVar 3)) D)

/-- The polynomial after collecting the bubble pair and the outside pairs. -/
theorem i3ActivePoly_factored (x : Fin 6 → ℝ) :
    let D := x 0 + x 2
    let E := x 1 + x 3
    let S := x 4 + x 5
    let P := x 4 * x 5
    i3ActivePoly.eval x = (S * D * E + P * (D + E)) * (1 + S) +
      P * (x 2 + x 3) ^ 2 + S * (x 2 ^ 2 * E + x 3 ^ 2 * D) := by
  have hc : ZPoly.isZeroB (ZPoly.ofN i3ActivePoly ++ ZPoly.smul (-1) i3ZFactored) = true := by
    decide +kernel
  rw [← ZPoly.eval_ofN, ZPoly.eval_eq_of_isZeroB hc]
  have h1 : mono (List.replicate 6 0) x = 1 := by
    change mono ((List.finRange 6).map fun _ => 0) x = 1
    simp only [mono, getD_map_finRange, pow_zero, Finset.prod_const_one]
  simp only [i3ZFactored, ZPoly.eval_append, ZPoly.eval_mul, ZPoly.eval_cons, eval_i3ZVar,
    Int.cast_one, h1, mul_one]
  ring

end QED.ThreeLoopD
