/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8BananaSector
import QED.DimReg.ThreeLoopFace8MellinSlice

/-!
# Four-line banana polynomials on the active faces

The two active restrictions give the elementary symmetric polynomial
of degree three and the corresponding mass and momentum terms.
-/

public section

open Set QED.DimReg.Sector

namespace QED.DimReg.ThreeLoop

private theorem banana_in_image (vac : Bool) (j : Fin 9) :
    j ∈ Finset.univ.map (bananaEmb vac) ↔ j ∈ range (bananaEmb vac) := by
  simp [Finset.mem_map, Set.mem_range]

private theorem banana_filter_eq (vac : Bool) (a : List ℕ) :
    ((List.finRange 9).all fun j =>
      decide (j ∈ Finset.univ.map (bananaEmb vac) ∨ a.getD j.val 0 = 0)) = true ↔
      ∀ j ∉ range (bananaEmb vac), a.getD j.val 0 = 0 := by
  classical
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq, banana_in_image]
  constructor
  · intro h j hj
    exact (h j).resolve_left hj
  · intro h j
    by_cases hj : j ∈ range (bananaEmb vac)
    · exact Or.inl hj
    · exact Or.inr (h j hj)

private theorem banana_mono_restrict (vac : Bool) (a : List ℕ) (x : Fin 4 → ℝ) :
    mono a (mellinZeroExtend (bananaEmb vac) x) =
      if ∀ j ∉ range (bananaEmb vac), a.getD j.val 0 = 0 then
        mono ((List.finRange 4).map fun i => a.getD (bananaEmb vac i).val 0) x else 0 := by
  classical
  unfold mono
  rw [prod_pow_mellinZeroExtend]
  simp only [getD_map_finRange]

private theorem bananaRestrict_eval (vac : Bool) (P : NPoly) (x : Fin 4 → ℝ) :
    (bananaRestrict vac P).eval x = P.eval (mellinZeroExtend (bananaEmb vac) x) := by
  classical
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : ∀ j ∉ range (bananaEmb vac), t.1.getD j.val 0 = 0
    · have hp := (banana_filter_eq vac t.1).2 h
      simp only [bananaRestrict, List.filter_cons, hp, ite_true, NPoly.eval, List.map_cons,
        List.sum_cons, banana_mono_restrict] at ih ⊢
      rw [ih, ite_eq_left h]
    · have hp := mt (banana_filter_eq vac t.1).1 h
      simp only [bananaRestrict, List.filter_cons, hp, NPoly.eval, List.map_cons,
        List.sum_cons, banana_mono_restrict] at ih ⊢
      rw [ite_eq_right h, mul_zero, zero_add]
      exact ih

theorem bananaPoly_eval (vac : Bool) (x : Fin 4 → ℝ) :
    (bananaPoly vac).eval x = lpPoly.eval (mellinZeroExtend (bananaEmb vac) x) := by
  rw [lpPoly_eq_lit]
  exact bananaRestrict_eval vac _ x

theorem bananaPoly_pos (vac : Bool) (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) :
    0 < (bananaPoly vac).eval x := by
  have H (v : Bool) : ([1,1,1,0],1) ∈ bananaPoly v := by
    cases v <;> decide +kernel
  exact NPoly.eval_pos_of_mem (H vac) (by decide) hx

/-- The first Symanzik polynomial, the sum of the four triple products. -/
@[expose] def bananaU (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3

private def bananaZVar (i : Fin 4) : ZPoly :=
  [((List.finRange 4).map (fun j => if j = i then 1 else 0), 1)]

private theorem eval_bananaZVar (i : Fin 4) (x : Fin 4 → ℝ) :
    ZPoly.eval (bananaZVar i) x = x i := by
  rw [bananaZVar, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_one, one_mul, add_zero]
  have h : mono ((List.finRange 4).map fun j => if j = i then 1 else 0) x =
      mono (unitExp i) x := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [getD_map_finRange, ZPoly.getD_unitExp, Fin.val_inj]
  rw [h, mono_unitExp]

private def bananaZFactored (vac : Bool) : ZPoly :=
  let a := bananaZVar 0
  let b := bananaZVar 1
  let c := bananaZVar 2
  let d := bananaZVar 3
  let ab := ZPoly.mul a b
  let cd := ZPoly.mul c d
  let U := ZPoly.mul ab (c ++ d) ++ ZPoly.mul (a ++ b) cd
  let M := ([(List.replicate 4 0,1)] : ZPoly) ++ a ++ b ++ d
  if vac then ZPoly.mul U (M ++ c) else
    ZPoly.mul U M ++ ZPoly.smul (-1) (ZPoly.mul ab cd)

/-- The polynomial on either of the two banana faces in homogeneous form. -/
theorem bananaPoly_factored (vac : Bool) (x : Fin 4 → ℝ) :
    (bananaPoly vac).eval x =
      bananaU x * (1 + x 0 + x 1 + x 3 + (if vac then x 2 else 0)) -
        (if vac then 0 else x 0 * x 1 * x 2 * x 3) := by
  have hc : ZPoly.isZeroB (ZPoly.ofN (bananaPoly vac) ++
      ZPoly.smul (-1) (bananaZFactored vac)) = true := by
    cases vac <;> decide +kernel
  rw [← ZPoly.eval_ofN, ZPoly.eval_eq_of_isZeroB hc]
  have h1 : mono (List.replicate 4 0) x = 1 := by
    change mono ((List.finRange 4).map fun _ => 0) x = 1
    simp only [mono, getD_map_finRange, pow_zero, Finset.prod_const_one]
  cases vac <;> simp only [bananaZFactored, Bool.false_eq_true, ↓reduceIte,
    ZPoly.eval_append, ZPoly.eval_mul, ZPoly.eval_smul, eval_bananaZVar, ZPoly.eval_cons,
    Int.cast_one, Int.cast_neg, h1, mul_one, ZPoly.eval_nil, bananaU] <;> ring

end QED.DimReg.ThreeLoop
