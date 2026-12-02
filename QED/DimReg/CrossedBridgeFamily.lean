/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeLP
public import QED.DimReg.TwoLoopSEPoly
public import QED.TwoLoop.UnitXGraphReduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Crossed-ladder group variables in the two-loop self-energy family

The self-energy order is `(a,b,A,c,M)` and the crossed-ladder simplex order is
`(A,M,c,a,b)`. The degree-two and degree-three pieces of the self-energy
Lee–Pomeransky polynomial are exactly the crossed-ladder group `U` and `UE`.
-/

@[expose] public section

namespace QED.DimReg.CrossedBridge

open MvPolynomial QED.TwoLoop.UnitXGraph

/-- Convert a vector in crossed-ladder group order to self-energy line order by composition. -/
def crossedLinePerm : Equiv.Perm (Fin 5) where
  toFun := ![3, 4, 0, 2, 1]
  invFun := ![2, 4, 3, 0, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The projective family in the self-energy line order. -/
noncomputable def crossedLPFamily : FeynmanFamily 5 :=
  let A : MvPolynomial (Fin 5) ℝ := X 2
  let M := X 4
  let c := X 3
  let a := X 0
  let b := X 1
  ⟨2, A * (M + c + b) + M * (c + a + b) + a * (c + b),
    A ^ 2 * (M + b + c) + A * M ^ 2 + C 2 * (A * M * (b + c)) + A * c ^ 2 +
      M ^ 2 * (a + b + c) + C 2 * (M * a * c) + M * c ^ 2 + a * c ^ 2⟩

theorem crossedLPFamily_isHomogeneous : crossedLPFamily.IsHomogeneous := by
  let hA := isHomogeneous_X (σ := Fin 5) ℝ 2
  let hM := isHomogeneous_X (σ := Fin 5) ℝ 4
  let hc := isHomogeneous_X (σ := Fin 5) ℝ 3
  let ha := isHomogeneous_X (σ := Fin 5) ℝ 0
  let hb := isHomogeneous_X (σ := Fin 5) ℝ 1
  let h2 := isHomogeneous_C (Fin 5) (2 : ℝ)
  refine ⟨((hA.mul ((hM.add hc).add hb)).add (hM.mul ((hc.add ha).add hb))).add
    (ha.mul (hc.add hb)), ?_⟩
  exact (((((((((hA.pow 2).mul ((hM.add hb).add hc)).add (hA.mul (hM.pow 2))).add
    (h2.mul ((hA.mul hM).mul (hb.add hc)))).add (hA.mul (hc.pow 2))).add
    ((hM.pow 2).mul ((ha.add hb).add hc))).add (h2.mul ((hM.mul ha).mul hc))).add
    (hM.mul (hc.pow 2))).add (ha.mul (hc.pow 2)))

theorem eval_crossedLPFamily_U (x : Fin 5 → ℝ) :
    eval x crossedLPFamily.U = gXU (x 2) (x 4) (x 3) (x 0) (x 1) := by
  simp only [crossedLPFamily, map_add, map_mul, eval_X, gXU]
  ring

theorem eval_crossedLPFamily_F (x : Fin 5 → ℝ) :
    eval x crossedLPFamily.F = gXEn (x 2) (x 4) (x 3) (x 0) (x 1) := by
  simp only [crossedLPFamily, map_add, map_mul, map_pow, eval_X, eval_C, gXEn]
  ring

/-- The family polynomial agrees with the existing sector polynomial. -/
theorem crossedLPFamily_lpPoly_eq :
    crossedLPFamily.lpPoly = fun x => TwoLoopSESector.sectorData.G.eval x := by
  funext x
  rw [FeynmanFamily.lpPoly, map_add, eval_crossedLPFamily_U, eval_crossedLPFamily_F,
    TwoLoopSESector.eval_G]
  simp only [TwoLoopSESector.Gx, gXU, gXEn]
  ring

end QED.DimReg.CrossedBridge
