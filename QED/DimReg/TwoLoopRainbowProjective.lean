/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeLabels
public import QED.DimReg.TwoLoopBridgeLP
import Mathlib.Tactic.Ring

/-!
# Projective form of the four-line ladder labels

The two Symanzik polynomials here have the same order as
`QED/DimReg/TwoLoopRainbowFamily.lean`. The polynomial identity
matches their sum with the sector polynomial. The common line
through the shifted rainbow labels gives an absolutely convergent
projective integral in a right-hand region.
-/

public section

namespace QED.DimReg.LadderBridge

open MvPolynomial Complex MeasureTheory Set QED.DimReg.LineCont QED.DimReg.TwoLoopRainbow
open QED.DimReg.Sector

/-- The projective family in the four-line rainbow order. -/
@[expose] noncomputable def rainbowLPFamily : FeynmanFamily 4 :=
  let A : MvPolynomial (Fin 4) ℝ := X 0
  let Y : MvPolynomial (Fin 4) ℝ := X 1
  let a : MvPolynomial (Fin 4) ℝ := X 2
  let B : MvPolynomial (Fin 4) ℝ := X 3
  ⟨2, (Y + B) * (A + a) + Y * B,
    (A + a) * Y ^ 2 + (Y + B) * A ^ 2 + C 2 * (A * Y * B) + Y ^ 2 * B⟩

theorem rainbowLPFamily_homogeneous : rainbowLPFamily.IsHomogeneous := by
  let hA := isHomogeneous_X (σ := Fin 4) ℝ 0
  let hY := isHomogeneous_X (σ := Fin 4) ℝ 1
  let ha := isHomogeneous_X (σ := Fin 4) ℝ 2
  let hB := isHomogeneous_X (σ := Fin 4) ℝ 3
  let h2 := isHomogeneous_C (Fin 4) (2 : ℝ)
  refine ⟨((hY.add hB).mul (hA.add ha)).add (hY.mul hB), ?_⟩
  exact (((((hA.add ha).mul (hY.pow 2)).add ((hY.add hB).mul (hA.pow 2))).add
    (h2.mul ((hA.mul hY).mul hB))).add ((hY.pow 2).mul hB))

theorem rainbowLPFamily_eval_U (z : Fin 4 → ℝ) :
    eval z rainbowLPFamily.U = ladderU (z 0) (z 1) (z 2) (z 3) := by
  simp only [rainbowLPFamily, map_add, map_mul, eval_X, ladderU]

theorem rainbowLPFamily_eval_F (z : Fin 4 → ℝ) :
    eval z rainbowLPFamily.F = ladderF (z 0) (z 1) (z 2) (z 3) := by
  simp only [rainbowLPFamily, map_add, map_mul, map_pow, eval_X, eval_C, ladderF]
  ring

theorem rainbowLPFamily_U_pos (z : Fin 4 → ℝ) (hz : ∀ i, 0 < z i) :
    0 < eval z rainbowLPFamily.U := by
  rw [rainbowLPFamily_eval_U, ladderU]
  have := hz 0
  have := hz 1
  have := hz 2
  have := hz 3
  positivity

theorem rainbowLPFamily_F_pos (z : Fin 4 → ℝ) (hz : ∀ i, 0 < z i) :
    0 < eval z rainbowLPFamily.F := by
  rw [rainbowLPFamily_eval_F, ladderF]
  have := hz 0
  have := hz 1
  have := hz 2
  have := hz 3
  positivity

/-- The Symanzik polynomial sum and the polynomial of the continued labels agree. -/
theorem rainbowLPFamily_lpPoly_eq :
    rainbowLPFamily.lpPoly = fun z => rainbowFamily.S.G.eval z := by
  funext z
  rw [FeynmanFamily.lpPoly, map_add, rainbowLPFamily_eval_U, rainbowLPFamily_eval_F,
    rainbowFamily_poly]
  simp only [rainbowPoly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_four]
  norm_num [ladderU, ladderF]
  ring

/-- Relates the continued line to its absolutely convergent LP integral. -/
theorem rainbowIline_eq_projective {n : Fin 4 → ℤ} (hn : rainbowLabelOK n = true)
    {d l : ℂ} (hl : 2 * |d.re - 4| < l.re) :
    rainbowFamily.Iline n (d + 6) l =
      rainbowLPFamily.integral (lineNu rainbowFamily.w n l)
        (lineD rainbowFamily.h (d + 6) l) := by
  have hc : rainbowFamily.S.ReGt (lineNu rainbowFamily.w n)
      (lineD rainbowFamily.h (d + 6)) 0 l :=
    fun _ _ hp k => rainbowFamily_shifted_leaf_pos hn hl hp k
  rw [LineFamily.Iline, LineFamily.Jline,
    ← rainbowFamily.S.lpIntegral_eq_lpCont _ (differentiable_lineD _ _) hc,
    ← rainbowLPFamily_lpPoly_eq]
  unfold FeynmanFamily.integral FeynmanFamily.prefactor LineFamily.normF
  rw [rainbowFamily_direction.2.2]
  simp only [rainbowLPFamily, Nat.cast_ofNat, div_eq_mul_inv, mul_inv,
    Finset.prod_inv_distrib]
  ring

/-- LP convergence for the shifted labels on the parallel line. -/
theorem rainbowLPConvergent_shifted {n : Fin 4 → ℤ} (hn : rainbowLabelOK n = true)
    {d l : ℂ} (hl : 2 * |d.re - 4| < l.re) :
    LPConvergent rainbowLPFamily.lpPoly (lineNu rainbowFamily.w n l)
        (lineD rainbowFamily.h (d + 6) l) := by
  rw [rainbowLPFamily_lpPoly_eq]
  exact rainbowFamily.S.lpConvergent_of_re (differentiable_lineD _ _)
    (fun _ _ hp k => rainbowFamily_shifted_leaf_pos hn hl hp k)

end QED.DimReg.LadderBridge
