/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeProjectiveSum
import Mathlib.Tactic.Ring

/-!
# Factoring the numerator out of the scalar ladder labels

The Gamma factors and complex powers on the auxiliary line separate
from the polynomial numerator. The result uses the normalized
Symanzik ratio \(E=F/U\) from
\`QED/DimReg/TwoLoopRainbowProjective.lean\`.
-/

public section

open Complex

namespace QED.DimReg.LadderBridge

open QED.DimReg.LineCont QED.DimReg.TwoLoopRainbow QED.DimReg.LPChange

private def ladderBasePowers : Fin 4 → ℕ := ![1, 1, 0, 0]

private theorem ladderScalarLabel_sub_one (m : LadderMonomial) (i : Fin 4) :
    (ladderScalarLabel m i : ℂ) - 1 = (ladderBasePowers i : ℂ) + m.2 i := by
  fin_cases i <;>
    simp [ladderScalarLabel, ladderBasePowers, Matrix.cons_val] <;> ring

/-- The extra line-index weight, in the four rainbow coordinates. -/
@[expose] noncomputable def ladderLineIndexWeight (l : ℂ) (z : Fin 4 → ℝ) : ℂ :=
  ∏ i : Fin 4, (z i : ℂ) ^ ((rainbowFamily.w i : ℂ) * l)

private theorem ladderLabelPower_factor (m : LadderMonomial) (l : ℂ)
    {z : Fin 4 → ℝ} (hz : ∀ i, 0 < z i) :
    (∏ i : Fin 4, (z i : ℂ) ^ (lineNu rainbowFamily.w (ladderScalarLabel m) l i - 1)) =
      (z 0 : ℂ) * z 1 * ladderLineIndexWeight l z *
        ∏ i : Fin 4, (z i : ℂ) ^ m.2 i := by
  have hp (i : Fin 4) :
      (z i : ℂ) ^ (lineNu rainbowFamily.w (ladderScalarLabel m) l i - 1) =
        ((z i : ℂ) ^ ladderBasePowers i * (z i : ℂ) ^ ((rainbowFamily.w i : ℂ) * l)) *
        (z i : ℂ) ^ m.2 i := by
    have hc : (z i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hz i).ne'
    rw [lineNu, add_sub_right_comm, ladderScalarLabel_sub_one]
    rw [show (ladderBasePowers i : ℂ) + (m.2 i : ℂ) + (rainbowFamily.w i : ℂ) * l =
        (ladderBasePowers i : ℂ) + (rainbowFamily.w i : ℂ) * l + (m.2 i : ℂ) by ring,
      cpow_add _ _ hc, cpow_add _ _ hc, cpow_natCast, cpow_natCast]
  simp only [hp, Finset.prod_mul_distrib, ladderLineIndexWeight]
  rw [show (∏ i : Fin 4, (z i : ℂ) ^ ladderBasePowers i) = (z 0 : ℂ) * z 1 by
    simp [Fin.prod_univ_four, ladderBasePowers, Matrix.cons_val]]

private theorem ladderLineList_factor (L : List LadderMonomial) {j : ℕ}
    (hdeg : ∀ m ∈ L, ∑ i, m.2 i = j + 4)
    (d l : ℂ) {z : Fin 4 → ℝ} (hz : ∀ i, 0 < z i) :
    let a : ℂ := j + 4 - d + 6 * l
    let b : ℂ := 3 * d / 2 - 1 - j + 5 * l
    (L.map (fun m => ladderLineMonomial d l m z)).sum =
      Gamma a * ((z 0 : ℂ) * z 1) * ladderLineIndexWeight l z *
        (MvPolynomial.eval z rainbowLPFamily.U : ℂ) ^ (-b) *
        (MvPolynomial.eval z rainbowLPFamily.F : ℂ) ^ (-a) *
        ladderEvalMonomials L d z := by
  induction L with
  | nil => simp [ladderEvalMonomials]
  | cons m L ih =>
    have h := ladderProjExponents (hdeg m List.mem_cons_self) d l
    have hL := ih (fun n hn => hdeg n (List.mem_cons_of_mem _ hn))
    simp only [List.map_cons, List.sum_cons]
    rw [hL]
    simp only [ladderLineMonomial, h.1, h.2, ladderLabelPower_factor m l hz,
      ladderEvalMonomials, List.map_cons, List.sum_cons]
    ring

private theorem ladderProjectiveWeight_factor {U F : ℝ} (hU : 0 < U) (hF : 0 < F)
    (d l : ℂ) (j : ℕ) :
    let a : ℂ := j + 4 - d + 6 * l
    let b : ℂ := 3 * d / 2 - 1 - j + 5 * l
    (U : ℂ) ^ (-b) * (F : ℂ) ^ (-a) * (U : ℂ) ^ 3 =
      (U : ℂ) ^ (-(d / 2) - 11 * l) *
        (↑(F / U) : ℂ) ^ (-2 * ladderEpsilon d - 6 * l) / (↑(F / U) : ℂ) ^ j := by
  let E := F / U
  have hE : 0 < E := div_pos hF hU
  have hE' : (E : ℂ) ≠ 0 := ofReal_ne_zero.mpr hE.ne'
  have hU' : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  change _ = _ * (E : ℂ) ^ _ / (E : ℂ) ^ j
  have hh : F = U * E := by unfold E; field_simp
  rw [hh, ofReal_mul, mul_cpow_ofReal_nonneg hU.le hE.le]
  rw [show ∀ x y z w : ℂ, x * (y * z) * w = ((x * y) * w) * z by intros; ring,
    ← cpow_add _ _ hU', ← cpow_natCast, ← cpow_add _ _ hU']
  have huv : -(3 * d / 2 - 1 - (j : ℂ) + 5 * l) + -(j + 4 - d + 6 * l) + (3 : ℕ) =
      -(d / 2) - 11 * l := by ring
  have hev : -((j : ℂ) + 4 - d + 6 * l) =
      (-2 * ladderEpsilon d - 6 * l) - j := by unfold ladderEpsilon; ring
  rw [huv, hev, cpow_sub _ _ hE', cpow_natCast]
  ring

/-- The same projected density in the Gaussian form before the hierarchical substitution. -/
theorem ladderLineGraph_factor (d l : ℂ) {z : Fin 4 → ℝ} (hz : ∀ i, 0 < z i) :
    let A := z 0
    let Y := z 1
    let a := z 2
    let B := z 3
    let U := ladderU A Y a B
    let E := ladderF A Y a B / U
    let X := ladderInnerShift A Y a B
    let W := ladderOuterShift A Y a B
    let e := ladderEpsilon d
    ladderLineGraph d l z =
      ((A : ℂ) * Y) * ladderLineIndexWeight l z * (U : ℂ) ^ (-(d / 2) - 11 * l) *
        (E : ℂ) ^ (-2 * e - 6 * l) *
          (Gamma (2 + 2 * e + 6 * l) * ladderNumeratorNoPair d X W / (E : ℂ) ^ 2 +
            Gamma (1 + 2 * e + 6 * l) *
              ladderNumeratorOnePair d X W ((Y + B) / U) (B / U) ((A + a + B) / U) / E) := by
  have hz' : ![z 0, z 1, z 2, z 3] = z := by funext i; fin_cases i <;> rfl
  have hU := rainbowLPFamily_U_pos z hz
  have hF := rainbowLPFamily_F_pos z hz
  rw [rainbowLPFamily_eval_U] at hU
  rw [rainbowLPFamily_eval_F] at hF
  have h0 := ladderLineList_factor ladderMonomialsNoPair (j := 2)
    ladderMonomialsNoPair_degree d l hz
  have h1 := ladderLineList_factor ladderMonomialsOnePair (j := 1)
    ladderMonomialsOnePair_degree d l hz
  have n0 := ladderEvalMonomialsNoPair d hU.ne'
  have n1 := ladderEvalMonomialsOnePair d hU.ne'
  rw [hz'] at n0 n1
  unfold ladderLineGraph
  dsimp only at h0 h1 ⊢
  rw [h0, h1, rainbowLPFamily_eval_U, rainbowLPFamily_eval_F, n0, n1]
  let U := ladderU (z 0) (z 1) (z 2) (z 3)
  let F := ladderF (z 0) (z 1) (z 2) (z 3)
  have w0 := ladderProjectiveWeight_factor hU hF d l 2
  have w1 := ladderProjectiveWeight_factor hU hF d l 1
  dsimp only at w0 w1
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one] at w0 w1
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hg (j : ℂ) : j + 4 - d + 6 * l = j + 2 * ladderEpsilon d + 6 * l := by
    unfold ladderEpsilon
    ring
  rw [hg 2, hg 1]
  rw [hg 2] at w0
  rw [hg 1] at w1
  linear_combination
    Gamma (2 + 2 * ladderEpsilon d + 6 * l) *
      ((z 0 : ℂ) * z 1) * ladderLineIndexWeight l z *
      ladderNumeratorNoPair d (ladderInnerShift (z 0) (z 1) (z 2) (z 3))
        (ladderOuterShift (z 0) (z 1) (z 2) (z 3)) * w0 +
    Gamma (1 + 2 * ladderEpsilon d + 6 * l) *
      ((z 0 : ℂ) * z 1) * ladderLineIndexWeight l z *
      ladderNumeratorOnePair d (ladderInnerShift (z 0) (z 1) (z 2) (z 3))
        (ladderOuterShift (z 0) (z 1) (z 2) (z 3)) ((z 1 + z 3) / U) (z 3 / U)
        ((z 0 + z 2 + z 3) / U) * w1

end QED.DimReg.LadderBridge
