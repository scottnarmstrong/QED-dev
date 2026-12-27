/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `C0`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certPairC0 : certOk lev 246 93 15 31104 [6, 1, 2, 0, 3, 0, 0, 6, 4, 0, 0, 0, 0, 3]
    CutC0.box CutC0.q 5 1 6 CutC0.masters 1 pairC0 = true := by
  decide +kernel

theorem ne_pairC0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutC0.q.high 5).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 10 / 3) (by simp [badSet])
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h4 := ne_bad hT (c := 6) (by simp [badSet])
  have h : (-4076863488) * (3 * T₀ - 10) ^ 2 * T₀ ^ 6 * (T₀ + 2) ^ 2 * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 5
      * (T₀ - 4) ^ 4 * (T₀ - 6) ^ 2 * (T₀ ^ 2 - 3 * T₀ + 4) * (T₀ ^ 2 - T₀ + 6) ≠ 0 := by
    have hc : (-4076863488 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < T₀ ^ 2 - 3 * T₀ + 4 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    have p1 : 0 < T₀ ^ 2 - T₀ + 6 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 (fun h => h0 (by linarith))))
      (pow_ne_zero 6 (by positivity))) (pow_ne_zero 2 (by positivity))) (pow_ne_zero 2 (fun h =>
      h1 (by linarith)))) (pow_ne_zero 5 (fun h => h2 (by linarith)))) (pow_ne_zero 4 (fun h => h3
      (by linarith)))) (pow_ne_zero 2 (fun h => h4 (by linarith)))) p0.ne') p1.ne'
  refine eval_ne_of_complex ?_
  rw [CutC0.q_lead]
  exact_mod_cast h

/-- The reduction of the bare density `c0`. -/
theorem pairHoldsC0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareC0.val prob d T - colSum pairC0 d T :=
  bigO_cert (w := 1) (w₀ := 1) certPairC0
    (BigO.zero.congr (Near.of_forall fun _ _ _ _ => (sub_self _).symm)) le_rfl hL CutC0.q_low
    fun _ h0 hT => ne_pairC0 h0 hT

end QED.FourLoop.SetThree.Num.FinStep

end
