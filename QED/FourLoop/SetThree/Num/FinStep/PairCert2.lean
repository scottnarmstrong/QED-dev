/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `C1`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certPairC1 : certOk lev 234 95 15 186624 [6, 4, 1, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 3]
    CutC1.box CutC1.q 5 1 7 CutC1.masters 1 pairC1 = true := by
  decide +kernel

theorem ne_pairC1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutC1.q.high 5).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 4) (by simp [badSet])
  have h3 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 4586471424 * T₀ ^ 7 * (T₀ + 1) * (T₀ + 2) * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 6 * (T₀ - 4) ^ 5
      * (T₀ - 6) * (T₀ ^ 2 - T₀ + 6) ≠ 0 := by
    have hc : (4586471424 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < T₀ ^ 2 - T₀ + 6 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 7 (by positivity))) (by positivity)) (by
      positivity)) (pow_ne_zero 2 (fun h => h0 (by linarith)))) (pow_ne_zero 6 (fun h => h1 (by
      linarith)))) (pow_ne_zero 5 (fun h => h2 (by linarith)))) (fun h => h3 (by linarith)))
      p0.ne'
  refine eval_ne_of_complex ?_
  rw [CutC1.q_lead]
  exact_mod_cast h

/-- The reduction of the bare density `c1`. -/
theorem pairHoldsC1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareC1.val prob d T - colSum pairC1 d T :=
  bigO_cert (w := 1) (w₀ := 1) certPairC1
    (BigO.zero.congr (Near.of_forall fun _ _ _ _ => (sub_self _).symm)) le_rfl hL CutC1.q_low
    fun _ h0 hT => ne_pairC1 h0 hT

end QED.FourLoop.SetThree.Num.FinStep

end
