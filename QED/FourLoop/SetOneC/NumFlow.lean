/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlowPole
public import QED.FourLoop.SetOneC.NumElemRoot

/-!
# Group I(c), decimals: the derivatives of the inner functions

The five inner functions and `loopJ` satisfy a first-order system in `K` and in `L`, for
`K, L > 0` and `K ≠ L`. The derivatives in `L` follow from those in `K` by the symmetry of the
functions.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num

variable {K L : ℝ}

namespace Flow

/-- The three elementary relations hold for all positive `K` and `L`. -/
theorem elementary (hK : 0 < K) (hL : 0 < L) : Elementary K L where
  mixed := Num.Elem.funN_eq hK hL
  first := (Num.Elem.integral_s_div hK hL).2
  zeroth hKL := (Num.Elem.integral_one_div hK hL hKL).2

/-- The derivative of the one-loop function. -/
theorem hasDerivAt_loopJ {X : ℝ} (hX : 0 < X) : HasDerivAt loopJ (derJ X (loopJ X)) X := by
  have h4 : 0 < 4 / X := by positivity
  have hp : 0 < 1 + 4 / X := by linarith
  have hY0 : 0 < √(1 + 4 / X) := sqrt_pos.2 hp
  have hY1 : 1 < √(1 + 4 / X) := by rw [lt_sqrt (by norm_num)]; linarith
  have hY2 : √(1 + 4 / X) ^ 2 = 1 + 4 / X := sq_sqrt hp.le
  have hY : HasDerivAt (fun X : ℝ => √(1 + 4 / X)) (-2 / (X ^ 2 * √(1 + 4 / X))) X := by
    have h : HasDerivAt (fun X : ℝ => 1 + 4 / X) (-4 / X ^ 2) X := by
      refine (((hasDerivAt_const X (4 : ℝ)).div (hasDerivAt_id X) hX.ne').const_add 1).congr_deriv
        ?_
      simp
    refine (h.sqrt hp.ne').congr_deriv ?_
    field_simp
    norm_num
  have hl := hasDerivAt_logRatio hY (hasDerivAt_const X (1 : ℝ)) (by linarith) (by linarith)
  have hd := (hl.const_mul 2).div ((hasDerivAt_id X).mul hY) (mul_pos hX hY0).ne'
  refine hd.congr_deriv ?_
  unfold derJ loopJ
  simp only [Pi.mul_apply, id_eq]
  have h1 : (√(1 + 4 / X) + 1) * (√(1 + 4 / X) - 1) = 4 / X := by linear_combination hY2
  rw [h1]
  generalize log ((√(1 + 4 / X) + 1) / (√(1 + 4 / X) - 1)) = l
  have h3 : X * √(1 + 4 / X) ^ 2 = X + 4 := by rw [hY2]; field_simp
  generalize √(1 + 4 / X) = Y at *
  have h5 : X + 4 = X * Y ^ 2 := h3.symm
  rw [h5]
  field_simp
  linear_combination -4 * l * h3

end Flow

open Flow

/-- **The derivatives of the inner functions** in both variables, for `K, L > 0` and `K ≠ L`. -/
theorem innerDerivs (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) : InnerDerivs K L where
  KE := (hasDerivAt_funE hK hL hKL).congr_deriv (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
    unfold derE; field_simp; ring)
  KN := (hasDerivAt_funN hK hL hKL).congr_deriv (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
    unfold derN; field_simp; ring)
  KF := (hasDerivAt_funF hK hL).congr_deriv (by unfold derF; ring)
  KQ := (hasDerivAt_funQ hK hL hKL (elementary hK hL)).congr_deriv (by unfold derQ; ring)
  KA := (hasDerivAt_funA hK hL hKL (elementary hK hL)).congr_deriv (by unfold derA; ring)
  LE := by
    simp only [funE_comm K, funN_comm K, funF_comm K]
    refine (hasDerivAt_funE hL hK hKL.symm).congr_deriv ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hL hK hKL.symm
    unfold derE; field_simp; ring
  LN := by
    simp only [funE_comm K, funN_comm K, funF_comm K]
    refine (hasDerivAt_funN hL hK hKL.symm).congr_deriv ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hL hK hKL.symm
    unfold derN; field_simp; ring
  LF := by
    simp only [funE_comm K, funN_comm K, funF_comm K]
    exact (hasDerivAt_funF hL hK).congr_deriv (by unfold derF; ring)
  LQ := by
    simp only [funE_comm K, funN_comm K, funF_comm K, funQ_comm K]
    exact (hasDerivAt_funQ hL hK hKL.symm (elementary hL hK)).congr_deriv (by unfold derQ; ring)
  LA := by
    simp only [funE_comm K, funN_comm K, funQ_comm K, funA_comm K]
    exact (hasDerivAt_funA hL hK hKL.symm (elementary hL hK)).congr_deriv (by unfold derA; ring)
  KJ := hasDerivAt_loopJ hK
  LJ := hasDerivAt_loopJ hL

end QED.FourLoop.DressedLoop.Num

end
