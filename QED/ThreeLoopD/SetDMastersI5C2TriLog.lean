/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.DilogPM
import QED.Polylog.ExtraIntegrals
import QED.Polylog.Reflection
import QED.Polylog.Landen

/-!
# Negative-argument polylogarithms for triangle log moments

Landen's expressions use only series arguments in `(0, 1)` for the
dilogarithm and trilogarithm at a negative argument `-s`, `s > 0`.
-/

public section

open Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopD

/-- Dilogarithm at `-s`, continued through the Landen expression for `s > 0`. -/
@[expose] noncomputable def i5C2NegLi2 (s : ℝ) : ℝ :=
  -Li₂ (s / (1 + s)) - log (1 + s) ^ 2 / 2

/-- Trilogarithm at `-s`, continued through the Landen expression for `s > 0`. -/
@[expose] noncomputable def i5C2NegLi3 (s : ℝ) : ℝ :=
  zeta3 + log (1 + s) ^ 3 / 3 - π ^ 2 / 6 * log (1 + s) -
    log (1 + s) ^ 2 * log s / 2 - Li₃ (1 / (1 + s)) - Li₃ (s / (1 + s))

/-- The derivative of the negative-argument dilogarithm in the positive parameter. -/
theorem hasDerivAt_i5C2NegLi2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt i5C2NegLi2 (-log (1 + s) / s) s := by
  have hp : 0 < 1 + s := by positivity
  have hu : s / (1 + s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hp).2 (by linarith)⟩
  have hU : HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + s) ^ 2) s := by
    refine ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1) hp.ne').congr_deriv ?_
    field_simp
    ring
  have hL := ((hasDerivAt_id' s).const_add 1).log hp.ne'
  unfold i5C2NegLi2
  refine ((((hasDerivAt_Li₂' hu).comp s hU).neg).sub ((hL.pow 2).div_const 2)).congr_deriv ?_
  have h : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp; ring
  rw [h, log_inv]
  field_simp
  ring

/-- The derivative of the negative-argument trilogarithm in the positive parameter. -/
theorem hasDerivAt_i5C2NegLi3 {s : ℝ} (hs : 0 < s) :
    HasDerivAt i5C2NegLi3 (i5C2NegLi2 s / s) s := by
  have hp : 0 < 1 + s := by positivity
  have hu : s / (1 + s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hp).2 (by linarith)⟩
  have hv : 1 / (1 + s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hp).2 (by linarith)⟩
  have hU : HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + s) ^ 2) s := by
    refine ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1) hp.ne').congr_deriv ?_
    field_simp
    ring
  have hV : HasDerivAt (fun x : ℝ => 1 / (1 + x)) (-1 / (1 + s) ^ 2) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id' s).const_add 1) hp.ne').congr_deriv ?_
    simp only [zero_mul, zero_sub, mul_one]
  have hL := ((hasDerivAt_id' s).const_add 1).log hp.ne'
  have hS := hasDerivAt_log hs.ne'
  have hD1 := (hasDerivAt_Li₃' hu).comp s hU
  have hD2 := (hasDerivAt_Li₃' hv).comp s hV
  have h := Li₂_add_Li₂_one_sub hu.1.le hu.2.le
  rw [show 1 - s / (1 + s) = 1 / (1 + s) by field_simp; ring,
    log_div hs.ne' hp.ne', log_div one_ne_zero hp.ne', log_one, zero_sub] at h
  have hRv : Li₂ (1 / (1 + s)) = π ^ 2 / 6 - Li₂ (s / (1 + s)) +
      (log s - log (1 + s)) * log (1 + s) := by linarith
  unfold i5C2NegLi3
  refine ((((((hL.pow 3).div_const 3).const_add zeta3).sub (hL.const_mul (π ^ 2 / 6))).sub
    (((hL.pow 2).mul hS).div_const 2)).sub hD2).sub hD1 |>.congr_deriv ?_
  unfold i5C2NegLi2
  rw [hRv]
  norm_num
  field_simp
  ring

theorem i5C2NegLi2_zero : i5C2NegLi2 0 = 0 := by simp [i5C2NegLi2]

theorem i5C2NegLi3_zero : i5C2NegLi3 0 = 0 := by simp [i5C2NegLi3, Li₃_one]

private theorem i5C2_continuousOn_log_mul_log : ContinuousOn
    (fun s : ℝ => log s * log (1 + s)) (Ici 0) := by
  intro s hs
  rcases hs.eq_or_lt with he | hne
  · subst s
    have h : ContinuousWithinAt (fun s : ℝ => log s * log (1 + s)) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt, log_zero, zero_mul] using
        QED.Polylog.tendsto_log_mul_log_one_add_zero
    have he : insert (0 : ℝ) (Ioi 0) = Ici 0 := by ext x; simp [le_iff_eq_or_lt, eq_comm]
    exact he ▸ h.insert
  · exact ((continuousAt_log hne.ne').mul
      ((continuousAt_id.const_add 1).log (by change 1 + s ≠ 0; linarith))).continuousWithinAt

private theorem i5C2_mapsTo_div_one_add :
    MapsTo (fun s : ℝ => s / (1 + s)) (Ici 0) (Icc (-1 : ℝ) 1) := by
  intro s hs
  have hp : 0 < 1 + s := by linarith [mem_Ici.mp hs]
  exact ⟨le_trans (by norm_num) (div_nonneg hs hp.le), (div_le_one hp).2 (by linarith)⟩

private theorem i5C2_mapsTo_one_div_one_add :
    MapsTo (fun s : ℝ => 1 / (1 + s)) (Ici 0) (Icc (-1 : ℝ) 1) := by
  intro s hs
  have hp : 0 < 1 + s := by linarith [mem_Ici.mp hs]
  exact ⟨le_trans (by norm_num) (div_nonneg zero_le_one hp.le),
    (div_le_one hp).2 (by linarith [mem_Ici.mp hs])⟩

private theorem i5C2_continuousOn_add_log :
    ContinuousOn (fun s : ℝ => log (1 + s)) (Ici 0) :=
  ContinuousOn.log (by fun_prop) fun _ hx => by linarith [mem_Ici.mp hx]

/-- Continuity of the Landen expression up to the zero endpoint. -/
theorem continuousOn_i5C2NegLi2 : ContinuousOn i5C2NegLi2 (Ici 0) := by
  unfold i5C2NegLi2
  exact ((continuousOn_Li₂.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun _ hx => by linarith [mem_Ici.mp hx]) i5C2_mapsTo_div_one_add).neg).sub
      ((i5C2_continuousOn_add_log.pow 2).div_const 2)

/-- Continuity of the trilogarithm Landen expression up to the zero endpoint. -/
theorem continuousOn_i5C2NegLi3 : ContinuousOn i5C2NegLi3 (Ici 0) := by
  have hl := i5C2_continuousOn_add_log
  have hM : ContinuousOn (fun s : ℝ => log (1 + s) ^ 2 * log s) (Ici 0) := by
    convert i5C2_continuousOn_log_mul_log.mul hl using 1
    funext s
    simp only [Pi.mul_apply]
    ring
  have hv : ContinuousOn (fun s : ℝ => 1 / (1 + s)) (Ici 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => by linarith [mem_Ici.mp hx]
  have hu : ContinuousOn (fun s : ℝ => s / (1 + s)) (Ici 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => by linarith [mem_Ici.mp hx]
  unfold i5C2NegLi3
  exact ((((continuousOn_const.add ((hl.pow 3).div_const 3)).sub
    (continuousOn_const.mul hl)).sub (hM.div_const 2)).sub
    (continuousOn_Li₃.comp hv i5C2_mapsTo_one_div_one_add)).sub
    (continuousOn_Li₃.comp hu i5C2_mapsTo_div_one_add)

/-- On series arguments, the continued dilogarithm agrees with `Li₂`. -/
theorem i5C2NegLi2_eq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : i5C2NegLi2 s = Li₂ (-s) := by
  have hp : 0 < 1 + s := by linarith [hs.1]
  have h := Li₂_one_sub_inv_add_Li₂_one_sub (x := (1 + s)⁻¹)
    (by rw [← one_div, le_div_iff₀ hp]; linarith [hs.2])
    (by rw [← one_div, div_le_one hp]; linarith [hs.1])
  rw [inv_inv, show 1 - (1 + s) = -s by ring,
    show 1 - (1 + s)⁻¹ = s / (1 + s) by field_simp; ring, log_inv, neg_sq] at h
  unfold i5C2NegLi2
  linarith

/-- On series arguments, the continued trilogarithm agrees with `Li₃`. -/
theorem i5C2NegLi3_eq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : i5C2NegLi3 s = Li₃ (-s) := by
  have hp : 0 < 1 + s := by linarith [hs.1]
  have h := Li₃_add_Li₃_one_sub_add_Li₃_one_sub_inv (x := (1 + s)⁻¹)
    (by rw [← one_div, le_div_iff₀ hp]; linarith [hs.2])
    (by rw [← one_div, div_le_one hp]; linarith [hs.1])
  rw [inv_inv, show 1 - (1 + s) = -s by ring,
    show 1 - (1 + s)⁻¹ = s / (1 + s) by field_simp; ring,
    log_inv, log_div hs.1.ne' hp.ne'] at h
  unfold i5C2NegLi3
  rw [one_div]
  linear_combination -h

end QED.ThreeLoopD
