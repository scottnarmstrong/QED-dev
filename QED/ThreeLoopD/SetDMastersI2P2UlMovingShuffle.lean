/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingSingleton
import QED.Polylog.ParamHPL
import QED.Polylog.ExtraIntegrals

/-!
# Products of two single-letter angular primitives

The product rule gives the two possible orderings of the letters.
The endpoint limits fix the integration constant, including a product
with the zero-letter logarithm.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopD

private theorem tendsto_i2P2Ul_log_mul_move_single {a : I2UlLetter}
    (ha : a ≠ .zero) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => log v*i2P2Ul_moveG [a] t v) (𝓝[>] 0) (𝓝 0) := by
  let A := i2P2Ul_letter a t
  have hd : HasDerivAt (fun v => log (1-v/A)) (-(1/A)) 0 := by
    simpa only [zero_div,sub_zero,div_one] using
      (((hasDerivAt_id' (0:ℝ)).div_const A).const_sub 1).log
        (show 1-(0:ℝ)/A ≠ 0 by simp)
  have he := hd.tendsto_slope_zero_right
  simp only [zero_add,zero_div,sub_zero,log_one,smul_eq_mul] at he
  have h := QED.Polylog.tendsto_mul_log_zero.mul he
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  rw [i2P2Ul_moveG_singleton ha ht hv]
  change v*log v*(v⁻¹*log (1-v/A)) = log v*log (1-v/A)
  field_simp [hv.1.ne']

private theorem tendsto_i2P2Ul_move_single_prod {a b : I2UlLetter}
    (hw : i2P2Ul_moveZero [a,b] = false) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => i2P2Ul_moveG [a] t v*i2P2Ul_moveG [b] t v) (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = .zero
  · subst a
    have hb : b ≠ .zero := by
      intro he
      simp [he,i2P2Ul_moveZero] at hw
    simp_rw [i2P2Ul_moveG_zero_letter]
    exact tendsto_i2P2Ul_log_mul_move_single hb ht
  by_cases hb : b = .zero
  · subst b
    simpa only [i2P2Ul_moveG_zero_letter,mul_comm] using tendsto_i2P2Ul_log_mul_move_single ha ht
  have h₀ : i2P2Ul_moveZero [a] = false := by simp [i2P2Ul_moveZero,ha]
  have h₁ : i2P2Ul_moveZero [b] = false := by simp [i2P2Ul_moveZero,hb]
  simpa only [zero_mul] using
    (tendsto_i2P2Ul_moveG_zero h₀ ht).mul (tendsto_i2P2Ul_moveG_zero h₁ ht)

theorem i2P2Ul_moveG_shuffle_single (a b : I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [a] t v*i2P2Ul_moveG [b] t v =
      i2P2Ul_moveG [a,b] t v+i2P2Ul_moveG [b,a] t v := by
  cases hZ : i2P2Ul_moveZero [a,b]
  case true =>
    have h : a = .zero ∧ b = .zero := by
      simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hZ
    obtain ⟨rfl,rfl⟩ := h
    rw [i2P2Ul_moveG_zero_letter, i2P2Ul_moveG_zeroWord hZ]
    norm_num [Nat.factorial]
    ring
  case false =>
    have hw : i2P2Ul_moveZero [b,a] = false := by
      simpa only [i2P2Ul_moveZero,Bool.and_true,Bool.true_and,Bool.and_comm] using hZ
    have hF (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun x => i2P2Ul_moveG [a] t x*i2P2Ul_moveG [b] t x)
          (i2P2Ul_moveKer a t y*i2P2Ul_moveG [b] t y+
            i2P2Ul_moveKer b t y*i2P2Ul_moveG [a] t y) y := by
      have h := (hasDerivAt_i2P2Ul_moveG_upper a [] ht hy).mul
        (hasDerivAt_i2P2Ul_moveG_upper b [] ht hy)
      refine h.congr_deriv ?_
      simp only [i2P2Ul_moveG_nil,mul_one]
      ring
    have hG (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun x => i2P2Ul_moveG [a,b] t x+i2P2Ul_moveG [b,a] t x)
          (i2P2Ul_moveKer a t y*i2P2Ul_moveG [b] t y+
            i2P2Ul_moveKer b t y*i2P2Ul_moveG [a] t y) y :=
      (hasDerivAt_i2P2Ul_moveG_upper a [b] ht hy).add
        (hasDerivAt_i2P2Ul_moveG_upper b [a] ht hy)
    exact QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one hF hG
      (tendsto_i2P2Ul_move_single_prod hZ ht)
      (by simpa only [zero_add] using
        (tendsto_i2P2Ul_moveG_zero hZ ht).add (tendsto_i2P2Ul_moveG_zero hw ht)) hv

end QED.ThreeLoopD
