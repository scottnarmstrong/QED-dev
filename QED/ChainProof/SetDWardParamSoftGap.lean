/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows
import QED.ChainProof.SetDWardParamGap
public import QED.TwoLoop.PauliZero

/-! # Uniform mass gap at the canonical soft point -/

public section

open QED.Integration.LoopParam
open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

private theorem sd_gap_of_two_trials_slack {n L : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M z : Fin (n + 1) → ℝ)
    (I : Fin (n + 1) → Prop) [DecidablePred I] (m b δ : ℝ)
    (hb : 0 < b) (hδ : δ ≤ min (m ^ 2) b / 16)
    (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) (hU : symanzikU a z ≠ 0)
    (hM : ∀ i, (if I i then m ^ 2 else b) ≤ M i ^ 2)
    (t₀ t₁ : Fin L → ℝ)
    (ht₀ : ∀ i, (∑ s, a i s * t₀ s + p i 0) ^ 2 ≤ (if I i then m ^ 2 else 0) + δ)
    (ht₁ : ∀ i, (∑ s, a i s * t₁ s + p i 0) ^ 2 ≤ (if I i then 0 else m ^ 2) + δ) :
    min (m ^ 2) b / 16 ≤ symanzikV a p M z := by
  let c := min (m ^ 2) b / 8
  let w := ∑ i, if I i then z i else 0
  let w' := ∑ i, if I i then 0 else z i
  have hw : w + w' = 1 := by
    dsimp only [w, w']
    rw [← Finset.sum_add_distrib, ← hz1]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : I i <;> simp [h]
  have hw₀ : 0 ≤ w := Finset.sum_nonneg fun i _ => by by_cases h : I i <;> simp [h, hz]
  have hw₁ : 0 ≤ w' := Finset.sum_nonneg fun i _ => by by_cases h : I i <;> simp [h, hz]
  have hcb : c ≤ b / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hcm : c ≤ m ^ 2 / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hd : δ ≤ c / 2 := by dsimp [c]; linarith
  have htrial (t : Fin L → ℝ) :
      ∑ i, z i * (M i ^ 2 - (∑ s, a i s * t s + p i 0) ^ 2 + δ) ≤
        symanzikV a p M z + δ := by
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz1, one_mul] using
      add_le_add_left (sd_symanzikV_ge_trialEnergy a p M z hz hz1 hU t) δ
  have hlow₀ : b * w' ≤ symanzikV a p M z + δ := by
    refine le_trans ?_ (htrial t₀)
    simp only [w', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hM i
    have ht := ht₀ i
    by_cases hi : I i
    · simp only [hi, ite_true, mul_zero] at h ht ⊢
      exact mul_nonneg (hz i) (by linarith)
    · simp only [hi, ite_false] at h ht ⊢
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (by linarith) (hz i)
  have hlow₁ : m ^ 2 * w + (b - m ^ 2) * w' ≤ symanzikV a p M z + δ := by
    refine le_trans ?_ (htrial t₁)
    simp only [w, w', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hM i
    have ht := ht₁ i
    by_cases hi : I i
    · simp only [hi, ite_true, mul_zero, add_zero] at h ht ⊢
      rw [mul_comm (m ^ 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hz i)
    · simp only [hi, ite_false, mul_zero, zero_add] at h ht ⊢
      rw [mul_comm (b - m ^ 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hz i)
  rw [show min (m ^ 2) b / 16 = c / 2 by dsimp [c]; ring]
  by_cases h : w ≤ 3 / 4
  · have h₀ := mul_nonneg hb.le (show 0 ≤ w' - 1 / 4 by linarith)
    linarith only [hcb, hlow₀, h₀, hd, hb]
  · have h₀ := mul_nonneg (sq_nonneg m) (show 0 ≤ w - w' - 1 / 2 by linarith)
    have h₁ := mul_nonneg hb.le hw₁
    linarith only [hcm, hlow₁, h₀, h₁, hd, sq_nonneg m]

open QED.TwoLoop.PauliZero
open Filter
open scoped Topology

private theorem sd_trial_sq_le (m x y : ℝ) (hx : |x| ≤ m) :
    (x + y) ^ 2 ≤ x ^ 2 + (2 * m * |y| + |y| ^ 2) := by
  have hxy : x * y ≤ m * |y| := calc
    _ ≤ |x * y| := le_abs_self _
    _ = |x| * |y| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rw [sq_abs]
  linarith [show (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 by ring]

private theorem sd_offset_at_rest (g : Fin 3) (m : ℝ) (i : Fin 9) :
    sdParamOffsets g (restMomentum m) 0 i 0 = if i = 3 ∨ i = 4 then m else 0 := by
  fin_cases g <;> fin_cases i <;> simp [sdParamOffsets, sdSlots, Fin.addCases, restMomentum]

private theorem sd_offset_diff (g : Fin 3) (m : ℝ) (q : Fin 4 → ℝ) (i : Fin 9) :
    |sdParamOffsets g (restMomentum m) q i 0 - sdParamOffsets g (restMomentum m) 0 i 0| ≤
      |q 0| := by
  fin_cases g <;> fin_cases i <;>
    simp [sdParamOffsets, sdSlots, Fin.addCases, restMomentum, Matrix.vecHead, abs_nonneg]

private theorem sd_sq_shift_le (m x y d : ℝ) (hx : |x| ≤ m)
    (hy : |y - x| ≤ d) : y ^ 2 ≤ x ^ 2 + (2 * m * d + d ^ 2) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans hy
  have h := sd_trial_sq_le m x (y - x) hx
  rw [show x + (y - x) = y by ring] at h
  exact h.trans (by gcongr; linarith [(abs_nonneg x).trans hx])

/-- The graph has a positive, weight-independent gap on both sides of the canonical soft point. -/
theorem sd_paramWord_gap_eventually_canonical (o : Bool) (g : Fin 3)
    (γ : Fin 3 → ℝ) (m M b : ℝ) (hm : 0 < m) (hb : 0 < b)
    (hγ : ∀ j, b ≤ γ j ^ 2) (hM : b ≤ M ^ 2) :
    ∀ᶠ Q : ℝ in 𝓝 0, ∀ z : Fin 9 → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = 1) →
      symanzikU (sdParamAlpha o g) z ≠ 0 →
      min (m ^ 2) b / 16 ≤ symanzikV (sdParamAlpha o g)
        (sdParamOffsets g (restMomentum m) (boostMomentum m Q - restMomentum m))
        (sdParamMasses γ m M) z := by
  let d (Q : ℝ) := |Q / (2 * m)|
  let δ (Q : ℝ) := 2 * m * d Q + d Q ^ 2
  have hδ : Continuous δ := by dsimp [δ, d]; fun_prop
  have hδ₀ : δ 0 = 0 := by simp [δ, d]
  have hc : 0 < min (m ^ 2) b / 16 := by positivity
  have hlt : ∀ᶠ Q in 𝓝 0, δ Q < min (m ^ 2) b / 16 :=
    hδ.continuousAt.eventually (gt_mem_nhds (show δ 0 < _ by rw [hδ₀]; exact hc))
  filter_upwards [hlt] with Q hQ z hz hz1 hU
  let p := restMomentum m
  let q := boostMomentum m Q - p
  have hd : |q 0| = d Q := by simp [q, p, d, boostMomentum, restMomentum]
  have hr₃ : sdParamRows o g 3 0 = -1 := by cases o <;> rfl
  have hr₄ : sdParamRows o g 4 0 = -1 := by cases o <;> rfl
  have hR (i : Fin 9) : sdParamRows o g i 0 = -1 ∨ sdParamRows o g i 0 = 0 ∨
      sdParamRows o g i 0 = 1 := by
    cases o <;> fin_cases g <;> fin_cases i <;> decide +kernel
  have hpert (t : Fin 3 → ℝ) (i : Fin 9) :
      |(∑ s, sdParamAlpha o g i s * t s + sdParamOffsets g p q i 0) -
        (∑ s, sdParamAlpha o g i s * t s + sdParamOffsets g p 0 i 0)| ≤ d Q := by
    rw [add_sub_add_left_eq_sub, ← hd]
    exact sd_offset_diff g m q i
  refine sd_gap_of_two_trials_slack _ _ _ _ (fun i : Fin 9 => i = 3 ∨ i = 4)
    m b (δ Q) hb hQ.le hz hz1 hU ?_ 0 ![m, 0, 0] ?_ ?_
  · intro i
    fin_cases i <;> first | exact hγ _ | exact hM | exact le_rfl
  · intro i
    have h := hpert 0 i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      show p = restMomentum m by rfl, sd_offset_at_rest] at h ⊢
    by_cases hi : i = 3 ∨ i = 4
    · simp only [hi, ite_true] at h ⊢
      exact sd_sq_shift_le m m _ (d Q) (by rw [abs_of_pos hm]) h
    · simp only [hi, ite_false] at h ⊢
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
        sd_sq_shift_le m 0 _ (d Q) (by simpa using hm.le) h
  · intro i
    let x := ∑ s, sdParamAlpha o g i s * (![m, 0, 0] : Fin 3 → ℝ) s +
      sdParamOffsets g p 0 i 0
    have he : x = (sdParamRows o g i 0 : ℝ) * m + if i = 3 ∨ i = 4 then m else 0 := by
      simp only [x, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Matrix.cons_val_succ, mul_zero, add_zero, show p = restMomentum m by rfl,
        sd_offset_at_rest, sdParamAlpha]
    have hx : |x| ≤ m := by
      rw [he]
      by_cases hi : i = 3 ∨ i = 4
      · rcases hi with rfl | rfl <;> simp [hr₃, hr₄, hm.le]
      · rcases hR i with h | h | h <;> simp [hi, h, abs_of_pos hm, hm.le]
    refine (sd_sq_shift_le m x _ (d Q) hx (hpert ![m, 0, 0] i)).trans ?_
    apply add_le_add_left
    by_cases hi : i = 3 ∨ i = 4
    · simp only [he, hi, ite_true]
      rcases hi with rfl | rfl <;> simp [hr₃, hr₄]
    · simp only [he, hi, ite_false]
      rcases hR i with h | h | h <;> simp [h, sq_nonneg]

end QED.ChainProof.SetDWard

end
