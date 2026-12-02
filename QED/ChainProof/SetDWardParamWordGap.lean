/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows
import QED.ChainProof.SetDWardParamGap

/-! # The uniform mass gap from two trial routings for the set (d) word -/

public section

open QED.Integration.LoopParam
open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

private theorem sd_gap_of_two_trials {n L : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M z : Fin (n + 1) → ℝ)
    (I : Fin (n + 1) → Prop) [DecidablePred I] (m b E : ℝ)
    (hm : 0 < m) (hb : 0 < b) (hE : E ^ 2 ≤ m ^ 2 + min (m ^ 2) b / 8)
    (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) (hU : symanzikU a z ≠ 0)
    (hM : ∀ i, (if I i then m ^ 2 else b) ≤ M i ^ 2)
    (t₀ t₁ : Fin L → ℝ)
    (ht₀ : ∀ i, (∑ s, a i s * t₀ s + p i 0) ^ 2 ≤ if I i then E ^ 2 else 0)
    (ht₁ : ∀ i, (∑ s, a i s * t₁ s + p i 0) ^ 2 ≤ if I i then 0 else E ^ 2) :
    min (m ^ 2) b / 8 ≤ symanzikV a p M z := by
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
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hV₀ := sd_symanzikV_ge_trialEnergy a p M z hz hz1 hU t₀
  have hV₁ := sd_symanzikV_ge_trialEnergy a p M z hz hz1 hU t₁
  have hlow₀ : (m ^ 2 - E ^ 2) * w + b * w' ≤ symanzikV a p M z := by
    refine le_trans ?_ hV₀
    simp only [w, w', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (sub_le_sub (hM i) (ht₀ i)) (hz i)
    by_cases hi : I i <;> simpa [hi, mul_comm (z i)] using h
  have hlow₁ : m ^ 2 * w + (b - E ^ 2) * w' ≤ symanzikV a p M z := by
    refine le_trans ?_ hV₁
    simp only [w, w', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (sub_le_sub (hM i) (ht₁ i)) (hz i)
    by_cases hi : I i <;> simpa [hi, mul_comm (z i)] using h
  change E ^ 2 ≤ m ^ 2 + c at hE
  change c ≤ _
  by_cases h : w ≤ 3 / 4
  · have h₀ := mul_nonneg hb.le (show 0 ≤ w' - 1 / 4 by linarith)
    have h₁ := mul_nonneg hc (show 0 ≤ 1 - w by linarith)
    have h₂ := mul_nonneg hw₀ (show 0 ≤ m ^ 2 + c - E ^ 2 by linarith)
    nlinarith only [hcb, hlow₀, h₀, h₁, h₂]
  · have h₀ := mul_nonneg (sq_nonneg m) (show 0 ≤ w - w' - 1 / 2 by linarith)
    have h₁ := mul_nonneg hc (show 0 ≤ 1 - w' by linarith)
    have h₂ := mul_nonneg hw₁ (show 0 ≤ m ^ 2 + c - E ^ 2 by linarith)
    have h₃ := mul_nonneg hb.le hw₁
    nlinarith only [hcm, hlow₁, h₀, h₁, h₂, h₃]

/-- At equal time components near the rest mass the explicit Ward graph has a uniform
Symanzik gap. The spatial components can vary freely. -/
theorem sd_paramWord_gap_of_small_energy (o : Bool) (gap : Fin 3)
    (γ : Fin 3 → ℝ) (m M b E : ℝ) (p q : Fin 4 → ℝ) (hm : 0 < m) (hb : 0 < b)
    (hγ : ∀ j, b ≤ γ j ^ 2) (hM : b ≤ M ^ 2)
    (hE : E ^ 2 ≤ m ^ 2 + min (m ^ 2) b / 8)
    (hp : p 0 = E) (hq : q 0 = 0)
    (z : Fin 9 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hU : symanzikU (sdParamAlpha o gap) z ≠ 0) :
    min (m ^ 2) b / 8 ≤
      symanzikV (sdParamAlpha o gap) (sdParamOffsets gap p q) (sdParamMasses γ m M) z := by
  refine sd_gap_of_two_trials _ _ _ _ (fun i : Fin 9 => i = 3 ∨ i = 4) m b E hm hb hE
    hz hz1 hU ?_ 0 ![E, 0, 0] ?_ ?_
  · intro i
    fin_cases i <;> first | exact hγ _ | exact hM | exact le_rfl
  · have ho (i : Fin 9) :
        sdParamOffsets gap p q i 0 = if i = 3 ∨ i = 4 then E else 0 := by
      fin_cases gap <;> fin_cases i <;>
        simp [sdParamOffsets, sdSlots, Fin.addCases, hp, hq]
    intro i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, ho]
    split <;> simp
  · have hR (i : Fin 9) : sdParamRows o gap i 0 = -1 ∨ sdParamRows o gap i 0 = 0 ∨
        sdParamRows o gap i 0 = 1 := by
      cases o <;> fin_cases gap <;> fin_cases i <;> decide +kernel
    have hr₃ : sdParamRows o gap 3 0 = -1 := by cases o <;> rfl
    have hr₄ : sdParamRows o gap 4 0 = -1 := by cases o <;> rfl
    have ho (i : Fin 9) :
        sdParamOffsets gap p q i 0 = if i = 3 ∨ i = 4 then E else 0 := by
      fin_cases gap <;> fin_cases i <;>
        simp [sdParamOffsets, sdSlots, Fin.addCases, hp, hq]
    intro i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mul_zero, add_zero, ho, sdParamAlpha]
    by_cases hi : i = 3 ∨ i = 4
    · rcases hi with rfl | rfl <;> simp [hr₃, hr₄]
    · rcases hR i with h | h | h <;> simp [hi, h, sq_nonneg]

end QED.ChainProof.SetDWard

end
