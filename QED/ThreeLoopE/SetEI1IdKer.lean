/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1USliceFamily

/-!
# Kernels with one quadratic denominator

`idKer R q a b c` has the kernels `(y + R k)⁻¹` and, at the index `q`, the logarithmic derivative of
`a * y ^ 2 + b * y + c`. The tactic `id_gap` proves the relation of two letters with the kernels.
-/

@[expose] public section

open Set QED.Polylog

namespace QED.ThreeLoopE

/-- Linear kernels and one quadratic one. -/
noncomputable def idKer (R : ℕ → ℝ) (q : ℕ) (a b c : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if k = q then (2 * a * y + b) / (a * y ^ 2 + b * y + c) else (y + R k)⁻¹

theorem idKer_good {R : ℕ → ℝ} {q : ℕ} {a b c : ℝ} (h0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (B : ℝ) (k : ℕ) :
    MwordGood (idKer R q a b c) 0 B k where
  zero h t := by subst h; simp [idKer, h0, hq.ne]
  cont := by
    by_cases h : k = q
    · rw [show idKer R q a b c k = fun y => (2 * a * y + b) / (a * y ^ 2 + b * y + c) from
        funext fun y => by simp [idKer, h]]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have := ht.1
      positivity
    · rw [show idKer R q a b c k = fun y => (y + R k)⁻¹ from funext fun y => by simp [idKer, h]]
      refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
      rcases k.eq_zero_or_pos with rfl | h1
      · rw [h0, add_zero]; exact ht.1.ne'
      · exact (add_pos ht.1 (hR k h1)).ne'
  bdd h d _ := by
    by_cases h1 : k = q
    · refine ⟨(2 * a * d + b) / c, fun t ht => ?_⟩
      have h2 := ht.1
      have h3 : 0 < d := h2.trans_le ht.2
      simp only [idKer, h1, ite_true]
      rw [abs_of_pos (by positivity)]
      refine div_le_div₀ (by positivity) ?_ hc ?_
      · have := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * a)
        linarith
      · have : 0 < a * t ^ 2 + b * t := by positivity
        linarith
    · have h2 := hR k (Nat.pos_of_ne_zero h)
      refine ⟨(R k)⁻¹, fun t ht => ?_⟩
      have h3 := ht.1
      simp only [idKer, h1, ite_false]
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ h2 (by linarith)

/-- Prove the relation for one gap. -/
macro "id_gap" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Int.cast_one, Int.cast_neg, Int.cast_ofNat]
             sl_unfold [$ds,*, idKer, ↓reduceIte, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
               OfNat.one_ne_ofNat]
             try first | ring1 | (field_simp; done) | (field_simp; ring1)))

end QED.ThreeLoopE

end
