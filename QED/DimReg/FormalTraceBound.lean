/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMatrix

/-!
# The bound of the trace of a word with propagators

* `sizeF`: the size of a factor: the length of a vector, `1` for an index, and the mass plus the
  length of the vector for the numerator of a propagator;
* `norm_wordTrace_le`: **the trace is at most a constant times the product of the sizes.**
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V : Type*}

/-- The size of a factor, for the lengths `r` of the vectors and the mass `m`. -/
def sizeF (m : ℝ) (r : V → ℝ) : Factor V → ℝ
  | .site (.vec v) => r v
  | .site (.idx _) => 1
  | .prop v => m + r v

/-- The product of the sizes. -/
def weightF (m : ℝ) (r : V → ℝ) (w : List (Factor V)) : ℝ := (w.map (sizeF m r)).prod

theorem sizeF_nonneg {m : ℝ} (hm : 0 ≤ m) {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) (z : Factor V) :
    0 ≤ sizeF m r z := by
  rcases z with (v | q) | v
  · exact hr v
  · exact zero_le_one
  · exact add_nonneg hm (hr v)

theorem weightF_nonneg {m : ℝ} (hm : 0 ≤ m) {r : V → ℝ} (hr : ∀ v, 0 ≤ r v)
    (w : List (Factor V)) : 0 ≤ weightF m r w :=
  List.prod_nonneg fun x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact sizeF_nonneg hm hr z

/-- A bound of a function of the words without propagators gives a bound of the sum over the terms
of a word that is multiplied out. -/
theorem norm_ev_le {M : ℂ} {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) :
    ∀ (w : List (Factor V)) {f : List (Letter V) → ℂ} {K : ℝ}, 0 ≤ K →
      (∀ l, l.length ≤ w.length → (∀ q, count q l = countF q w) → ‖f l‖ ≤ K * weight r l) →
        ‖ev f M w‖ ≤ K * weightF ‖M‖ r w
  | [], f, K, _, h => by
    rw [ev_nil]
    simpa [weightF, weight] using h [] le_rfl fun q => rfl
  | .site z :: w, f, K, hK, h => by
    rw [ev_site]
    have h0 : 0 ≤ sizeF ‖M‖ r (.site z) := sizeF_nonneg (norm_nonneg _) hr _
    have h1 := norm_ev_le hr w (f := fun l => f (z :: l)) (M := M) (mul_nonneg hK h0)
      fun l hl hc => (h (z :: l) (by simpa using hl) fun q => by
        rcases z with v | s
        · simpa [count, countF] using hc q
        · have := hc q
          simp only [count, countF, List.countP_cons] at this ⊢
          rw [this]).trans_eq <| by
        rcases z with v | s <;> simp [weight, sizeF, mul_assoc]
    refine h1.trans_eq ?_
    simp [weightF, mul_assoc]
  | .prop v :: w, f, K, hK, h => by
    rw [ev_prop]
    have h1 := norm_ev_le hr w (f := fun l => M * f l - f (.vec v :: l)) (M := M)
      (mul_nonneg hK (add_nonneg (norm_nonneg M) (hr v))) fun l hl hc => by
        have h2 := h l (hl.trans (by simp)) fun q => by simpa [countF] using hc q
        have h3 := h (.vec v :: l) (by simpa using hl) fun q => by
          simpa [count, countF] using hc q
        have h4 : weight r (.vec v :: l) = r v * weight r l := by simp [weight]
        rw [h4] at h3
        calc _ ≤ ‖M‖ * ‖f l‖ + ‖f (.vec v :: l)‖ := (norm_sub_le _ _).trans (by rw [norm_mul])
          _ ≤ ‖M‖ * (K * weight r l) + K * (r v * weight r l) := by gcongr
          _ = _ := by ring
    refine h1.trans_eq ?_
    simp [weightF, sizeF, mul_assoc]

/-- **The trace of a word with propagators is at most a constant times the product of the sizes** of
its factors. The constant depends on the length of the word and on a bound of the dimension. -/
theorem norm_wordTrace_le (n : ℕ) (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (d M : ℂ) (B : V → V → ℂ) (r : V → ℝ),
    ‖d‖ ≤ D → (∀ v w, ‖B v w‖ ≤ r v * r w) → (∀ v, 0 ≤ r v) → ∀ w : List (Factor V),
      w.length ≤ n → (∀ q, countF q w = 0 ∨ countF q w = 2) →
        ‖wordTrace d B M w‖ ≤ C * weightF ‖M‖ r w := by
  obtain ⟨C, hC⟩ := norm_letterTrace_le (V := V) n D
  refine ⟨max C 0, le_max_right _ _, fun d M B r hd hB hr w hw hq => ?_⟩
  rw [wordTrace_eq_ev]
  refine norm_ev_le hr w (le_max_right _ _) fun l hl hc => ?_
  refine (hC d B r hd hB hr l (hl.trans hw) fun q => hc q ▸ hq q).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg hr l)

end QED.DimReg.FormalTrace

end
