/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceBound
public import QED.DimReg.FormalTraceTwo

/-!
# A bound of the product of two traces

* `norm_twoTrace_le`: the product of two traces, summed over the common indices, is at most a
  constant times the product of the lengths of the vectors;
* `norm_twoWord_le`: **the same for words with propagators**. The constant depends on the lengths of
  the words and on a bound of the dimension.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V : Type*}

/-- **The product of two traces is at most a constant times the product of the lengths** of the
vectors, if each index occurs at most once in the first word, and twice or not at all in both. -/
theorem norm_twoTrace_le (n k : ℕ) (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (d : ℂ) (B : V → V → ℂ) (r : V → ℝ),
    ‖d‖ ≤ D → (∀ v w, ‖B v w‖ ≤ r v * r w) → (∀ v, 0 ≤ r v) → ∀ l w : List (Letter V),
      l.length ≤ n → w.length ≤ k → Matched l w →
        ‖twoTrace d B l w‖ ≤ C * (weight r l * weight r w) := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := norm_letterTrace_le (V := V) k D
    refine ⟨4 * max C 0, by positivity, fun d B r hd hB hr l w hl hw hm => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have h1 := hC d B r hd hB hr w hw fun q => by simpa using (hm q).2
    have h2 := weight_nonneg hr w
    rw [twoTrace_nil, norm_mul]
    have h3 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have h4 : weight r ([] : List (Letter V)) = 1 := by simp [weight]
    rw [h3, h4, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h2
  | succ n ih =>
    obtain ⟨C₀, hC₀⟩ := norm_letterTrace_le (V := V) k D
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨4 * max C₀ 0 + n * C, by positivity, fun d B r hd hB hr l w hl hw hm => ?_⟩
    have hW := weight_nonneg hr w
    rcases l with _ | ⟨a, l⟩
    · have h1 := hC₀ d B r hd hB hr w hw fun q => by simpa using (hm q).2
      have h3 : ‖(4 : ℂ)‖ = 4 := by norm_num
      have h4 : weight r ([] : List (Letter V)) = 1 := by simp [weight]
      rw [twoTrace_nil, norm_mul, h3, h4, one_mul]
      have h5 : ‖letterTrace d B w‖ ≤ max C₀ 0 * weight r w :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
      have h6 : 0 ≤ n * C * weight r w := by positivity
      linarith
    have hL := weight_nonneg hr (a :: l)
    have hln : (l.length : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hl
    rw [twoTrace_cons, norm_neg]
    refine (norm_con_le (K := C * (weight r (a :: l) * weight r w)) fun z m hk => ?_).trans ?_
    · have hp : (a :: z :: m).Perm (a :: l) := hk.cons a
      have hw' : weight r (a :: l) = weight r (a :: z :: m) := (hp.symm.map _).prod_eq
      have hmat (q : ℕ) : count q (a :: z :: m) ≤ 1 ∧ (count q (a :: z :: m) + count q w = 0 ∨
          count q (a :: z :: m) + count q w = 2) := by rw [count_perm hp]; exact hm q
      have hlen : m.length ≤ n := by
        have := length_lt_of_perm hk
        simp only [List.length_cons] at hl
        omega
      have w0 := weight_nonneg hr m
      rw [hw']
      rcases a with v | q <;> rcases z with u | s
      · have h1 := h d B r hd hB hr m w hlen hw fun q => by simpa using hmat q
        have e : weight r (.vec v :: .vec u :: m) = r v * r u * weight r m := by
          simp [weight, mul_assoc]
        have h2 := mul_nonneg (hr v) (hr u)
        rw [pairTwo, norm_mul, e]
        calc _ ≤ r v * r u * (C * (weight r m * weight r w)) :=
              mul_le_mul (hB v u) h1 (norm_nonneg _) h2
          _ = _ := by ring
      · have h1 := h d B r hd hB hr m (w.map (Letter.put s (.vec v))) hlen (by simpa using hw)
          fun t => by
            have := hmat t
            rw [count_put_vec]
            simp only [count_vec, count_idx] at this
            split_ifs at this ⊢ <;> omega
        have c : count s w = 1 := by
          have := hmat s
          simp only [count_vec, count_idx, ite_true] at this
          omega
        have e : weight r (.vec v :: .idx s :: m) = r v * weight r m := by simp [weight]
        rw [pairTwo, e]
        rw [weight_put, c, pow_one] at h1
        exact h1.trans_eq (by ring)
      · have h1 := h d B r hd hB hr m (w.map (Letter.put q (.vec u))) hlen (by simpa using hw)
          fun t => by
            have := hmat t
            rw [count_put_vec]
            simp only [count_vec, count_idx] at this
            split_ifs at this ⊢ <;> omega
        have c : count q w = 1 := by
          have := hmat q
          simp only [count_vec, count_idx, ite_true] at this
          omega
        have e : weight r (.idx q :: .vec u :: m) = r u * weight r m := by simp [weight]
        rw [pairTwo, e]
        rw [weight_put, c, pow_one] at h1
        exact h1.trans_eq (by ring)
      · have h1 := h d B r hd hB hr m (w.map (Letter.put q (.idx s))) hlen (by simpa using hw)
          fun t => by
            clear hk hp hw' hm hl hw
            have h4 := hmat t
            have h5 := hmat q
            clear hmat
            rw [count_put_idx]
            simp only [count_idx, ite_true] at h4 h5
            by_cases h6 : q = t
            · subst h6
              split_ifs at h4 h5 ⊢ <;> simp_all
            · split_ifs at h4 h5 ⊢ <;> omega
        have e : weight r (.idx q :: .idx s :: m) = weight r m := by simp [weight]
        rw [pairTwo, e]
        rwa [weight_put_idx] at h1
    · have h2 : 0 ≤ C * (weight r (a :: l) * weight r w) := by positivity
      have h3 : 0 ≤ 4 * max C₀ 0 * (weight r (a :: l) * weight r w) := by positivity
      calc _ ≤ n * (C * (weight r (a :: l) * weight r w)) := by gcongr
        _ ≤ _ := by linarith

/-- **The product of two traces of words with propagators is at most a constant times the product of
the sizes** of their factors. -/
theorem norm_twoWord_le (n k : ℕ) (D : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (d M m : ℂ) (B : V → V → ℂ) (r : V → ℝ),
      ‖d‖ ≤ D → (∀ v w, ‖B v w‖ ≤ r v * r w) → (∀ v, 0 ≤ r v) → ∀ l w : List (Factor V),
        l.length ≤ n → w.length ≤ k →
          (∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2)) →
            ‖twoWord d B M m l w‖ ≤ C * (weightF ‖M‖ r l * weightF ‖m‖ r w) := by
  obtain ⟨C, hC, h⟩ := norm_twoTrace_le (V := V) n k D
  refine ⟨C, hC, fun d M m B r hd hB hr l w hl hw hq => ?_⟩
  have hW : 0 ≤ weightF ‖m‖ r w := weightF_nonneg (norm_nonneg _) hr w
  rw [twoWord]
  refine (norm_ev_le hr l (mul_nonneg hC hW) fun a ha hca => ?_).trans_eq (by ring)
  have hA := weight_nonneg hr a
  refine (norm_ev_le hr w (mul_nonneg hC hA) fun b hb hcb => ?_).trans_eq (by ring)
  refine (h d B r hd hB hr a b (ha.trans hl) (hb.trans hw) fun q => ?_).trans_eq (by ring)
  rw [hca, hcb]
  exact hq q

end QED.DimReg.FormalTrace

end
