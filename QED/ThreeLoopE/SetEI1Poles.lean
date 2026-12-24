/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Term

/-!
# Terms of the `t` step with any list of simple poles

`poles_value`: the finite part of the integral over `t` of a sum of words against a prefactor with
any list of simple poles at letters, among them the letter `0` and letters that depend on `u`, and
one double pole. `term_value` is the case of the simple poles `1`, `d`, `m`. With a pole at `t = 0`
the single terms of `J₃` are not integrable, so the statement is about finite parts.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable

namespace QED.ThreeLoopE

theorem hasPVFP_zero {a : ℝ} (ha : 0 < a) : HasPVFP (fun _ => 0) a 0 :=
  by simpa [abs_of_pos ha] using hasPVFP_words ha.ne' ha 0 0 0 0 [] (by simp)

/-- Finite parts of finite sums. -/
theorem hasPVFP_list {β : Type*} {a : ℝ} (ha : 0 < a) (L : List β) {f : β → ℝ → ℝ} {v : β → ℝ}
    (h : ∀ q ∈ L, HasPVFP (f q) a (v q)) :
    HasPVFP (fun t => (L.map fun q => f q t).sum) a (L.map v).sum := by
  induction L with
  | nil => simpa using hasPVFP_zero ha
  | cons q L ih => simpa using (h q (by simp)).add (ih fun p hp => h p (by simp [hp]))

/-- **A word against the pole `0`.** The integrand `mword w t / t` diverges at both ends; its finite
part is the value at infinity of the word with the letter `0` in front. -/
theorem hasPVFP_word_zero {a : ℝ} (ha : 0 < a) {w : List ℝ} (hw : ∀ x ∈ w, 0 ≤ x) :
    HasPVFP (mword w) a (mwordInf (0 :: w)) := by
  have hw0 : ∀ x ∈ (0 : ℝ) :: w, 0 ≤ x := by simpa using hw
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt (mword (0 :: w)) (mword w t / t) t :=
    (mword_hasDerivAt hw0 ht).congr_deriv (by rw [add_zero, inv_mul_eq_div])
  have hc (t : ℝ) (ht : 0 < t) : ContinuousAt (mword w) t :=
    (mword_continuousOn hw).continuousAt (Ioi_mem_nhds ht)
  have hb : a + 1 ≠ a := by linarith
  refine hasPVFP_of_primitive (b := a + 1) (κ := 0) ha hb (fun t ht _ _ => hD t ht)
    (by simpa using mword_reg_zero hw0) (mword_reg_atTop hw0)
    (by simpa using (hD a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hD _ (by positivity)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by positivity)
    fun ε hε => fpable_pvCut (S := ∅) ha hε finite_empty (fun t ht _ _ => hc t ht)
      (fun t ht _ => .of_continuousAt (hc t ht)) (mword_reg_zero hw) (mword_reg_atTop hw)

/-- **A word against one simple pole** at a letter `x ≥ 0`. -/
theorem hasPVFP_word_pole {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) {w : List ℝ} (hw : ∀ x ∈ w, 0 ≤ x) :
    HasPVFP (fun t => t * (t + x)⁻¹ * mword w t) a (mwordInf (x :: w)) := by
  rcases hx.eq_or_lt with rfl | hx
  · exact (hasPVFP_word_zero ha hw).congr (b := 0) ha fun t ht _ _ => by
      rw [add_zero, mul_inv_cancel₀ ht.ne', one_mul]
  · simpa [abs_of_pos ha] using hasPVFP_words ha.ne' hx 0 0 1 0 [(1, w)] (by simpa using hw)

/-- **The integral over `t` of a term with any list of poles.** The prefactor has the simple poles
`P`, a list of coefficients and letters, and a double pole at the letter `m` with coefficient `B`;
the coefficients of the words `W` are `κ`, and `V` is the value of a word at infinity. If the letter
`d` is one of the poles and negative, the integral is a principal value at `-c d y`, and the `π ^ 2`
terms have to cancel in the sum. Otherwise `a > 0` is arbitrary. -/
theorem poles_value {T : MwordTable} {c : ℕ → ℝ → ℝ} {d m : ℕ} {y a : ℝ} {V : List ℕ → ℝ}
    (hV : ∀ w, PvOk T d w → pvWords c d w y = V w) (ha : 0 < a) (P : List (ℝ × ℕ)) (B : ℝ)
    (κ : List ℕ → ℝ) (W : List (List ℕ))
    (hW : ∀ w ∈ W, d ∉ w ∧ ∀ p ∈ P, PvOk T d (p.2 :: w))
    (h0 : ∀ i < T.lead.length, i ≠ d → 0 ≤ c i y)
    (hd : (∃ p ∈ P, p.2 = d) → c d y ≠ 0 ∧ (c d y < 0 → a = -c d y ∧
      (W.map fun w => κ w * pvCorr (-c d y) (w.map (c · y))).sum = 0))
    (hB : B ≠ 0 → 0 < c m y ∧ m ≠ d ∧
      ∀ w ∈ W, PvOk T d (m :: w) ∧ ∀ x ∈ w.head?, c x y ≠ c m y) :
    HasPVFP (fun t => t * ((P.map fun p => p.1 * (t + c p.2 y)⁻¹).sum + B * ((t + c m y) ^ 2)⁻¹) *
      (W.map fun w => κ w * mword (w.map (c · y)) t).sum) a
      (W.map fun w => κ w * ((P.map fun p => p.1 * V (p.2 :: w)).sum + B * if w = [] then (c m y)⁻¹
        else (V w - V (m :: w.tail)) / (c m y - c (w.headD 0) y))).sum := by
  have hJ (w : List ℕ) (hw : PvOk T d w) (h : d ∉ w) : mwordInf (w.map (c · y)) = V w :=
    (ite_eq_right fun h1 => h (List.mem_of_mem_head? h1.1)).symm.trans (hV w hw)
  have hn {i : ℕ} {w : List ℕ} (hw : PvOk T d (i :: w)) (h : d ∉ w) : ∀ x ∈ w.map (c · y), 0 ≤ x :=
    List.forall_mem_map.2 fun j hj => h0 j (hw.1 j (by simp [hj])) fun e => h (e ▸ hj)
  have hS (v : List ℕ → ℝ) (f : List ℕ → ℝ → ℝ) (h : ∀ w ∈ W, HasPVFP (f w) a (v w)) :
      HasPVFP (fun t => (W.map fun w => κ w * f w t).sum) a (W.map fun w => κ w * v w).sum :=
    hasPVFP_list ha W fun w hw => (h w hw).const_mul (κ w)
  -- one simple pole against all words
  have h1 (p : ℝ × ℕ) (hp : p ∈ P) : HasPVFP (fun t => t * (t + c p.2 y)⁻¹ *
      (W.map fun w => κ w * mword (w.map (c · y)) t).sum) a
        (W.map fun w => κ w * V (p.2 :: w)).sum := by
    simp only [← List.sum_map_mul_left, mul_left_comm _ (κ _)]
    by_cases e : p.2 = d ∧ c d y < 0
    · obtain ⟨hne, h⟩ := hd ⟨p, hp, e.1⟩
      obtain ⟨rfl, hA⟩ := h e.2
      rw [e.1]
      have H := hS (fun w => mwordInfPV (c d y) (w.map (c · y)))
        (fun w t => t * (t + c d y)⁻¹ * mword (w.map (c · y)) t) fun w hw => by
          simpa [abs_of_neg e.2] using hasPVFP_words hne ha 0 1 0 0 [(1, w.map (c · y))]
            (by simpa using hn ((hW w hw).2 p hp) (hW w hw).1)
      refine Eq.mp (congrArg _ ?_) H
      rw [← add_zero (List.sum (W.map fun w => κ w * V _)), ← mul_zero (π ^ 2 / 2), ← hA,
        ← List.sum_map_mul_left, ← List.sum_map_add]
      refine congrArg _ (List.map_congr_left fun w hw => ?_)
      rw [← hV _ (e.1 ▸ (hW w hw).2 p hp), pvWords, ite_eq_left ⟨rfl, e.2⟩, List.tail_cons]
      ring
    · refine hS _ _ fun w hw => ?_
      have hi : 0 ≤ c p.2 y := by
        by_cases e' : p.2 = d
        · exact e' ▸ not_lt.1 fun h => e ⟨e', h⟩
        · exact h0 _ (((hW w hw).2 p hp).1 _ (by simp)) e'
      rw [← hV _ ((hW w hw).2 p hp), pvWords, ite_eq_right (by simpa using e), List.map_cons]
      exact hasPVFP_word_pole ha hi (hn ((hW w hw).2 p hp) (hW w hw).1)
  -- the double pole
  have h2 : HasPVFP (fun t => B * (t * ((t + c m y) ^ 2)⁻¹ *
      (W.map fun w => κ w * mword (w.map (c · y)) t).sum)) a
        (B * (W.map fun w => κ w * if w = [] then (c m y)⁻¹
          else (V w - V (m :: w.tail)) / (c m y - c (w.headD 0) y)).sum) := by
    by_cases hB0 : B = 0
    · simpa [hB0] using hasPVFP_zero ha
    obtain ⟨hm, hmd, hw⟩ := hB hB0
    refine HasPVFP.const_mul ?_ B
    simp only [← List.sum_map_mul_left, mul_left_comm _ (κ _)]
    refine hS _ _ fun w hwW => ?_
    obtain ⟨hw, hx⟩ := hw w hwW
    have hdw := (hW w hwW).1
    have H := hasPVFP_words ha.ne' hm 0 0 0 1 [(1, w.map (c · y))] (by simpa using hn hw hdw)
    simp only [abs_of_pos ha, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul,
      zero_add, add_zero, one_mul] at H
    refine Eq.mp (congrArg _ ?_) H
    match w, hw, hx, hdw with
    | [], _, _, _ => simp [mwordPole, mwordPoles]
    | x :: v, hw, hx, hdw =>
      have h6 := hJ _ (hw.sublist (.cons_cons m (List.sublist_cons_self x v)))
        (by simpa [hmd.symm] using fun h => hdw (by simp [h]))
      have h7 := hJ _ (hw.sublist (List.sublist_cons_self m _)) hdw
      have h8 : mwordPoles (c m y) (v.map (c · y)) 0 = mwordInf (c m y :: v.map (c · y)) := by
        cases v <;> rfl
      simp only [List.map_cons] at h6 h7
      simp [mwordPole, mwordPoles, mwordPoleStep, hx x (by simp), h8, h6, h7]
  -- the sum over the poles
  have h3 : ∀ P : List (ℝ × ℕ), (P.map fun p => p.1 * (W.map fun w => κ w * V (p.2 :: w)).sum).sum =
      (W.map fun w => κ w * (P.map fun p => p.1 * V (p.2 :: w)).sum).sum := by
    intro P
    induction P with
    | nil => simp
    | cons p P ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, List.sum_map_add]
      rw [ih, ← List.sum_map_mul_left]
      simp only [mul_left_comm p.1]
  have H := (hasPVFP_list ha P fun p hp => (h1 p hp).const_mul p.1).add h2
  rw [h3, ← List.sum_map_mul_left, ← List.sum_map_add] at H
  convert H using 1
  · funext t
    generalize (W.map fun w => κ w * mword (w.map (c · y)) t).sum = S
    rw [mul_add, add_mul, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
    exact congrArg₂ _ (congrArg _ (List.map_congr_left fun p _ => by ring)) (by ring)
  · exact congrArg _ (List.map_congr_left fun w _ => by ring)

end QED.ThreeLoopE
