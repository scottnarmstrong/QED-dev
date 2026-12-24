/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomMarginDataTail
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The margins of the merged set (d) density

In logarithmic coordinates every accepted monomial of the reduced numerator is bounded by
`-(1/16) ∑ |log xᵢ|`, up to a multiple of a quantity `t` controlled by the exponential. The
fourteen extreme exponents are certified by `domWeights`; the others are convex combinations.
-/

public section

namespace QED.ChainProof.SetDModel

/-- Value of an integer row at a point. -/
@[expose] noncomputable def domRowEval : List ℤ → List ℝ → ℝ
  | a :: r, x :: v => a * x + domRowEval r v
  | _, _ => 0

/-- `n r + s` for rows of equal length. -/
@[expose] def domRowAdd (n : ℕ) : List ℤ → List ℤ → List ℤ
  | a :: r, b :: s => (n * a + b) :: domRowAdd n r s
  | _, _ => []

/-- The weighted sum of rows, added to `s`. -/
@[expose] def domCombine : List ℕ → List (List ℤ) → List ℤ → List ℤ
  | n :: w, r :: l, s => domRowAdd n r (domCombine w l s)
  | _, _, s => s

private theorem eval_rowAdd (n : ℕ) : ∀ (r s : List ℤ) (v : List ℝ), r.length = v.length →
    s.length = v.length → domRowEval (domRowAdd n r s) v = n * domRowEval r v + domRowEval s v
  | [], [], [], _, _ => by simp [domRowAdd, domRowEval]
  | a :: r, b :: s, x :: v, hr, hs => by
    have := eval_rowAdd n r s v (by simpa using hr) (by simpa using hs)
    simp only [domRowAdd, domRowEval, this]
    push_cast
    ring
  | [], _ :: _, [], _, h => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | [], _, _ :: _, h, _ => by simp at h
  | _, [], _ :: _, _, h => by simp at h

private theorem length_rowAdd (n : ℕ) : ∀ (r s : List ℤ), r.length = s.length →
    (domRowAdd n r s).length = s.length
  | [], [], _ => rfl
  | a :: r, b :: s, h => by
    simpa [domRowAdd] using length_rowAdd n r s (by simpa using h)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem combine_sound {v : List ℝ} {t : ℝ} : ∀ (w : List ℕ) (l : List (List ℤ))
    (s : List ℤ), (∀ r ∈ l, r.length = v.length ∧ domRowEval r v ≤ t) → s.length = v.length →
    0 ≤ t → (domCombine w l s).length = v.length ∧
      domRowEval (domCombine w l s) v ≤ w.sum * t + domRowEval s v
  | [], l, s, _, hs, ht => by simp [domCombine, hs]
  | n :: w, [], s, _, hs, ht => by
    simp only [domCombine, hs, true_and, le_add_iff_nonneg_left]
    positivity
  | n :: w, r :: l, s, h, hs, ht => by
    obtain ⟨h1, h2⟩ := combine_sound w l s (fun r hr => h r (List.mem_cons_of_mem _ hr)) hs ht
    obtain ⟨hr1, hr2⟩ := h r List.mem_cons_self
    refine ⟨(length_rowAdd n _ _ (hr1.trans h1.symm)).trans h1, ?_⟩
    rw [domCombine, eval_rowAdd n _ _ v hr1 h1, List.sum_cons, Nat.cast_add, add_mul, add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg n)) h2

/-- The row stating that the closed-loop ratio `k` is not small. -/
@[expose] def domCaseRow (k : ℕ) : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, if k = 0 then -1 else 0, if k = 1 then -1 else 0,
    if k = 2 then -1 else 0]

/-- The row of `log xᵢ`. -/
@[expose] def domLogRow (i : ℕ) : List ℤ :=
  [if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0,
    if i = 3 then 1 else 0, if i = 4 then 1 else 0, 0, 0, if 5 ≤ i then 1 else 0,
    if i = 5 then 1 else 0, if i = 6 then 1 else 0, if i = 7 then 1 else 0]

/-- Four times the logarithm of the majorant at given exponents. -/
@[expose] def domGoalRow : List ℤ → List ℤ
  | [j, a, b, i, l] => [4, 4, 4, 4, 4, -8 - 2 * a, -8 - 2 * b, 16 - 4 * j, 8 + 4 * i, 8, 8 + 4 * l]
  | _ => []

private def zeroRow : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The kernel check of all certificates. -/
private def marginCheck : Bool :=
  (List.zip domExtreme domWeights).all fun p =>
    (List.zip (List.range 48) p.2).all fun q =>
      let k := q.1 / 16
      let i := q.1 % 16 / 2
      let g := domGoalRow p.1
      let g' := if q.1 % 2 = 0 then domRowAdd 2 (domLogRow i) g
        else domRowAdd 1 ((domLogRow i).map fun a => -2 * a) g
      decide (domCombine q.2 (domRows ++ [domCaseRow k]) zeroRow = g') && decide (q.2.sum ≤ 58)

private theorem marginCheck_true : marginCheck = true := by decide +kernel

private theorem lengths_ok : domWeights.length = 14 ∧ ∀ l ∈ domWeights, l.length = 48 := by
  decide +kernel

private theorem rows_length : ∀ r ∈ domRows, r.length = 11 := by decide +kernel

/-- The slope certificate: `8 X₀ + … - 20 A - 20 S - 20 Σ` in terms of the rows. -/
private def slopeGoal : List ℤ := [8, 8, 8, 8, 8, -20, -20, 4, 8, 8, 8]

private theorem slopeCheck_true : ((List.zip (List.range 3) domSlopeWeights).all fun q =>
    decide (domCombine q.2 (domRows ++ [domCaseRow q.1]) zeroRow = slopeGoal) &&
      decide (q.2.sum ≤ 56)) = true := by decide +kernel

private theorem case_length (k : ℕ) : (domCaseRow k).length = 11 := rfl

private theorem eval_zero {v : List ℝ} (hv : v.length = 11) : domRowEval zeroRow v = 0 := by
  match v, hv with
  | [a, b, c, d, e, f, g, h, i, j, k], _ => simp [zeroRow, domRowEval]

private theorem combine_le {v : List ℝ} {t : ℝ} (hv : v.length = 11) (ht : 0 ≤ t)
    (hr : ∀ r ∈ domRows, domRowEval r v ≤ t) {k : ℕ} (hk : domRowEval (domCaseRow k) v ≤ t)
    {w : List ℕ} {g : List ℤ} {n : ℕ}
    (h : domCombine w (domRows ++ [domCaseRow k]) zeroRow = g) (hw : w.sum ≤ n) :
    domRowEval g v ≤ n * t := by
  have h1 := (combine_sound (v := v) (t := t) w (domRows ++ [domCaseRow k]) zeroRow (by
    intro r hr'
    rcases List.mem_append.mp hr' with h' | h'
    · exact ⟨(rows_length r h').trans hv.symm, hr r h'⟩
    · rw [List.mem_singleton.mp h']
      exact ⟨(case_length k).trans hv.symm, hk⟩) hv.symm ht).2
  rw [h, eval_zero hv, add_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) ht)

private theorem extreme_le {v : List ℝ} {t : ℝ} (hv : v.length = 11) (ht : 0 ≤ t)
    (hr : ∀ r ∈ domRows, domRowEval r v ≤ t) {k : ℕ} (hk3 : k < 3)
    (hk : domRowEval (domCaseRow k) v ≤ t) {p : List ℤ} (hp : p ∈ domExtreme) {i : ℕ}
    (hi : i < 8) : domRowEval (domRowAdd 2 (domLogRow i) (domGoalRow p)) v ≤ 58 * t ∧
      domRowEval (domRowAdd 1 ((domLogRow i).map fun a => -2 * a) (domGoalRow p)) v ≤ 58 * t := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
  have hn' : n < domWeights.length := by rw [lengths_ok.1]; exact hn
  have hz : (domExtreme[n], domWeights[n]) ∈ List.zip domExtreme domWeights := by
    refine List.mem_iff_getElem.mpr ⟨n, by simp [hn, hn'], List.getElem_zip⟩
  have hc := List.all_eq_true.mp (show ((List.zip domExtreme domWeights).all fun p =>
    (List.zip (List.range 48) p.2).all fun q =>
      let k := q.1 / 16
      let i := q.1 % 16 / 2
      let g := domGoalRow p.1
      let g' := if q.1 % 2 = 0 then domRowAdd 2 (domLogRow i) g
        else domRowAdd 1 ((domLogRow i).map fun a => -2 * a) g
      decide (domCombine q.2 (domRows ++ [domCaseRow k]) zeroRow = g') &&
        decide (q.2.sum ≤ 58)) = true from marginCheck_true) _ hz
  have hl := lengths_ok.2 _ (List.getElem_mem hn')
  have key (m : ℕ) (hm : m < 48) :
      domCombine (domWeights[n][m]'(by rw [hl]; exact hm))
        (domRows ++ [domCaseRow (m / 16)]) zeroRow = (if m % 2 = 0 then
          domRowAdd 2 (domLogRow (m % 16 / 2)) (domGoalRow domExtreme[n]) else
          domRowAdd 1 ((domLogRow (m % 16 / 2)).map fun a => -2 * a) (domGoalRow domExtreme[n])) ∧
        (domWeights[n][m]'(by rw [hl]; exact hm)).sum ≤ 58 := by
    have hm' : (m, domWeights[n][m]'(by rw [hl]; exact hm)) ∈
        List.zip (List.range 48) domWeights[n] :=
      List.mem_iff_getElem.mpr ⟨m, by simp [hl, hm], by simp⟩
    have := List.all_eq_true.mp hc _ hm'
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have ka := key (16 * k + 2 * i) (by omega)
  have kb := key (16 * k + 2 * i + 1) (by omega)
  rw [show (16 * k + 2 * i) / 16 = k by omega, show (16 * k + 2 * i) % 16 / 2 = i by omega,
    show (16 * k + 2 * i) % 2 = 0 by omega, ite_eq_left rfl] at ka
  rw [show (16 * k + 2 * i + 1) / 16 = k by omega, show (16 * k + 2 * i + 1) % 16 / 2 = i by omega,
    show (16 * k + 2 * i + 1) % 2 = 1 by omega, ite_eq_right (by norm_num)] at kb
  exact ⟨by exact_mod_cast combine_le hv ht hr hk ka.1 ka.2,
    by exact_mod_cast combine_le hv ht hr hk kb.1 kb.2⟩

variable {x : Fin 5 → ℝ} {A S G l₅ l₆ l₇ t : ℝ}

/-- The point in the coordinates `X₀, …, X₄, A, S, Σ, L₅, L₆, L₇`. -/
@[expose] def domLogPoint (x : Fin 5 → ℝ) (A S G l₅ l₆ l₇ : ℝ) : List ℝ :=
  [x 0, x 1, x 2, x 3, x 4, A, S, G, l₅, l₆, l₇]

/-- The sum of the absolute logarithms. -/
@[expose] noncomputable def domLogSize (x : Fin 5 → ℝ) (G l₅ l₆ l₇ : ℝ) : ℝ :=
  |x 0| + |x 1| + |x 2| + |x 3| + |x 4| + |G + l₅| + |G + l₆| + |G + l₇|

/-- The logarithm of the majorant at given exponents. -/
@[expose] noncomputable def domGoal (x : Fin 5 → ℝ) (A S G l₅ l₆ l₇ j a b i k : ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4 - (2 + a / 2) * A - (2 + b / 2) * S + (4 - j) * G + (2 + i) * l₅ +
    2 * l₆ + (2 + k) * l₇

private theorem abs_row {y g c : ℝ} (h1 : 2 * y + g ≤ c) (h2 : -2 * y + g ≤ c) :
    2 * |y| + g ≤ c := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

private theorem case_exists (hc : -l₅ ≤ t ∨ -l₆ ≤ t ∨ -l₇ ≤ t) :
    ∃ c < 3, domRowEval (domCaseRow c) (domLogPoint x A S G l₅ l₆ l₇) ≤ t := by
  rcases hc with h | h | h
  · exact ⟨0, by norm_num, by simpa [domCaseRow, domLogPoint, domRowEval] using h⟩
  · exact ⟨1, by norm_num, by simpa [domCaseRow, domLogPoint, domRowEval] using h⟩
  · exact ⟨2, by norm_num, by simpa [domCaseRow, domLogPoint, domRowEval] using h⟩

private theorem extreme_goal (ht : 0 ≤ t)
    (hr : ∀ r ∈ domRows, domRowEval r (domLogPoint x A S G l₅ l₆ l₇) ≤ t)
    (hc : -l₅ ≤ t ∨ -l₆ ≤ t ∨ -l₇ ≤ t) {j a b i k : ℤ} (hp : [j, a, b, i, k] ∈ domExtreme) :
    domGoal x A S G l₅ l₆ l₇ j a b i k ≤ -(1 / 16) * domLogSize x G l₅ l₆ l₇ + 29 / 2 * t := by
  obtain ⟨c, hc3, hc⟩ := case_exists hc
  have key (n : ℕ) (hn : n < 8) := extreme_le (v := domLogPoint x A S G l₅ l₆ l₇) rfl ht hr hc3 hc
    hp hn
  have h0 := key 0 (by norm_num)
  have h1 := key 1 (by norm_num)
  have h2 := key 2 (by norm_num)
  have h3 := key 3 (by norm_num)
  have h4 := key 4 (by norm_num)
  have h5 := key 5 (by norm_num)
  have h6 := key 6 (by norm_num)
  have h7 := key 7 (by norm_num)
  simp [domLogRow, domLogPoint, domRowEval, domRowAdd, domGoalRow] at h0 h1 h2 h3 h4 h5 h6 h7
  have a0 := abs_row (y := x 0) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h0.1]) (by unfold domGoal; linarith [h0.2])
  have a1 := abs_row (y := x 1) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h1.1]) (by unfold domGoal; linarith [h1.2])
  have a2 := abs_row (y := x 2) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h2.1]) (by unfold domGoal; linarith [h2.2])
  have a3 := abs_row (y := x 3) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h3.1]) (by unfold domGoal; linarith [h3.2])
  have a4 := abs_row (y := x 4) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h4.1]) (by unfold domGoal; linarith [h4.2])
  have a5 := abs_row (y := G + l₅) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h5.1]) (by unfold domGoal; linarith [h5.2])
  have a6 := abs_row (y := G + l₆) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h6.1]) (by unfold domGoal; linarith [h6.2])
  have a7 := abs_row (y := G + l₇) (g := 4 * domGoal x A S G l₅ l₆ l₇ j a b i k) (c := 58 * t)
    (by unfold domGoal; linarith [h7.1]) (by unfold domGoal; linarith [h7.2])
  unfold domLogSize
  linarith

/-- The regulator factor grows at most like a power of the exponential quantity. -/
theorem domSlope_le (ht : 0 ≤ t)
    (hr : ∀ r ∈ domRows, domRowEval r (domLogPoint x A S G l₅ l₆ l₇) ≤ t)
    (hc : -l₅ ≤ t ∨ -l₆ ≤ t ∨ -l₇ ≤ t) :
    2 * (x 0 + x 1 + x 2 + x 3 + x 4) - 5 * A - 5 * S + G + 2 * l₅ + 2 * l₆ + 2 * l₇ ≤
      14 * t := by
  obtain ⟨c, hc3, hc⟩ := case_exists hc
  have h3 : domSlopeWeights.length = 3 := by decide
  have hm : (c, domSlopeWeights[c]'(by omega)) ∈ List.zip (List.range 3) domSlopeWeights :=
    List.mem_iff_getElem.mpr ⟨c, by simp [h3, hc3], by simp⟩
  have h := List.all_eq_true.mp slopeCheck_true _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := combine_le (v := domLogPoint x A S G l₅ l₆ l₇) rfl ht hr hc h.1 h.2
  simp [slopeGoal, domLogPoint, domRowEval] at h1
  linarith

section Hull

variable {W A S G l₅ l₇ R P Q : ℝ} {a b : ℕ}

private theorem hull_zero_low
    (e0 : W - 1 * S ≤ R) (e1 : W - 5 * S ≤ R) (e2 : W - 9 * S + 2 * l₇ ≤ R) (e3 : W - 1 * A ≤ R)
    (e4 : W - 4 * A - 5 * S ≤ R) (e5 : W - 7 * A ≤ R) (h7 : l₇ ≤ 0) (p5 : P ≤
    ((a - 6) / 2 : ℕ) * l₅) (p7 : Q ≤ ((b - 4) / 2 : ℕ) * l₇) (h0 : 1 ≤ a + b)
    (h1 : a + b ≤ 9) (ha' : a ≤ 3) :
    W - a * A - b * S + P + Q ≤ R := by
  have hb : b ≤ 9 := by omega
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | (norm_num at p5 p7 ⊢; linarith)

private theorem hull_zero_high
    (e3 : W - 1 * A ≤ R) (e4 : W - 4 * A - 5 * S ≤ R) (e5 : W - 7 * A ≤ R)
    (e6 : W - 7 * A - 2 * S ≤ R) (e7 : W - 9 * A + 1 * l₅ ≤ R) (h5 : l₅ ≤ 0)
    (p5 : P ≤ ((a - 6) / 2 : ℕ) * l₅) (p7 : Q ≤ ((b - 4) / 2 : ℕ) * l₇) (h0 : 1 ≤ a + b)
    (h1 : a + b ≤ 9) (ha : 4 ≤ a) :
    W - a * A - b * S + P + Q ≤ R := by
  have ha' : a ≤ 9 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | (norm_num at p5 p7 ⊢; linarith)

private theorem hull_one
    (e0 : W - 1 * S ≤ R) (e1 : W - 5 * S ≤ R) (e2 : W - 9 * S + 2 * l₇ ≤ R) (e3 : W - 1 * A ≤ R)
    (e4 : W - 4 * A - 5 * S ≤ R) (e8 : W - 7 * A - 1 * G ≤ R)
    (e9 : W - 5 * S - 2 * G ≤ R) (e10 : W - 1 * S - 3 * G ≤ R) (e11 : W - 3 * S - 3 * G ≤ R)
    (e12 : W - 1 * A - 3 * G ≤ R) (p5 : P ≤ ((a - 6) / 2 : ℕ) * l₅) (p7 : Q ≤
    ((b - 4) / 2 : ℕ) * l₇) (h0 : 1 ≤ a + b)
    (h1 : a + b ≤ 7) :
    W - a * A - b * S - 1 * G + P + Q ≤ R := by
  have ha' : a ≤ 7 := by omega
  have hb : b ≤ 7 := by omega
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | (norm_num at p5 p7 ⊢; linarith)

private theorem hull_two
    (e0 : W - 1 * S ≤ R) (e3 : W - 1 * A ≤ R) (e8 : W - 7 * A - 1 * G ≤ R)
    (e9 : W - 5 * S - 2 * G ≤ R) (e10 : W - 1 * S - 3 * G ≤ R)
    (e11 : W - 3 * S - 3 * G ≤ R) (e12 : W - 1 * A - 3 * G ≤ R) (e13 : W - 3 * A - 3 * G ≤ R)
    (p5 : P ≤ ((a - 6) / 2 : ℕ) * l₅)
    (p7 : Q ≤ ((b - 4) / 2 : ℕ) * l₇) (h0 : 1 ≤ a + b) (h1 : a + b ≤ 5) :
    W - a * A - b * S - 2 * G + P + Q ≤ R := by
  have ha' : a ≤ 5 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | (norm_num at p5 p7 ⊢; linarith)

private theorem hull_three
    (e10 : W - 1 * S - 3 * G ≤ R) (e11 : W - 3 * S - 3 * G ≤ R) (e12 : W - 1 * A - 3 * G ≤ R)
    (e13 : W - 3 * A - 3 * G ≤ R) (p5 : P ≤ ((a - 6) / 2 : ℕ) * l₅)
    (p7 : Q ≤ ((b - 4) / 2 : ℕ) * l₇) (h0 : 1 ≤ a + b) (h1 : a + b ≤ 3) :
    W - a * A - b * S - 3 * G + P + Q ≤ R := by
  have ha' : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | (norm_num at p5 p7 ⊢; linarith)

private theorem hull_all {j : ℕ}
    (e0 : W - 1 * S ≤ R) (e1 : W - 5 * S ≤ R)
    (e2 : W - 9 * S + 2 * l₇ ≤ R) (e3 : W - 1 * A ≤ R)
    (e4 : W - 4 * A - 5 * S ≤ R) (e5 : W - 7 * A ≤ R)
    (e6 : W - 7 * A - 2 * S ≤ R) (e7 : W - 9 * A + 1 * l₅ ≤ R)
    (e8 : W - 7 * A - 1 * G ≤ R) (e9 : W - 5 * S - 2 * G ≤ R)
    (e10 : W - 1 * S - 3 * G ≤ R) (e11 : W - 3 * S - 3 * G ≤ R)
    (e12 : W - 1 * A - 3 * G ≤ R) (e13 : W - 3 * A - 3 * G ≤ R)
    (h5 : l₅ ≤ 0) (h7 : l₇ ≤ 0) (p5 : P ≤ ((a - 6) / 2 : ℕ) * l₅)
    (p7 : Q ≤ ((b - 4) / 2 : ℕ) * l₇) (h6 : 1 ≤ a + b) (h3 : a + b + 2 * j ≤ 9) (hj : j ≤ 3) :
    W - a * A - b * S - j * G + P + Q ≤ R := by
  interval_cases j
  · rw [Nat.cast_zero, zero_mul, sub_zero]
    rcases le_or_gt 4 a with ha | ha
    · exact hull_zero_high e3 e4 e5 e6 e7 h5 p5 p7 h6 h3 ha
    · exact hull_zero_low e0 e1 e2 e3 e4 e5 h7 p5 p7 h6 h3 (by omega)
  · rw [Nat.cast_one]
    exact hull_one e0 e1 e2 e3 e4 e8 e9 e10 e11 e12 p5 p7 h6 (by omega)
  · exact hull_two e0 e3 e8 e9 e10 e11 e12 e13 p5 p7 h6 (by omega)
  · exact hull_three e10 e11 e12 e13 p5 p7 h6 (by omega)

end Hull

/-- Every accepted monomial has a margin in all eight logarithmic directions. -/
theorem domGoal_le (ht : 0 ≤ t)
    (hr : ∀ r ∈ domRows, domRowEval r (domLogPoint x A S G l₅ l₆ l₇) ≤ t)
    (hc : -l₅ ≤ t ∨ -l₆ ≤ t ∨ -l₇ ≤ t) (h5 : l₅ ≤ 0) (h7 : l₇ ≤ 0) {j a b i k : ℕ}
    (h1 : a ≤ 2 * i + 7) (h2 : b ≤ 2 * k + 5) (h3 : a + b + 2 * j ≤ 9) (h4 : 2 * j ≤ 7)
    (h6 : 1 ≤ a + b) :
    domGoal x A S G l₅ l₆ l₇ j a b i k ≤ -(1 / 16) * domLogSize x G l₅ l₆ l₇ + 29 / 2 * t := by
  have mono (m n : ℕ) (hm : m ≤ n) {l : ℝ} (hl : l ≤ 0) : (n : ℝ) * l ≤ m * l :=
    mul_le_mul_of_nonpos_right (by exact_mod_cast hm) hl
  have p5 : (i : ℝ) * l₅ ≤ ((a - 6) / 2 : ℕ) * l₅ := mono _ _ (by omega) h5
  have p7 : (k : ℝ) * l₇ ≤ ((b - 4) / 2 : ℕ) * l₇ := mono _ _ (by omega) h7
  have hg (j a b i k : ℝ) : domGoal x A S G l₅ l₆ l₇ j a b i k =
      domGoal x A S G l₅ l₆ l₇ 0 0 0 0 0 - a * (A / 2) - b * (S / 2) - j * G +
      i * l₅ + k * l₇ := by unfold domGoal; ring
  have form {j a b i k : ℤ} (hp : [j, a, b, i, k] ∈ domExtreme) :=
    (hg j a b i k).ge.trans (extreme_goal ht hr hc hp)
  rw [hg]
  exact hull_all
    (by have h := @form 0 0 1 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 0 5 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 0 9 0 2 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 1 0 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 4 5 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 7 0 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 7 2 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 0 9 0 1 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 1 7 0 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 2 0 5 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 3 0 1 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 3 0 3 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 3 1 0 0 0 (by decide)
        push_cast at h; linarith only [h])
    (by have h := @form 3 3 0 0 0 (by decide)
        push_cast at h; linarith only [h])
    h5 h7 p5 p7 h6 h3 (by omega)

end QED.ChainProof.SetDModel
