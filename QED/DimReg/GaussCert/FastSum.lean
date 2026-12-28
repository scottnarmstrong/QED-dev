/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.BoundSum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A faster sum for the bound of an integral, for an interval of exponents

The numbers of a line are its kind and two natural numbers `x` and `y`. For the kinds `0`, `1` and
`3` the exponent is between `x / den` and `y / den`; for the kind `2` the exponent is negative and
its absolute value is at least `x / den`. The products are products of natural numbers without
rounding, so the sum has the unit `unit ^ (m + n)` for `m` lines and `n` electrons.

* `gamN`: an upper bound for the Gamma function;
* `totF`: **the sum**;
* `total_le_totF`: **the finite sum of the bound is at most this number**, for all exponents in the
  intervals.
-/

@[expose] public section

open QED.DimReg.LineBound Function
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-! ### Values -/

/-- An upper bound for `Γ (m / den)` if `m` is at most `f * den`. -/
def gamN (den : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => bif Nat.ble m den then divUp den m else bif Nat.ble m (2 * den) then unit else
      mulUp (divUp (m - den) den) (gamN den f (m - den))

/-- An upper bound for `Γ (m / den)`. -/
def gam (den m : ℕ) : ℕ := gamN den (m / den + 1) m

/-- The larger one of two numbers. -/
def maxN (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- An upper bound for the integral of one variable. -/
def oneF (den : ℕ) (r : Row) : ℕ :=
  bif Nat.beq r.1 0 then maxN (gam den r.2.1) (gam den r.2.2) else
    bif Nat.beq r.1 3 then unit else divUp den r.2.1

/-- The product over the lines. -/
def prodF (den : ℕ) : List Row → ℕ
  | [] => 1
  | r :: l => oneF den r * prodF den l

/-- The exponent of a line is raised by a number between `n / den` and `n' / den`. -/
def bumpF (n n' : ℕ) : List Row → ℕ → List Row
  | [], _ => []
  | r :: l, 0 => (r.1, bif Nat.beq r.1 2 then r.2.1 - n' else r.2.1 + n, r.2.2 + n') :: l
  | r :: l, j + 1 => r :: bumpF n n' l j

/-- One electron: the numbers `A` and `B`, the interval of half its exponent, and the lines of its
route. -/
abbrev ElF := ℕ × ℕ × ℕ × ℕ × List ℕ

/-- **The number of the bound.** -/
def totF (den : ℕ) : List ElF → List Row → ℕ
  | [], l => prodF den l
  | e :: es, l => e.1 * totF den es l +
      e.2.1 * (e.2.2.2.2.map fun j => totF den es (bumpF e.2.2.1 e.2.2.2.1 l j)).sum

/-- The largest number that the electrons can add to the exponent of a line. -/
def slk (i : ℕ) : List ElF → ℕ
  | [] => 0
  | e :: es => (bif e.2.2.2.2.any (Nat.beq i) then e.2.2.2.1 else 0) + slk i es

theorem le_maxN_left (a b : ℕ) : a ≤ maxN a b := by
  by_cases h : a ≤ b
  · rw [maxN, ble_eq_true h]; exact h
  · rw [maxN, ble_eq_false h]; exact le_rfl

theorem le_maxN_right (a b : ℕ) : b ≤ maxN a b := by
  by_cases h : a ≤ b
  · rw [maxN, ble_eq_true h]; exact le_rfl
  · rw [maxN, ble_eq_false h]; exact (not_le.1 h).le

theorem ofUnit_mono {v w : ℕ} (h : v ≤ w) : ofUnit v ≤ ofUnit w :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le

theorem Gamma_le_gamN {den : ℕ} (hd : 0 < den) : ∀ {f m : ℕ}, 0 < m → m ≤ f * den →
    Real.Gamma ((m : ℝ) / den) ≤ ofUnit (gamN den f m)
  | 0, m, h0, h => by omega
  | f + 1, m, h0, h => by
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    have hm' : (0 : ℝ) < m := by exact_mod_cast h0
    rw [gamN]
    by_cases h1 : m ≤ den
    · rw [ble_eq_true h1, Bool.cond_true]
      have h2 : gamUp den 1 m = some (divUp den m) := by
        rw [gamUp, beq_eq_false h0.ne', ble_eq_true h1]; rfl
      exact (Gamma_le_gamUp hd h2).2
    rw [ble_eq_false h1, Bool.cond_false]
    by_cases h2 : m ≤ 2 * den
    · rw [ble_eq_true h2, Bool.cond_true]
      have h3 : gamUp den 1 m = some unit := by
        rw [gamUp, beq_eq_false h0.ne', ble_eq_false h1, ble_eq_true h2]; rfl
      exact (Gamma_le_gamUp hd h3).2
    rw [ble_eq_false h2, Bool.cond_false]
    have h3 : 0 < m - den := by omega
    have h4 := Gamma_le_gamN hd (f := f) h3 (by rw [add_mul] at h; omega)
    have h5 : (0 : ℝ) < ((m - den : ℕ) : ℝ) / den := by
      have : (0 : ℝ) < ((m - den : ℕ) : ℝ) := by exact_mod_cast h3
      positivity
    have h6 : (m : ℝ) / den = ((m - den : ℕ) : ℝ) / den + 1 := by
      rw [Nat.cast_sub (by omega)]
      field_simp
      ring
    rw [h6, Real.Gamma_add_one h5.ne']
    exact mul_le_mulUp (Real.Gamma_pos_of_pos h5).le (div_le_divUp _ hd) h4

theorem Gamma_le_gam {den m : ℕ} (hd : 0 < den) (hm : 0 < m) :
    Real.Gamma ((m : ℝ) / den) ≤ ofUnit (gam den m) :=
  Gamma_le_gamN hd hm (Nat.lt_div_mul_add hd |>.le.trans (by rw [add_mul, one_mul]))

/-- The Gamma function on an interval. -/
theorem Gamma_le_max {den x y : ℕ} (hd : 0 < den) (hx : 0 < x) {b : ℝ} (h1 : (x : ℝ) ≤ b * den)
    (h2 : b * den ≤ y) : Real.Gamma b ≤ ofUnit (maxN (gam den x) (gam den y)) := by
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy : 0 < y := by exact_mod_cast hx'.trans_le (h1.trans h2)
  have h3 : b ∈ Set.Icc ((x : ℝ) / den) (y / den) :=
    ⟨(div_le_iff₀ hd').2 h1, (le_div_iff₀ hd').2 h2⟩
  have h4 := ConvexOn.le_max_of_mem_Icc Real.convexOn_Gamma (x := (x : ℝ) / den)
    (y := (y : ℝ) / den)
    (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h3
  refine h4.trans (max_le ?_ ?_)
  · exact (Gamma_le_gam hd hx).trans (ofUnit_mono (le_maxN_left _ _))
  · exact (Gamma_le_gam hd hy).trans (ofUnit_mono (le_maxN_right _ _))

/-- The exponent `b` belongs to the numbers of the line, and `s` can still be added to it. -/
def RowIn (den : ℕ) (r : Row) (b : ℝ) (s : ℕ) : Prop := r.1 ≤ 3 ∧
  (r.1 = 2 → s < r.2.1 ∧ (r.2.1 : ℝ) ≤ -(b * den)) ∧
    (r.1 ≠ 2 → 0 < r.2.1 ∧ (r.2.1 : ℝ) ≤ b * den ∧ b * den ≤ r.2.2)

theorem kindVal_le_oneF {den : ℕ} (hd : 0 < den) {r : Row} {b : ℝ} {s : ℕ}
    (h : RowIn den r b s) : kindVal r.1 b ≤ ENNReal.ofReal (ofUnit (oneF den r)) := by
  obtain ⟨k, x, y⟩ := r
  obtain ⟨h0, h1, h2⟩ := h
  simp only at h0 h1 h2 ⊢
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  unfold kindVal oneF
  simp only
  by_cases h3 : k = 2
  · subst h3
    obtain ⟨h4, h5⟩ := h1 rfl
    have hx : 0 < x := by omega
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h6 : 0 < -b := by
      have : 0 < -b * den := by linarith
      exact pos_of_mul_pos_left this hd'.le
    have h7 : b < 0 := by linarith
    simp only [show ¬ (2 = 0) by norm_num, show ¬ (2 = 1) by norm_num, ite_false, ite_true, h7,
      show Nat.beq 2 0 = false from rfl, show Nat.beq 2 3 = false from rfl, Bool.cond_false]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (div_le_divUp den hx))
    rw [div_le_div_iff₀ h6 hx']
    linarith
  obtain ⟨h4, h5, h6⟩ := h2 h3
  have hx' : (0 : ℝ) < x := by exact_mod_cast h4
  have h7 : 0 < b := pos_of_mul_pos_left (hx'.trans_le h5) hd'.le
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 3 := by omega
  · simp only [ite_true, h7, Nat.beq_refl, Bool.cond_true]
    exact ENNReal.ofReal_le_ofReal (Gamma_le_max hd h4 h5 h6)
  · simp only [show ¬ (1 = 0) by norm_num, ite_false, ite_true, h7,
      show Nat.beq 1 0 = false from rfl, show Nat.beq 1 3 = false from rfl, Bool.cond_false]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (div_le_divUp den h4))
    rw [div_le_div_iff₀ h7 hx']
    linarith
  · simp [ofUnit_unit, show Nat.beq 3 0 = false from rfl]

/-! ### The sum -/

theorem prod_le_prodF {den : ℕ} (hd : 0 < den) {f : ℕ → ℝ≥0∞} : ∀ {l : List Row},
    (∀ i < l.length, f i ≤ ENNReal.ofReal (ofUnit (oneF den (l.getD i (0, 0, 0))))) →
      ∏ i ∈ Finset.range l.length, f i ≤
        ENNReal.ofReal ((prodF den l : ℝ) / (unit : ℝ) ^ l.length)
  | [], _ => by simp [prodF]
  | r :: l, h => by
    rw [List.length_cons, Finset.prod_range_succ', mul_comm]
    have h1 := prod_le_prodF hd (f := fun i => f (i + 1)) (l := l) fun i hi => by
      simpa using h (i + 1) (by simpa using hi)
    refine (mul_le_mul' (h 0 (by simp)) h1).trans ?_
    rw [← ENNReal.ofReal_mul (ofUnit_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [List.getD_cons_zero, ofUnit, prodF, pow_succ']
    push_cast
    rw [div_mul_div_comm]

theorem length_bumpF (n n' : ℕ) : ∀ (l : List Row) (j : ℕ), (bumpF n n' l j).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => by simp [bumpF, length_bumpF n n' l j]

theorem getD_bumpF (n n' : ℕ) (r₀ : Row) : ∀ (l : List Row) (j i : ℕ), j < l.length →
    (bumpF n n' l j).getD i r₀ = if i = j then
      ((l.getD i r₀).1, bif Nat.beq (l.getD i r₀).1 2 then (l.getD i r₀).2.1 - n' else
        (l.getD i r₀).2.1 + n, (l.getD i r₀).2.2 + n') else l.getD i r₀
  | r :: l, 0, 0, _ => by simp [bumpF]
  | r :: l, 0, i + 1, _ => by simp [bumpF]
  | r :: l, j + 1, 0, _ => by simp [bumpF]
  | r :: l, j + 1, i + 1, h => by
    simpa [bumpF] using getD_bumpF n n' r₀ l j i (by simpa using h)

/-- **The sum is at most the computed number.** The electrons are the lines of the kind `3`; the
data of the electron `e` are `d e`. -/
theorem total_le_totF {N den : ℕ} (hd : 0 < den) {O : Finset (Fin N)} {k : Fin N → ℕ}
    (hk : ∀ i ∉ O, k i = 3) {A B : Fin N → ℝ≥0∞} {α : Fin N → ℝ} {K : Fin N → List (Fin N)}
    {d : Fin N → ElF} (hA : ∀ e, k e = 3 → A e ≤ ENNReal.ofReal (ofUnit (d e).1))
    (hB : ∀ e, k e = 3 → B e ≤ ENNReal.ofReal (ofUnit (d e).2.1))
    (hα : ∀ e, k e = 3 → ((d e).2.2.1 : ℝ) ≤ α e * den ∧ α e * den ≤ (d e).2.2.2.1)
    (hK : ∀ e, k e = 3 → (K e).map Fin.val = (d e).2.2.2.2) :
    ∀ (l : List (Fin N)) (b : Fin N → ℝ) (r : List Row), (∀ e ∈ l, k e = 3) → r.length = N →
      (∀ i : Fin N, (r.getD i (0, 0, 0)).1 = k i ∧
        RowIn den (r.getD i (0, 0, 0)) (b i) (slk i (l.map d))) →
          total (fun i => kindVal (k i)) O A B α K l b ≤
            ENNReal.ofReal ((totF den (l.map d) r : ℝ) / (unit : ℝ) ^ (N + l.length))
  | [], b, r, _, hr, hb => by
    subst hr
    rw [total]
    have h1 : ∏ i ∈ O, kindVal (k i) (b i) = ∏ i, kindVal (k i) (b i) :=
      Finset.prod_subset (Finset.subset_univ O) fun i _ hi => by
        rw [hk i hi]
        simp [kindVal]
    let f : ℕ → ℝ≥0∞ := fun i => if hi : i < r.length then kindVal (k ⟨i, hi⟩) (b ⟨i, hi⟩) else 1
    have h2 : ∏ i, kindVal (k i) (b i) = ∏ i ∈ Finset.range r.length, f i := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => by simp [f]
    rw [h1, h2]
    refine prod_le_prodF hd fun i hi => ?_
    have h3 := hb ⟨i, hi⟩
    simp only [f, hi, dite_true]
    rw [← h3.1]
    exact kindVal_le_oneF hd h3.2
  | e :: l, b, r, hl, hr, hb => by
    have he := hl e List.mem_cons_self
    have hl' : ∀ e ∈ l, k e = 3 := fun e he => hl e (List.mem_cons_of_mem _ he)
    have hU : (0 : ℝ) < unit := unit_pos
    have h3 := total_le_totF hd hk hA hB hα hK l b r hl' hr fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hb i
      refine ⟨h1, h2, fun h => ⟨lt_of_le_of_lt ?_ (h3 h).1, (h3 h).2⟩, h4⟩
      rw [List.map_cons, slk]
      omega
    have h4 (j : Fin N) (hj : j ∈ K e) : total (fun i => kindVal (k i)) O A B α K l
        (update b j (b j + α e)) ≤ ENNReal.ofReal ((totF den (l.map d)
          (bumpF (d e).2.2.1 (d e).2.2.2.1 r j) : ℝ) / (unit : ℝ) ^ (N + l.length)) := by
      refine total_le_totF hd hk hA hB hα hK l _ _ hl' (by rw [length_bumpF, hr]) fun i => ?_
      rw [getD_bumpF _ _ _ _ _ _ (by rw [hr]; exact j.2)]
      obtain ⟨h1, h2, h3, h4⟩ := hb i
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, update_self]
        have h5 : (d e).2.2.2.2.any (Nat.beq i) = true := by
          rw [← hK e he, List.any_eq_true]
          exact ⟨i, List.mem_map_of_mem hj, Nat.beq_refl _⟩
        rw [List.map_cons, slk, h5, Bool.cond_true] at h3
        refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
        · obtain ⟨h6, h7⟩ := h3 h
          simp only at h ⊢
          rw [h, Nat.beq_refl, Bool.cond_true]
          refine ⟨by omega, ?_⟩
          rw [Nat.cast_sub (by omega)]
          linarith [(hα e he).2]
        · simp only at h ⊢
          obtain ⟨h6, h7, h8⟩ := h4 h
          rw [beq_eq_false h, Bool.cond_false]
          push_cast
          exact ⟨by omega, by linarith [(hα e he).1], by linarith [(hα e he).2]⟩
      · rw [ite_eq_right fun h => hij (Fin.ext h), update_of_ne hij]
        refine ⟨h1, h2, fun h => ⟨lt_of_le_of_lt ?_ (h3 h).1, (h3 h).2⟩, h4⟩
        rw [List.map_cons, slk]
        omega
    have h5 : ((K e).map fun j => total (fun i => kindVal (k i)) O A B α K l
        (update b j (b j + α e))).sum ≤ ENNReal.ofReal ((((d e).2.2.2.2.map fun j =>
          totF den (l.map d) (bumpF (d e).2.2.1 (d e).2.2.2.1 r j)).sum : ℝ) /
            (unit : ℝ) ^ (N + l.length)) := by
      rw [← hK e he, List.map_map]
      clear hb
      revert h4
      induction K e with
      | nil => simp
      | cons j K' ih =>
        intro h4
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (h4 j List.mem_cons_self)
          (ih fun j hj => h4 j (List.mem_cons_of_mem _ hj))
    have h6 : ((totF den ((e :: l).map d) r : ℕ) : ℝ) / (unit : ℝ) ^ (N + (e :: l).length) =
        ofUnit (d e).1 * ((totF den (l.map d) r : ℝ) / (unit : ℝ) ^ (N + l.length)) +
          ofUnit (d e).2.1 * ((((d e).2.2.2.2.map fun j => totF den (l.map d)
            (bumpF (d e).2.2.1 (d e).2.2.2.1 r j)).sum : ℝ) / (unit : ℝ) ^ (N + l.length)) := by
      rw [List.map_cons, totF, List.length_cons, ← add_assoc, pow_succ', ofUnit, ofUnit]
      push_cast
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
    rw [total, h6, ENNReal.ofReal_add (mul_nonneg (ofUnit_nonneg _) (by positivity))
      (mul_nonneg (ofUnit_nonneg _) (by positivity)), ENNReal.ofReal_mul (ofUnit_nonneg _),
      ENNReal.ofReal_mul (ofUnit_nonneg _)]
    exact add_le_add (mul_le_mul' (hA e he) h3) (mul_le_mul' (hB e he) h5)

end QED.DimReg.GaussCert

end
