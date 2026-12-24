/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily
public import QED.ThreeLoopE.SetEI1H8Roots
public import QED.ThreeLoopE.SetEI1H8Table
public import QED.ThreeLoopE.SetEI1IdPfRow
public import QED.ThreeLoopE.SetEI1IdRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The roots of the kernels of side B

* `I1IdDom h D k m`: the conditions on the parameters; the root `m` of `k (D + k)` is an argument.
* `i1IdKer_ne`: the kernels `1, …, 20` are not zero.
* `i1IdZ`: the positive roots `-i1IdKer i`. `i1IdZ_root`: a kernel is positive or gives a root.
* `i1IdKer'`: the kernels with the value `1` for the indices from `21` on, `i1IdY'` the words in
  them. `i1IdY'_mult`: these words respect shuffle products; `i1IdY_eq`: they are the words `i1IdY`
  if all letters are below `21`.
* `i1IdY_gt`, `i1IdY_lt`: the words of `WB1` in the two charts are words `i1IdY`.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

/-- The conditions on the parameters for the kernels of side B. -/
structure I1IdDom (h D k m : ℝ) : Prop where
  /-- `h` is positive. -/
  hh : 0 < h
  /-- `k` is positive. -/
  hk : 0 < k
  /-- `D + k` is positive. -/
  hG : 0 < D + k
  /-- `h + D` is positive. -/
  hH : 0 < h + D
  /-- The point is not on the diagonal. -/
  hD : D ≠ 0
  /-- The numerator of the kernel `18` is not zero. -/
  hN : h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 ≠ 0
  /-- `m` is positive. -/
  hm : 0 < m
  /-- `m` is the root of `k (D + k)`. -/
  hm2 : m ^ 2 = k * (D + k)

variable {h D k m u : ℝ}

/-! ### The kernels are not zero -/

private theorem ker14_pos (P : I1IdDom h D k m) :
    0 < h * D + 2 * h * k - h * m + D ^ 2 + 2 * D * k - D * m + k ^ 2 - k * m ∧
      0 < h + D + k - m := by
  obtain ⟨hh, hk, hG, hH, -, -, hm, hm2⟩ := P
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ k = a ^ 2 :=
    ⟨√k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  obtain ⟨b, hb, e⟩ : ∃ b, 0 < b ∧ D + a ^ 2 = b ^ 2 :=
    ⟨√(D + a ^ 2), Real.sqrt_pos.2 hG, (Real.sq_sqrt hG.le).symm⟩
  obtain rfl : D = b ^ 2 - a ^ 2 := by linarith
  obtain rfl : m = a * b := by
    refine (pow_left_inj₀ hm.le (by positivity) two_ne_zero).1 ?_
    rw [hm2]; ring
  have hq : 0 < a ^ 2 + b ^ 2 - a * b := by nlinarith [sq_nonneg (a - b), mul_pos ha hb]
  have hb3 : 0 < b ^ 3 := by positivity
  rcases le_total a b with hab | hab
  · have h1 : 0 ≤ b - a := by linarith
    constructor
    · have : 0 < h * (a ^ 2 + b ^ 2 - a * b) + b ^ 3 * (b - a) := by positivity
      linarith
    · nlinarith [mul_nonneg hb.le h1]
  · have h1 : 0 ≤ a - b := by linarith
    constructor
    · have h2 : 0 < (h + (b ^ 2 - a ^ 2)) * (a ^ 2 + b ^ 2 - a * b) := mul_pos hH hq
      have h3 : 0 ≤ (a - b) * a ^ 3 := by positivity
      linarith
    · nlinarith [mul_nonneg ha.le h1]

/-- **The kernels `1, …, 20` are not zero.** -/
theorem i1IdKer_ne (P : I1IdDom h D k m) {i : ℕ} (h0 : 0 < i) (hi : i < 21) :
    i1IdKer h D k m i ≠ 0 := by
  have h14 := ker14_pos P
  obtain ⟨hh, hk, hG, hH, hD, hN, hm, -⟩ := P
  have hS : 0 < h + D + k := by linarith
  have a1 := mul_pos hh hk
  have a2 := mul_pos hH hG
  have a3 := mul_pos hG hk
  have a4 := mul_pos hH hk
  have a5 := mul_pos hh hH
  have hQ : 0 < h ^ 2 + 2 * h * D + 2 * h * k + D ^ 2 + D * k := by nlinarith [mul_pos hH hH]
  have h2 : 0 < 2 * h + D := by linarith
  have h9 : 0 < h * D + 2 * h * k + D ^ 2 + 2 * D * k + k ^ 2 := by linarith
  have hSm : 0 < h + D + k + m := by linarith
  have h15 : 0 < h * D + 2 * h * k + h * m + D ^ 2 + 2 * D * k + D * m + k ^ 2 + k * m := by
    nlinarith [mul_pos hS hm]
  have h16 : 0 < h ^ 2 * D + 3 * h ^ 2 * k + 2 * h * D ^ 2 + 5 * h * D * k + 2 * h * k ^ 2 +
      D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 := by
    have : 0 < 2 * (h * k) * (h + D) + (h * k) * k + ((h + D) * (D + k)) * (h + D) +
      ((h + D) * (D + k)) * k := by positivity
    linarith
  have h17 : 0 < h * D + 3 * h * k + D ^ 2 + 2 * D * k + k ^ 2 := by linarith
  have d17 : 0 < h ^ 2 + 3 * h * D + 3 * h * k + 2 * D ^ 2 + 2 * D * k := by linarith
  interval_cases i <;> simp only [i1IdKer]
  case «14» => exact neg_ne_zero.2 (div_ne_zero h14.1.ne' (mul_pos hm h14.2).ne')
  case «18» => exact div_ne_zero hN (by positivity)
  all_goals
    simp only [ne_eq, neg_eq_zero, div_eq_zero_iff, mul_eq_zero, one_ne_zero, hD, hh.ne', hk.ne',
      hG.ne', hH.ne', hm.ne', hS.ne', hQ.ne', h2.ne', h9.ne', h15.ne', h16.ne', h17.ne', d17.ne',
      hSm.ne', or_self, not_false_eq_true]

/-! ### The roots -/

/-- **The roots**: the positive values `-i1IdKer h D k m i`. -/
noncomputable def i1IdZ (h D k m : ℝ) : Finset ℝ :=
  ((Finset.range 21).image fun i => -i1IdKer h D k m i).filter (0 < ·)

theorem mem_i1IdZ {r : ℝ} : r ∈ i1IdZ h D k m ↔ (∃ i < 21, -i1IdKer h D k m i = r) ∧ 0 < r := by
  simp [i1IdZ]

/-- Off the roots no denominator vanishes. -/
theorem i1IdKer_add_ne (hu : 0 < u) (hZ : u ∉ i1IdZ h D k m) {i : ℕ} (hi : i < 21) :
    u + i1IdKer h D k m i ≠ 0 := fun e =>
  hZ (mem_i1IdZ.2 ⟨⟨i, hi, by linarith⟩, hu⟩)

/-- The kernels, with the value `1` for the indices from `21` on. -/
noncomputable def i1IdKer' (h D k m : ℝ) (i : ℕ) : ℝ := if i < 21 then i1IdKer h D k m i else 1

/-- **A kernel is positive or gives a root.** -/
theorem i1IdZ_root (P : I1IdDom h D k m) (i : ℕ) (h0 : 0 < i) :
    0 < i1IdKer' h D k m i ∨ -i1IdKer' h D k m i ∈ i1IdZ h D k m := by
  unfold i1IdKer'
  split_ifs with hi
  · rcases (i1IdKer_ne P h0 hi).lt_or_gt with h1 | h1
    · exact .inr (mem_i1IdZ.2 ⟨⟨i, hi, rfl⟩, neg_pos.2 h1⟩)
    · exact .inl h1
  · exact .inl one_pos

/-- The words in `u` in the kernels `i1IdKer'`, continued through the roots. -/
noncomputable def i1IdY' (h D k m u : ℝ) (v : List ℕ) : ℝ :=
  mwordGlues 0 ((i1IdZ h D k m).sort (· ≤ ·)) (v.map (i1IdKer' h D k m)) u

/-- With letters below `21` these are the words `i1IdY`. -/
theorem i1IdY_eq {v : List ℕ} (hv : ∀ i ∈ v, i < 21) :
    i1IdY ((i1IdZ h D k m).sort (· ≤ ·)) h D k m u v = i1IdY' h D k m u v := by
  unfold i1IdY i1IdY'
  congr 1
  exact List.map_congr_left fun i hi => (ite_eq_left (hv i hi)).symm

/-- **The words respect shuffle products**, off the roots. -/
theorem i1IdY'_mult (P : I1IdDom h D k m) (hu : 0 < u) (hZ : u ∉ i1IdZ h D k m) :
    MwordSum.Mult (i1IdY' h D k m u) := by
  have hne : (i1IdZ h D k m).Nonempty :=
    ⟨1, mem_i1IdZ.2 ⟨⟨13, by decide, by simp [i1IdKer]⟩, one_pos⟩⟩
  exact mwordGlues_mult (fun r hr => Finset.min'_le _ r hr) (Finset.min'_mem _ hne)
    (mem_i1IdZ.1 (Finset.min'_mem _ hne)).2 (by simp [i1IdKer', i1IdKer]) (i1IdZ_root P) hu hZ

/-! ### The words of `WB1` -/

/-- A word of a table with the letters `U` is a word in the kernels, if its letters are kernels. -/
theorem i1IdY_of_table {Z : Finset ℝ} {U : ℕ → ℝ} {N : List ℕ} {h' : ℝ} {ru : ℕ → ℕ}
    (h : H8Letters Z U N) (hN : ∀ z ∈ Z, ∃ i < 15, z = -U i)
    (hU : ∀ j < 15, U j = i1IdKer h' D k m (ru j)) (hru : ∀ j < 15, ru j < 21)
    (hu : 0 < u) (hZ : u ∉ i1IdZ h' D k m) {w : List ℕ} (hw : ∀ j ∈ w, j < 15) :
    mwordGlues 0 (Z.sort (· ≤ ·)) (w.map U) u =
      i1IdY ((i1IdZ h' D k m).sort (· ≤ ·)) h' D k m u (w.map ru) := by
  have e : (w.map ru).map (i1IdKer h' D k m) = w.map U := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => (hU j (hw j hj)).symm
  rw [i1IdY, e]
  refine (h8_glues_more (h8_sort h.roots) (h8_sort fun r hr => (mem_i1IdZ.1 hr).2) (fun r hr => ?_)
    (fun c hc => ?_) hu fun h1 => hZ ((Finset.mem_sort _).1 h1)).symm
  · have h1 := (Finset.mem_sort _).1 hr
    obtain ⟨i, hi, rfl⟩ := hN r h1
    exact (Finset.mem_sort _).2 (mem_i1IdZ.2 ⟨⟨ru i, hru i hi, by rw [hU i hi]⟩, h.roots _ h1⟩)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact h.let j

variable {s g : ℝ}

/-- **The words of `WB1` in the chart `gt`** are words in the kernels of side B. -/
theorem i1IdY_gt (hs : 0 < s) (hg : 0 < g) (hu : 0 < u)
    (hZ : u ∉ i1IdZ (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2) ((1 + g) * g))
    {w : List ℕ} (hw : ∀ j ∈ w, j < 15) :
    mwordGlues 0 ((i1BZGt s g).sort (· ≤ ·)) (w.map (i1BUGt s g)) u =
      i1IdY ((i1IdZ (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2)
        ((1 + g) * g)).sort (· ≤ ·)) (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2)
        ((1 + g) * g) u (w.map i1IdRuGt) := by
  refine i1IdY_of_table (i1BUGt_ok hs hg) (fun z hz => ?_) (fun j hj => i1IdKer_gt hs hg hj)
    (by decide) hu hZ hw
  simp only [i1BZGt, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h | h | h | h <;> exact ⟨_, by decide, h⟩

/-- **The words of `WB1` in the chart `lt`** are words in the kernels of side B. -/
theorem i1IdY_lt (hs : 0 < s) (hg : 0 < g) (hu : 0 < u)
    (hZ : u ∉ i1IdZ (s * g ^ 2) (2 * g + 1) (g ^ 2) ((1 + g) * g))
    {w : List ℕ} (hw : ∀ j ∈ w, j < 15) :
    mwordGlues 0 ((i1BZLt s g).sort (· ≤ ·)) (w.map (i1BULt s g)) u =
      i1IdY ((i1IdZ (s * g ^ 2) (2 * g + 1) (g ^ 2) ((1 + g) * g)).sort (· ≤ ·)) (s * g ^ 2)
        (2 * g + 1) (g ^ 2) ((1 + g) * g) u (w.map i1IdRuLt) := by
  refine i1IdY_of_table (i1BULt_ok hs hg) (fun z hz => ?_) (fun j hj => i1IdKer_lt hs hg hj)
    (by decide) hu hZ hw
  simp only [i1BZLt, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h | h | h | h | h <;> exact ⟨_, by decide, h⟩

end QED.ThreeLoopE
