/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pair2
public import QED.ThreeLoopE.SetEI1Root6

/-!
# The regrouped pair `i = 6`

The `t` integral of `-T(12,13;6) / β²` with the pole `δ`, on both sides of the zero of the leading
coefficient of `δ`, is a sum of words in `u` (`g6_value`, with the value `i1BValG6`). Two pairs of
letters have a kernel that is quadratic in `u`.

* The letters `3` (the zero of `δ`) and `7` (the last zero of `a₆`). This pair is not in the table;
  its kernel cancels in the sum over the four words with the last letter `7` (`RatSys.term_value`).
* The letters `1` and `7`. The roots are `lk6N` and `-lk6P`, rational in `h, D, k` and `m` with
  `m ^ 2 = k * (D + k)` (`lk6_gap`), so all kernels of the value are of the form `1 / (u + R)`.

The ratio `r₁₃/r₆` is `1` at `t = 0`, so the term is expanded as `-T(13,12;6)` by `t_split_one`.
Notation as in `SetEI1Link`; one proof serves both charts.

Generated from the exact data of the term.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

theorem i1J3T_swap (y : Fin 8 → ℝ) (P Q i : Fin 14) : i1J3T y P Q i = -i1J3T y Q P i := by
  rw [i1J3T, i1J3T, ← inv_div (i1J3Ratio y P), log_inv]
  ring

/-- The letters. -/
def g6Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h + (D + k)], [h, D + k]⟩
  | 5 => ⟨0, 0, [(h + (D + k)) * ((h + D) * (D + k) + h * k)], [h * (k ^ 2 + (h + D) * k + (h + D)
      * (D + k)), h * (D + k) * k]⟩
  | 6 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [(h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k), (h + (D + k)) ^ 2 * ((h + D) * (D
      + k) + h * k)], [h * (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k)), (h + D) * (D + k) ^
      3 + h * (D + k) * k ^ 2 + 4 * h * (h + D) * (D + k) * k + h * (h + D) * (D + k) ^ 2 + h * (h
      + D) ^ 2 * (D + k) + h ^ 2 * k ^ 2 + h ^ 2 * (h + D) * k, (D + k) * k * lkQ h D k]⟩

/-- Part of the table. -/
def g6G0 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(0, 1, []), (0, 2, []), (1, 2, [])]

/-- Part of the table. -/
def g6G1 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(0, 3, [(1, -1)]), (0, 4, [(2, -1)]), (0, 5, [(3, -1)]),
  (0, 6, [(4, 1), (5, -1)]), (0, 7, [(4, 1), (3, -1), (5, -1)]), (1, 3, [(6, 1), (1, -1)]), (1, 4,
  [(9, 1), (2, -1)])]

/-- Part of the table. -/
def g6G2 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(1, 5, [(10, 1), (3, -1)]), (1, 6, [(10, 1), (5, -1)]),
  (2, 4, [(12, 1), (2, -1)]), (2, 5, [(12, 1), (3, -1)]), (2, 6, [(12, 1), (5, -1)]), (2, 7, [(12,
  1), (8, 1), (3, -1), (5, -1)]), (3, 4, [(0, 1), (2, -1), (1, -1)])]

/-- Part of the table. -/
def g6G3 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(3, 5, [(5, 1), (3, -1), (1, -1)]), (3, 6, [(0, 1), (3,
  1), (1, -1), (5, -1)]), (4, 6, [(0, 1), (12, 1), (2, -1), (5, -1)])]

/-- Part of the table. -/
def g6G4 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(4, 7, [(12, 2), (2, -1), (3, -1), (5, -1)]), (5, 7,
  [(12, 1), (3, -1), (5, -1)]), (6, 7, [(4, 1), (12, 1), (3, -1), (5, -1)])]

/-- Part of the table. -/
def g6G5 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(1, 7, [(7, 1), (11, 1), (3, -1), (5, -1)])]

/-- The table. -/
def g6Tab : MwordTable where
  gaps := g6G0 ++ (g6G1 ++ (g6G2 ++ (g6G3 ++ (g6G4 ++ g6G5))))
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 4), (0, 3), (0, 5)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + g6Root h D k m i)`. -/
noncomputable def g6Root (h D k m : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 4 => 1
  | 5 => h * (h + D) / lkQ h D k
  | 6 => (h + D) / k
  | 7 => lk6P h D k m
  | 8 => ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k) / (k *
      lkQ h D k)
  | 9 => -1
  | 10 => -((h + D) * (D + k) / (h * k))
  | 11 => -(lk6N h D k m)
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def g6Z (h D k m : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), 1, (h + D) * (D + k) / (h * k), lk6N h D k m, h * k / ((h + D) *
    (D + k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def g6Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | 4 => (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D +
      k)))
  | _ => (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / (h * (h + D) * (k ^ 2 + (h + D) * k + (h
      + D) * (D + k)))

/-- A word at infinity in the letters `g6Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def g6V (h D k m u : ℝ) (w : List ℕ) : ℝ :=
  groupV g6Tab (g6Root h D k m) (g6Lim h D k) (g6Z h D k m) 3 7 w u

/-- The words in `t` of `T(12,13;6)` without the letter `7` behind another letter. -/
def g6Words₀ : List (List ℕ) := [[], [0], [1], [4], [5], [6], [0, 4], [0, 5], [1, 4], [1, 5], [4,
    0], [4, 1], [5, 0], [5, 1], [6, 4]]

/-- The coefficients `k` and letters `x` of the words `[x, 7]`. -/
def g6Group : List (ℤ × ℕ) := [(-1, 0), (-1, 4), (1, 5), (1, 6)]

/-- The words in `t` of `T(12,13;6)`. -/
def g6Words : List (List ℕ) := [[], [0], [1], [4], [5], [6], [0, 4], [0, 5], [1, 4], [1, 5], [4,
    0], [4, 1], [5, 0], [5, 1], [6, 4], [0, 7], [4, 7], [5, 7], [6, 7]]

/-- Their coefficients, from the logarithms and the dilogarithm of the constants. -/
def g6Coef (lA lQ dQ : ℝ) : List ℕ → ℝ
  | [] => -lA * lQ + dQ
  | [0] => -lQ
  | [1] => -2 * lQ
  | [4] => -lA
  | [5] => lA
  | [6] => -lQ
  | [0, 4] => -1
  | [0, 5] => 2
  | [1, 4] => -2
  | [1, 5] => 2
  | [4, 0] => -1
  | [4, 1] => -2
  | [5, 0] => 1
  | [5, 1] => 2
  | [6, 4] => -1
  | [0, 7] => -1
  | [4, 7] => -1
  | [5, 7] => 1
  | [6, 7] => 1
  | _ => 0

/-- The constant of `a_6`. -/
noncomputable def g6A (u h D k : ℝ) : ℝ := (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 +
  u) / ((D + k) ^ 2 * k ^ 2)

/-- The constant of `r_12 / r_6`. -/
noncomputable def g6CQ (u h D k : ℝ) : ℝ := k * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) *
  ((h + D) * (D + k) + h * k) * u)

/-- The coefficients of the words. -/
noncomputable def g6K (u h D k : ℝ) : List ℕ → ℝ :=
  g6Coef (log (g6A u h D k)) (log (g6CQ u h D k)) (dilogI (1 - g6CQ u h D k))

variable {h D k m u : ℝ}

theorem g6_gap0 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) {y : ℝ} : ∀ q ∈ g6G0,
      SlGap (fun i y => (y + g6Root h D k m i)⁻¹) (g6Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  simp only [g6G0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_nil, List.sum_nil] <;> sl_unfold [g6Rat, g6Root]

theorem g6_gap1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g6Z h D k m) : ∀ q ∈ g6G1,
      SlGap (fun i y => (y + g6Root h D k m i)⁻¹) (g6Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N
      h D k m ∧ y ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g6Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  have n9 : y + -1 ≠ 0 := fun h => hne.2.1 (by linarith)
  simp only [g6G1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g6Rat, g6Root] <;>
    (try simp only [e1, ← hΔ]) <;> field_simp
  all_goals subst hΔ; (try simp only [lkQ]); ring1

theorem g6_gap2 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g6Z h D k m) : ∀ q ∈ g6G2,
      SlGap (fun i y => (y + g6Root h D k m i)⁻¹) (g6Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N
      h D k m ∧ y ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g6Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  obtain ⟨Δ10, hΔ10⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have n10 : Δ10 ≠ 0 := fun h => hne.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e10 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ10 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ10]; field_simp; ring
  obtain ⟨Δ12, hΔ12⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have n12 : Δ12 ≠ 0 := fun h => hne.2.2.2.2 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e12 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ12 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ12]; field_simp; ring
  simp only [g6G2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g6Rat, g6Root] <;>
    (try simp only [e1, e10, e12, ← hΔ]) <;> field_simp
  all_goals subst hΔ hΔ10 hΔ12; (try simp only [lkQ]); ring1

theorem g6_gap3 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g6Z h D k m) : ∀ q ∈ g6G3,
      SlGap (fun i y => (y + g6Root h D k m i)⁻¹) (g6Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N
      h D k m ∧ y ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g6Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  obtain ⟨Δ12, hΔ12⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have n12 : Δ12 ≠ 0 := fun h => hne.2.2.2.2 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e12 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ12 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ12]; field_simp; ring
  simp only [g6G3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g6Rat, g6Root] <;>
    (try simp only [e1, e12, ← hΔ]) <;> field_simp
  all_goals subst hΔ hΔ12; (try simp only [lkQ]); ring1

theorem g6_gap4 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g6Z h D k m) : ∀ q ∈ g6G4,
      SlGap (fun i y => (y + g6Root h D k m i)⁻¹) (g6Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N
      h D k m ∧ y ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g6Z, hy] using hyZ
  obtain ⟨Δ12, hΔ12⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have n12 : Δ12 ≠ 0 := fun h => hne.2.2.2.2 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e12 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ12 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ12]; field_simp; ring
  simp only [g6G4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat] <;> sl_unfold [g6Rat, g6Root] <;>
    (try simp only [e12]) <;> field_simp
  all_goals subst hΔ12; (try simp only [lkQ]); ring1

theorem g6_gap5 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g6Z h D k m) : ∀ q ∈ g6G5,
      SlGap (fun i y => (y + g6Root h D k m i)⁻¹) (g6Rat h D k) y q := by
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N
      h D k m ∧ y ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g6Z, hy] using hyZ
  have r1 : (g6Rat h D k 1).val y = 1 ∧ (g6Rat h D k 1).val' y = 0 := by
    constructor <;> sl_unfold [g6Rat]
  simp only [g6G5, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1,
    show g6Rat h D k 7 = lk6L h D k from rfl, g6Root]
  push_cast
  linear_combination lk6_gap hh hH hG hk hm hm2 hy hne.2.2.2.1

/-- The hypotheses of the fibration; the pair `(3, 7)` is not in the table. -/
theorem g6_sys (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hD : D ≠ 0) :
    RatSys g6Tab (g6Rat h D k) (g6Root h D k m) (g6Lim h D k) 3 (h * (h + D) / ((D + k) * k))
      ((D + k) * k) (g6Z h D k m) := by
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  have hN6 := lk6N_pos hh hH hG hk hm hm2
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = 1 ∨ x = (h + D) * (D + k)
      / (h * k) ∨ x = lk6N h D k m ∨ x = h * k / ((h + D) * (D + k))) : x ∈ g6Z h D k m := by
    simp only [g6Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine ⟨fun z hz => ?_, mZ (by positivity) (by simp), rfl, fun i hi => ?_, by decide, by decide,
    by decide, rfl, by positivity, fun y => ?_, fun y _ => ?_, fun i h0 hi h5 y hy => ?_,
    ⟨rfl, rfl⟩, fun y hy hyZ => ?_, rfl, fun i hi h0 => ?_, fun i hi h0 => ?_, rfl⟩
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 9, _ | 10, _ | 11, _ | _ + 12, _ =>
      exact .inr (mZ (by simp only [g6Root, neg_neg]; positivity) (by simp [g6Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
      exact .inl (by simp only [g6Root]; positivity)
  · sl_unfold [g6Rat]; field_simp; ring
  · sl_unfold [g6Rat]; positivity
  · simp only [g6Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [g6Rat]; constructor <;> positivity)
  · simp only [g6Tab, List.forall_mem_append]
    exact ⟨g6_gap0 hh hH hG, g6_gap1 hh hH hG hk hy hyZ, g6_gap2 hh hH hG hk hy hyZ,
      g6_gap3 hh hH hG hk hy hyZ, g6_gap4 hh hH hG hk hy hyZ,
      g6_gap5 hh hH hG hk hm hm2 hy hyZ⟩
  · simp only [g6Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [g6Tab, g6Lim] <;> positivity
  · simp only [g6Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [g6Tab, g6Rat, g6Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

theorem g6_c4 : (g6Rat h D k 4).val u = (h + (D + k)) / (h + u * (D + k)) := by
  sl_unfold [g6Rat]

theorem g6_c5 : (g6Rat h D k 5).val u = (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 +
    (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k))) := by
  sl_unfold [g6Rat]
  congr 1; ring

theorem g6_c6 : (g6Rat h D k 6).val u = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ
    h D k) := by
  sl_unfold [g6Rat]
  congr 1; ring

theorem g6_c7 : (g6Rat h D k 7).val u = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) /
    ((h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)))
    := by
  sl_unfold [g6Rat]
  congr 1 <;> first | ring1 | (simp only [lkQ]; ring1)

/-- The term as a sum of words in `t`. -/
theorem g6_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hb : u * ((h + D) * (D + k)) - h * k ≠ 0) {t : ℝ} (ht : 0 < t) : i1J3T (i1UChart (h / (D + k))
      ((h + D) / k) t u) 12 13 6 = (g6Words.map fun w =>
      g6K u h D k w * mword (w.map fun i => (g6Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨A, hA⟩ : ∃ C, C = g6A u h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by rw [hA, g6A]; positivity
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = g6CQ u h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by rw [hCQ, g6CQ]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * (u *
    ((h + D) * (D + k)) - h * k) / ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u)) :=
    ⟨_, rfl⟩
  have nK : K ≠ 0 := by rw [hK]; positivity
  have mCQ : 1 - CQ = (h + D) * (u * ((h + D) * (D + k)) - h * k) / ((h + (D + k)) * ((h + D) * (D
    + k) + h * k) * u) := by
    rw [hCQ, g6CQ]; field_simp; simp only [lkQ]; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; exact absurd mCQ.symm (by positivity)
  set c := fun i => (g6Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, g6Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, g6Rat]
  have c4 : c 4 = _ := g6_c4
  have c5 : c 5 = _ := g6_c5
  have c6 : c 6 = _ := g6_c6
  have c7 : c 7 = _ := g6_c7
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have p7 : 0 < c 7 := by rw [c7]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a6 : (i1LastAffine y 6).1 = (t * (h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h +
    D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u))
    * (t + 1) ^ 2 * t / ((D + k) ^ 2 * k ^ 2) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r6 : i1J3Ratio y 6 = (t * (h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) *
    (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u)) * (t
    + 1) / ((t * (h + u * (D + k)) + (h + (D + k))) * (1 + u) * (h + (D + k)) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r13 : i1J3Ratio y 13 = (t * h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) *
    k)) + (h + (D + k)) * ((h + D) * (D + k) + h * k)) * (t + 1) / ((t * (h + u * (D + k)) + (h +
    (D + k))) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r12 : i1J3Ratio y 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * k * u) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have ea : (i1LastAffine y 6).1 = t * (A * linProd [(2, c 1), (1, c 7)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_ofNat]
    rw [a6, hA, g6A, c1, c7]; field_simp
  have eP : i1J3Ratio y 13 / i1J3Ratio y 6 = linProd [(1, c 5), (-1, c 7)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r13, r6, c5, c7]; field_simp
  have eQ : i1J3Ratio y 12 / i1J3Ratio y 6 = CQ * linProd [(1, c 4), (-1, c 7)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r12, r6, hCQ, g6CQ, c4, c7]; field_simp
  have dP : ∀ t, 0 ≤ t → 1 - linProd [(1, c 5), (-1, c 7)] t = t * (K * linProd [(-1, c 7)] t) := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [hK, c5, c7]; field_simp; simp only [lkQ]; ring
  have dQ : ∀ t, 0 ≤ t → 1 - CQ * linProd [(1, c 4), (-1, c 7)] t = (1 - CQ) * linProd [(1, c 6),
    (-1, c 7)] t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCQ, hCQ, g6CQ, c4, c6, c7]; field_simp; simp only [lkQ]; ring
  have hi : i1J3Ratio y 6 ≠ 0 := by rw [r6]; positivity
  have H := t_split_one ht nA nCQ oCQ nK [(2, c 1), (1, c 7)] [(1, c 5), (-1, c 7)] [(1, c 4), (-1,
    c 7)] [(-1, c 7)] [(1, c 6), (-1, c 7)] (by simp [p1, p7]) (by simp [p5, p7]) (by simp [p4,
    p7]) (by simp [p7]) (by simp [p6, p7]) ea eP eQ hi dP dQ
  refine (i1J3T_swap _ _ _ _).trans ((congrArg Neg.neg H).trans ?_)
  have m0 := mword_mul_one (x := c 7) (y := c 4) p7.le p4.le ht
  have m1 := mword_mul_one (x := c 7) (y := c 5) p7.le p5.le ht
  have m2 := mword_mul_one (x := c 1) (y := c 4) p1.le p4.le ht
  have m3 := mword_mul_one (x := c 1) (y := c 5) p1.le p5.le ht
  have m4 := mword_mul_one (x := c 0) (y := c 4) c0.ge p4.le ht
  have m5 := mword_mul_one (x := c 0) (y := c 5) c0.ge p5.le ht
  rw [← c0]
  simp only [g6Words, g6K, g6Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    mword_nil, ← hA, ← hCQ]
  push_cast
  linear_combination (-1) * m0 + m1 + (-2) * m2 + 2 * m3 + (-1) * m4 + m5

/-- The `π ^ 2` terms of the pole `d` cancel. -/
theorem g6_corr (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hn : -lkTd u h D k > 0) : (g6Words.map fun w => g6K u h D k w *
      pvCorr (-lkTd u h D k) (w.map fun i => (g6Rat h D k i).val u)).sum = 0 := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E, hE⟩ : ∃ E, E = u * (D + k) * k - h * (h + D) := ⟨_, rfl⟩
  have e : -lkTd u h D k = (h + D) * (h + (D + k)) / E := by rw [lkTd, ← div_neg, hE, neg_sub]
  have hE0 : 0 < E := (div_pos_iff_of_pos_left (by positivity)).1 (e ▸ hn)
  have c0 : (g6Rat h D k 0).val u = 0 := by sl_unfold [g6Rat]
  have c1 : (g6Rat h D k 1).val u = 1 := by sl_unfold [g6Rat]
  have c4 : (g6Rat h D k 4).val u = _ := g6_c4
  have c5 : (g6Rat h D k 5).val u = _ := g6_c5
  have c6 : (g6Rat h D k 6).val u = _ := g6_c6
  have c7 : (g6Rat h D k 7).val u = _ := g6_c7
  have a1 : -lkTd u h D k + 1 = (D + k) * (h + D + u * k) / E := by
    rw [e]; field_simp; rw [hE]; ring
  have a4 : -lkTd u h D k + (h + (D + k)) / (h + u * (D + k)) = (D + k) * (h + (D + k)) ^ 2 * u /
    ((h + u * (D + k)) * E) := by
    rw [e]; field_simp; rw [hE]; ring
  have a5 : -lkTd u h D k + (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k
    + (h + D) * (D + k) + u * ((D + k) * k))) = (D + k) * (h + (D + k)) * k * (h * (h + D) + u *
    lkQ h D k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  have a6 : -lkTd u h D k + (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D k) = (h
    + D) * (h + (D + k)) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * u / ((h
    * (h + D) + u * lkQ h D k) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  simp only [g6Words, g6K, g6Coef, g6A, g6CQ, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, pvCorr, c0, c1, c4, c5, c6, c7, add_zero, mwordInf_c1, mwordInf_c0, a1, a4, a5,
    a6]
  rw [e]
  simp (disch := positivity) only [mwordInf_singleton, log_div, log_mul, log_pow, Nat.cast_ofNat]
  ring

/-- The value of the term `T(12,13;6)/δ`; the sign of the term in `i1J3_terms` is included. -/
noncomputable def i1BValG6 (h D k m u : ℝ) : ℝ :=
  (g6Words.map fun w => g6K u h D k w * (lkPf u h D k 0 * g6V h D k m u (1 :: w) + lkPf u h D k 1 *
    g6V h D k m u (3 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * g6V h D k m u (2 :: w) + lkPf u h
    D k 2 * if w = [] then (lkTb h D)⁻¹ else (g6V h D k m u w - g6V h D k m u (2 :: w.tail)) /
    (lkTb h D - (g6Rat h D k (w.headD 0)).val u))).sum

/-- **The term `T(12,13;6)`.** Its `t` integral is a sum of words in `u` glued at the roots. -/
theorem g6_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ g6Z h D k m) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * -(t * (1 + t) ^ 2 * (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
        (i1J3T y 12 13 6 / i1J3Beta y ^ 2)))) |lkTd u h D k| (i1BValG6 h D k m u) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ lk6N h
    D k m ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g6Z, hu] using hZ
  have hd : h * (h + D) - u * (D + k) * k ≠ 0 := fun e => hne.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have hb : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2.2 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have c1 : (g6Rat h D k 1).val u = 1 := by sl_unfold [g6Rat]
  have c2 : (g6Rat h D k 2).val u = lkTb h D := by sl_unfold [g6Rat, lkTb]
  have c3 : (g6Rat h D k 3).val u = lkTd u h D k := by
    rw [lkTd]; sl_unfold [g6Rat]; congr 1; ring
  have p2 : 0 < lkTb h D := by unfold lkTb; positivity
  have hc : lkTd u h D k ≠ 0 := div_ne_zero (by positivity) hd
  have H := (g6_sys hh hH hG hk hm hm2 hD).term_value (l := 7) (e := 1) (m := 2) (y := u)
    (by decide)
    (T' := { g6Tab with gaps := (3, 7, []) :: g6Tab.gaps }) rfl (X := g6Group) (by decide)
    (W := g6Words₀) (L := g6Words) rfl (by unfold PvOk; decide) (by unfold PvOk; decide)
    (by unfold PvOk; decide) hu hZ (lkPf u h D k 0) (lkPf u h D k 1)
    (-(lkPf u h D k 0 + lkPf u h D k 1)) (lkPf u h D k 2) (g6K u h D k)
    (by simp [g6Group, g6K, g6Coef]) c1 (by decide) (c2 ▸ p2) (by decide) ?_
    (fun hn => c3 ▸ ?_)
  · simp only [c2, c3] at H
    convert H.congr (b := 0) (abs_pos.2 hc) fun t ht hne _ => ?_ using 1
    · exact congrArg List.sum (List.map_congr_left fun w _ => by simp only [g6V]; ring)
    · have h0 : t + lkTd u h D k ≠ 0 := fun h => hne (by
        rw [← abs_neg, ← eq_neg_of_add_eq_zero_left h, abs_of_pos ht])
      exact (congrArg (t * ·) (lk_pf hu hh hD hH hG hk hd ht h0 _)).trans (by
        rw [g6_words hh hH hG hk hu hb ht]
        simp only [g6Words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring)
  · have e0 : ∀ w ∈ g6Words, ∀ x ∈ w.head?,
        x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
      decide
    intro w hw x hx
    rw [c2]
    rcases e0 w hw x hx with rfl | rfl | rfl | rfl | rfl
    · sl_unfold [g6Rat]; exact p2.ne
    · intro e0
      have e : (g6Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [g6Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (g6Rat h D k 4).val u - lkTb h D = -((u * ((h + D) * (D + k)) - h * k) / (h * (h + u
        * (D + k)))) := by
        sl_unfold [g6Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      have n0 : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2.2 (by
        rw [eq_div_iff (by positivity)]; linarith)
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (g6Rat h D k 5).val u - lkTb h D = -(k * (u * ((h + D) * (D + k)) - h * k) / (h * (k
        ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)))) := by
        sl_unfold [g6Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      have n0 : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2.2 (by
        rw [eq_div_iff (by positivity)]; linarith)
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (g6Rat h D k 6).val u - lkTb h D = -((h + D) * (u * ((h + D) * (D + k)) - h * k) /
        (h * (h * (h + D) + u * lkQ h D k))) := by
        sl_unfold [g6Rat, lkTb]; field_simp; simp only [lkQ]; ring
      rw [e0, sub_self] at e
      have n0 : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2.2 (by
        rw [eq_div_iff (by positivity)]; linarith)
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
  · have := g6_corr hh hH hG hk hu (by simpa [c3] using hn)
    simpa using this

end QED.ThreeLoopE
