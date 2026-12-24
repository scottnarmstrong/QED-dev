/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Group
public import QED.ThreeLoopE.SetEI1Pair1
public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The regrouped pair `i = 2`

The `t` integral of `-T(10,12;2) / β²` with the pole `δ`, on both sides of the zero of the leading
coefficient of `δ`, is a sum of words in `u` (`g2_value`, with the value `i1BValG2`). The difference
of the letters `5` (the zero of `δ`) and `9` (the zero of `a₂`) has a numerator of degree two in `u`
that does not factor. This pair is not in the table; its kernel cancels in the sum over the four
words with the last letter `9` (`RatSys.term_value`). The ratio `r₁₀/r₂` is `1` at `t = 0`, so its
dilogarithm is expanded by `dilog_prod_one`. Notation as in `SetEI1Link`; one proof serves both
charts.

Generated from the exact data of the term.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI dilogI_zero)

namespace QED.ThreeLoopE

/-- **A dilogarithm of a product of linear factors** with the value `1` at `t = 0`. -/
theorem dilog_prod_one {K : ℝ} (hK : K ≠ 0) (D L : List (ℤ × ℝ)) (hD : ∀ p ∈ D, 0 < p.2)
    (hL : ∀ p ∈ L, 0 < p.2) (e : ∀ t, 0 ≤ t → 1 - linProd L t = t * (K * linProd D t))
    {t : ℝ} (ht : 0 < t) : dilogI (1 - linProd L t) = -((L.map fun q => (q.1 : ℝ) *
      mword [0, q.2] t).sum + (D.map fun p => (p.1 : ℝ) * (L.map fun q => (q.1 : ℝ) *
        mword [p.2, q.2] t).sum).sum) := by
  have hd (t : ℝ) (ht : 0 ≤ t) := (linProd_facts hL ht).2.1.const_sub 1
  have hd' (t : ℝ) (ht : 0 ≤ t) := (hasDerivAt_id t).mul ((linProd_facts hD ht).2.1.const_mul K)
  have hz : linProd L 0 = 1 := by simp [linProd]
  have key := dilog_words (X := fun t => 1 - linProd L t) (l := 0) (v := 0)
    ((1, 0) :: D.map fun p => ((p.1 : ℝ), p.2)) (L.map fun p => ((p.1 : ℝ), p.2))
    (by simpa using fun a b x y h _ e => e ▸ (hD (x, y) h).le)
    (by simpa using fun a b x y h _ e => e ▸ (hL (x, y) h).le)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) ?_ ht
  · simpa [List.map_map, Function.comp_def] using key
  · refine ((hd' t ht.le).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hs using e s hs.le
    · rw [e t ht.le]; simp [List.map_map, Function.comp_def]; field_simp
  · have h2 := (linProd_facts hD ht.le).1.ne'
    have h3 := (linProd_facts hL ht.le).1.ne'
    exact ⟨e t ht.le ▸ mul_ne_zero ht.ne' (mul_ne_zero hK h2), fun h => h3 (by linarith)⟩
  · rw [sub_sub_cancel, (linProd_facts hL ht.le).2.2 ht]; simp [List.map_map, Function.comp_def]
  · simpa [Function.comp_def, hz, dilogI_zero] using mwordReg_of_hasDerivAt
      ((i1J3_hasDerivAt_dilogI (x := 1 - linProd L 0) (by simp [hz])).comp 0 (hd 0 le_rfl))

/-- `t_split` for a ratio `r_P / r_i` with the value `1` at `t = 0`, and one factor `t` in `a_i`. -/
theorem t_split_one {y : Fin 8 → ℝ} {P Q i : Fin 14} {A C K t : ℝ} (ht : 0 < t) (hA : A ≠ 0)
    (h0 : C ≠ 0) (h1 : C ≠ 1) (hK : K ≠ 0) (La L L' M M' : List (ℤ × ℝ))
    (hLa : ∀ p ∈ La, 0 < p.2) (hL : ∀ p ∈ L, 0 < p.2) (hL' : ∀ p ∈ L', 0 < p.2)
    (hM : ∀ p ∈ M, 0 < p.2) (hM' : ∀ p ∈ M', 0 < p.2)
    (ea : (i1LastAffine y i).1 = t * (A * linProd La t))
    (eP : i1J3Ratio y P / i1J3Ratio y i = linProd L t)
    (eQ : i1J3Ratio y Q / i1J3Ratio y i = C * linProd L' t) (hi : i1J3Ratio y i ≠ 0)
    (e : ∀ t, 0 ≤ t → 1 - linProd L t = t * (K * linProd M t))
    (e' : ∀ t, 0 ≤ t → 1 - C * linProd L' t = (1 - C) * linProd M' t) :
    i1J3T y P Q i = (mword [0] t + (log A + (La.map fun p => (p.1 : ℝ) * mword [p.2] t).sum)) *
        ((log C + (L'.map fun p => (p.1 : ℝ) * mword [p.2] t).sum) -
          (L.map fun p => (p.1 : ℝ) * mword [p.2] t).sum) -
      ((L.map fun q => (q.1 : ℝ) * mword [0, q.2] t).sum + (M.map fun p => (p.1 : ℝ) *
        (L.map fun q => (q.1 : ℝ) * mword [p.2, q.2] t).sum).sum) -
      (dilogI (1 - C) - (M'.map fun p => (p.1 : ℝ) *
        (log C * mword [p.2] t + (L'.map fun q => (q.1 : ℝ) * mword [p.2, q.2] t).sum)).sum) := by
  have n {C : ℝ} {L} (h : C ≠ 0) (hL : ∀ p ∈ L, 0 < p.2) : C * linProd L t ≠ 0 :=
    mul_ne_zero h (linProd_facts hL ht.le).1.ne'
  obtain ⟨hl, -, hl'⟩ := linProd_facts hL ht.le
  have eR : i1J3Ratio y Q / i1J3Ratio y P = C * linProd L' t / linProd L t := by
    rw [← eP, ← eQ, div_div_div_cancel_right₀ hi]
  rw [i1J3T, ea, eP, eQ, eR, log_mul ht.ne' (n hA hLa), ← mword_zero_log, log_linProd hA _ hLa ht,
    log_div (n h0 hL') hl.ne', log_linProd h0 _ hL' ht, hl' ht, dilog_prod_one hK M L hM hL e ht,
    dilog_prod h0 h1 M' L' hM' hL' e' ht]
  ring

/-- The letters. -/
def g2Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + (D + k)], [h]⟩
  | 3 => ⟨0, 0, [lkQ h D k], [h * (h + (D + k))]⟩
  | 4 => ⟨0, 0, [h + D], [h]⟩
  | 5 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 6 => ⟨0, 0, [h + (D + k), D + k], [h, D + k]⟩
  | 7 => ⟨0, 0, [h + (D + k), h + (D + k)], [h, h + (D + k)]⟩
  | 8 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [lkQ h D k, lkQ h D k], [h * (h + D), lkQ h D k]⟩

/-- Part of the table. -/
def g2G0 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(0, 1, []), (0, 2, []), (0, 3, []), (0, 4, []), (1, 2,
  []), (1, 3, []), (1, 4, []), (2, 3, []), (2, 4, []), (3, 4, [])]

/-- Part of the table. -/
def g2G1 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(0, 5, [(1, -1)]), (0, 6, [(2, 1), (3, -1)]), (0, 7,
  [(4, 1), (5, -1)]), (0, 8, [(4, 1), (6, -1)]), (0, 9, [(4, 1), (6, -1)]), (1, 5, [(7, 1), (1,
  -1)]), (1, 6, [(3, -1)])]

/-- Part of the table. -/
def g2G2 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(1, 7, [(5, -1)]), (1, 8, [(10, 1), (6, -1)]), (1, 9,
  [(6, -1)]), (2, 5, [(0, 1), (1, -1)]), (2, 6, [(0, 1), (3, -1)]), (2, 7, [(0, 1), (5, -1)]), (3,
  5, [(6, 1), (1, -1)])]

/-- Part of the table. -/
def g2G3 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(3, 6, [(11, 1), (3, -1)]), (3, 9, [(11, 1), (6, -1)]),
  (4, 6, [(12, 1), (3, -1)]), (4, 7, [(13, 1), (5, -1)]), (4, 8, [(11, 1), (6, -1)]), (4, 9, [(14,
  1), (6, -1)]), (5, 6, [(0, 1), (8, 1), (3, -1), (1, -1)])]

/-- Part of the table. -/
def g2G4 : List (ℕ × ℕ × List (ℕ × ℤ)) := [(5, 7, [(0, 1), (9, 1), (1, -1), (5, -1)]), (5, 8, [(0,
  1), (8, 1), (1, -1), (6, -1)]), (6, 7, [(0, 1), (3, -1), (5, -1)]), (6, 9, [(11, 1), (3, -1), (6,
  -1)]), (7, 8, [(0, 1), (4, 1), (5, -1), (6, -1)]), (8, 9, [(4, 1), (6, -1)])]

/-- The table. -/
def g2Tab : MwordTable where
  gaps := g2G0 ++ (g2G1 ++ (g2G2 ++ (g2G3 ++ (g2G4))))
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 2), (0, 2), (0, 2), (0, 2), (0, 5)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + g2Root h D k i)`. -/
noncomputable def g2Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => (h + (D + k)) / (D + k)
  | 3 => h / (D + k)
  | 4 => 1
  | 5 => h / (h + (D + k))
  | 6 => h * (h + D) / lkQ h D k
  | 7 => (h + D) / k
  | 8 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 9 => (h + (D + k)) / k
  | 10 => -((h + D) * (D + k) / (h * k))
  | 11 => -(h * k / ((h + D) * (D + k)))
  | 12 => -(h * k / (D * (D + k)))
  | 13 => -(h * k / (D * (h + (D + k))))
  | _ => -(h * k * ((h + D) + h) / (D * lkQ h D k))

/-- The positive roots of the kernels. -/
noncomputable def g2Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), (h + D) * (D + k) / (h * k), h * k / ((h + D) * (D + k)), h * k /
    (D * (D + k)), h * k / (D * (h + (D + k))), h * k * ((h + D) + h) / (D * lkQ h D k)} : Finset
    ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def g2Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + (D + k)) / h
  | 3 => lkQ h D k / (h * (h + (D + k)))
  | 4 => (h + D) / h
  | _ => lkQ h D k / (h * (h + D))

/-- A word at infinity in the letters `g2Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def g2V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  groupV g2Tab (g2Root h D k) (g2Lim h D k) (g2Z h D k) 5 9 w u

/-- The words in `t` of `T(10,12;2)` without the letter `9` behind another letter. -/
def g2Words₀ : List (List ℕ) := [[], [0], [1], [2], [3], [8], [0, 2], [0, 3], [0, 7], [1, 2], [1,
    3], [2, 0], [2, 1], [2, 2], [2, 3], [2, 7], [3, 0], [3, 1], [6, 2], [6, 3], [6, 7], [8, 7]]

/-- The coefficients `k` and letters `x` of the words `[x, 9]`. -/
def g2Group : List (ℤ × ℕ) := [(1, 0), (-1, 3), (1, 6), (-1, 8)]

/-- The words in `t` of `T(10,12;2)`. -/
def g2Words : List (List ℕ) := [[], [0], [1], [2], [3], [8], [0, 2], [0, 3], [0, 7], [1, 2], [1,
    3], [2, 0], [2, 1], [2, 2], [2, 3], [2, 7], [3, 0], [3, 1], [6, 2], [6, 3], [6, 7], [8, 7], [0,
    9], [3, 9], [6, 9], [8, 9]]

/-- Their coefficients, from the logarithms and the dilogarithm of the constants. -/
def g2Coef (lA lQ dQ : ℝ) : List ℕ → ℝ
  | [] => lA * lQ - dQ
  | [0] => lQ
  | [1] => lQ
  | [2] => lA
  | [3] => -lA
  | [8] => lQ
  | [0, 2] => 2
  | [0, 3] => -2
  | [0, 7] => -1
  | [1, 2] => 1
  | [1, 3] => -1
  | [2, 0] => 1
  | [2, 1] => 1
  | [2, 2] => -1
  | [2, 3] => 1
  | [2, 7] => 1
  | [3, 0] => -1
  | [3, 1] => -1
  | [6, 2] => 1
  | [6, 3] => -1
  | [6, 7] => -1
  | [8, 7] => 1
  | [0, 9] => 1
  | [3, 9] => -1
  | [6, 9] => 1
  | [8, 9] => -1
  | _ => 0

/-- The constant of `a_2`. -/
noncomputable def g2A (u h D k : ℝ) : ℝ := lkQ h D k * (1 + u) / ((D + k) * k)

/-- The constant of `r_12 / r_2`. -/
noncomputable def g2CQ (u h D k : ℝ) : ℝ := (h * (h + D) + u * lkQ h D k) / (lkQ h D k * u)

/-- The coefficients of the words. -/
noncomputable def g2K (u h D k : ℝ) : List ℕ → ℝ :=
  g2Coef (log (g2A u h D k)) (log (g2CQ u h D k)) (dilogI (1 - g2CQ u h D k))

variable {h D k u : ℝ}

theorem g2_gap0 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) {y : ℝ} : ∀ q ∈ g2G0,
      SlGap (fun i y => (y + g2Root h D k i)⁻¹) (g2Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  simp only [g2G0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_nil, List.sum_nil] <;> sl_unfold [g2Rat, g2Root]

theorem g2_gap1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g2Z h D k) : ∀ q ∈ g2G1,
      SlGap (fun i y => (y + g2Root h D k i)⁻¹) (g2Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ h * k / ((h
      + D) * (D + k)) ∧ y ≠ h * k / (D * (D + k)) ∧ y ≠ h * k / (D * (h + (D + k))) ∧ y ≠ h * k *
      ((h + D) + h) / (D * lkQ h D k) := by
    simpa [g2Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  simp only [g2G1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g2Rat, g2Root] <;>
    (try simp only [e1, ← hΔ]) <;> field_simp
  all_goals subst hΔ; (try simp only [lkQ]); ring1

theorem g2_gap2 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g2Z h D k) : ∀ q ∈ g2G2,
      SlGap (fun i y => (y + g2Root h D k i)⁻¹) (g2Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ h * k / ((h
      + D) * (D + k)) ∧ y ≠ h * k / (D * (D + k)) ∧ y ≠ h * k / (D * (h + (D + k))) ∧ y ≠ h * k *
      ((h + D) + h) / (D * lkQ h D k) := by
    simpa [g2Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  obtain ⟨Δ10, hΔ10⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have n10 : Δ10 ≠ 0 := fun h => hne.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e10 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ10 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ10]; field_simp; ring
  simp only [g2G2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g2Rat, g2Root] <;>
    (try simp only [e1, e10, ← hΔ]) <;> field_simp
  all_goals subst hΔ hΔ10; (try simp only [lkQ]); ring1

theorem g2_gap3 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g2Z h D k) : ∀ q ∈ g2G3,
      SlGap (fun i y => (y + g2Root h D k i)⁻¹) (g2Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ h * k / ((h
      + D) * (D + k)) ∧ y ≠ h * k / (D * (D + k)) ∧ y ≠ h * k / (D * (h + (D + k))) ∧ y ≠ h * k *
      ((h + D) + h) / (D * lkQ h D k) := by
    simpa [g2Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  obtain ⟨Δ11, hΔ11⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have n11 : Δ11 ≠ 0 := fun h => hne.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e11 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ11 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ11]; field_simp; ring
  obtain ⟨Δ12, hΔ12⟩ : ∃ Δ, Δ = y * (D * (D + k)) - h * k := ⟨_, rfl⟩
  have n12 : Δ12 ≠ 0 := fun h => hne.2.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e12 : (y + -(h * k / (D * (D + k))))⁻¹ = (D * (D + k)) / Δ12 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ12]; field_simp; ring
  obtain ⟨Δ13, hΔ13⟩ : ∃ Δ, Δ = y * (D * (h + (D + k))) - h * k := ⟨_, rfl⟩
  have n13 : Δ13 ≠ 0 := fun h => hne.2.2.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e13 : (y + -(h * k / (D * (h + (D + k)))))⁻¹ = (D * (h + (D + k))) / Δ13 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ13]; field_simp; ring
  obtain ⟨Δ14, hΔ14⟩ : ∃ Δ, Δ = y * (D * lkQ h D k) - h * k * ((h + D) + h) := ⟨_, rfl⟩
  have n14 : Δ14 ≠ 0 := fun h => hne.2.2.2.2.2 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e14 : (y + -(h * k * ((h + D) + h) / (D * lkQ h D k)))⁻¹ = (D * lkQ h D k) / Δ14 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ14]; field_simp; ring
  simp only [g2G3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g2Rat, g2Root] <;>
    (try simp only [e1, e11, e12, e13, e14, ← hΔ]) <;> field_simp
  all_goals subst hΔ hΔ11 hΔ12 hΔ13 hΔ14; (try simp only [lkQ]); ring1

theorem g2_gap4 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ g2Z h D k) : ∀ q ∈ g2G4,
      SlGap (fun i y => (y + g2Root h D k i)⁻¹) (g2Rat h D k) y q := by
  have hQ := lkQ_pos hh hH hG
  have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ h * k / ((h
      + D) * (D + k)) ∧ y ≠ h * k / (D * (D + k)) ∧ y ≠ h * k / (D * (h + (D + k))) ∧ y ≠ h * k *
      ((h + D) + h) / (D * lkQ h D k) := by
    simpa [g2Z, hy] using hyZ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
  have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
  have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
  obtain ⟨Δ11, hΔ11⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have n11 : Δ11 ≠ 0 := fun h => hne.2.2.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have e11 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ11 := by
    rw [inv_eq_iff_eq_inv, inv_div, hΔ11]; field_simp; ring
  simp only [g2G4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [g2Rat, g2Root] <;>
    (try simp only [e1, e11, ← hΔ]) <;> field_simp
  all_goals subst hΔ hΔ11; (try simp only [lkQ]); ring1

/-- The hypotheses of the fibration; the pair `(5, 9)` is not in the table. -/
theorem g2_sys (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0) :
    RatSys g2Tab (g2Rat h D k) (g2Root h D k) (g2Lim h D k) 5 (h * (h + D) / ((D + k) * k))
      ((D + k) * k) (g2Z h D k) := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = (h + D) * (D + k) / (h *
      k) ∨ x = h * k / ((h + D) * (D + k)) ∨ x = h * k / (D * (D + k)) ∨ x = h * k / (D * (h + (D +
      k))) ∨ x = h * k * ((h + D) + h) / (D * lkQ h D k)) : x ∈ g2Z h D k := by
    simp only [g2Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine ⟨fun z hz => ?_, mZ (by positivity) (by simp), rfl, fun i hi => ?_, by decide, by decide,
    by decide, rfl, by positivity, fun y => ?_, fun y _ => ?_, fun i h0 hi h5 y hy => ?_,
    ⟨rfl, rfl⟩, fun y hy hyZ => ?_, rfl, fun i hi h0 => ?_, fun i hi h0 => ?_, rfl⟩
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 10, _ | 11, _ =>
      exact .inr (mZ (by simp only [g2Root, neg_neg]; positivity) (by simp [g2Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
      exact .inl (by simp only [g2Root]; positivity)
    | 12, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [g2Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [g2Root, neg_neg]; positivity) (by simp [g2Root]))
    | 13, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [g2Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [g2Root, neg_neg]; positivity) (by simp [g2Root]))
    | _ + 14, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [g2Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [g2Root, neg_neg]; positivity) (by simp [g2Root]))
  · sl_unfold [g2Rat]; field_simp; ring
  · sl_unfold [g2Rat]; positivity
  · simp only [g2Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [g2Rat]; constructor <;> positivity)
  · simp only [g2Tab, List.forall_mem_append]
    exact ⟨g2_gap0 hh hH hG, g2_gap1 hh hH hG hk hy hyZ, g2_gap2 hh hH hG hk hy hyZ,
      g2_gap3 hh hH hG hk hD hy hyZ, g2_gap4 hh hH hG hk hy hyZ⟩
  · simp only [g2Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [g2Tab, g2Lim] <;> positivity
  · simp only [g2Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [g2Tab, g2Rat, g2Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`. -/
theorem g2_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    {t : ℝ} (ht : 0 < t) : i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 10 12 2 =
      (g2Words.map fun w => g2K u h D k w * mword (w.map fun i => (g2Rat h D k i).val u) t).sum
        := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨A, hA⟩ : ∃ C, C = g2A u h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by rw [hA, g2A]; positivity
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = g2CQ u h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by rw [hCQ, g2CQ]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = -(h * k * (h + (D + k) + u * (D + k)) / ((h + (D + k)) * lkQ h D k * (1
    + u))) := ⟨_, rfl⟩
  have nK : K ≠ 0 := by rw [hK]; exact neg_ne_zero.2 (by positivity)
  have mCQ : 1 - CQ = -(h * (h + D) / (lkQ h D k * u)) := by
    rw [hCQ, g2CQ]; field_simp; simp only [lkQ]; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; exact absurd mCQ (neg_ne_zero.2 (by positivity)).symm
  set c := fun i => (g2Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, g2Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, g2Rat]
  have c2 : c 2 = (h + (D + k)) / h := by sl_unfold [hc, g2Rat]
  have c3 : c 3 = lkQ h D k / (h * (h + (D + k))) := by sl_unfold [hc, g2Rat]
  have c6 : c 6 = (h + (D + k) + u * (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, g2Rat]
  have c7 : c 7 = (h + (D + k)) * (1 + u) / (h + u * (h + (D + k))) := by
    sl_unfold [hc, g2Rat]
    congr 1; ring
  have c8 : c 8 = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, g2Rat]
    congr 1; ring
  have c9 : c 9 = lkQ h D k * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, g2Rat]
    congr 1; ring
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p3 : 0 < c 3 := by rw [c3]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have p7 : 0 < c 7 := by rw [c7]; positivity
  have p8 : 0 < c 8 := by rw [c8]; positivity
  have p9 : 0 < c 9 := by rw [c9]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a2 : (i1LastAffine y 2).1 = (t * (h * (h + D) + u * lkQ h D k) + lkQ h D k * (1 + u)) * (t +
    1) * t / ((D + k) * k) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r2 : i1J3Ratio y 2 = (t * (h * (h + D) + u * lkQ h D k) + lkQ h D k * (1 + u)) * (t + 1) /
    ((t * (h + u * (h + (D + k))) + (h + (D + k)) * (1 + u)) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r10 : i1J3Ratio y 10 = (t * h * (h + (D + k)) + lkQ h D k) * (t + 1) / ((t * h + (h + (D +
    k))) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r12 : i1J3Ratio y 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) /
    ((h + (D + k)) * k * u) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have ea : (i1LastAffine y 2).1 = t * (A * linProd [(1, c 1), (1, c 9)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one]
    rw [a2, hA, g2A, c1, c9]; field_simp
  have eP : i1J3Ratio y 10 / i1J3Ratio y 2 = linProd [(-1, c 2), (1, c 3), (1, c 7),
    (-1, c 9)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r10, r2, c2, c3, c7, c9]; field_simp
  have eQ : i1J3Ratio y 12 / i1J3Ratio y 2 = CQ * linProd [(1, c 7), (-1, c 9)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r12, r2, hCQ, g2CQ, c7, c9]; field_simp
  have dP : ∀ t, 0 ≤ t → 1 - linProd [(-1, c 2), (1, c 3), (1, c 7), (-1, c 9)] t = t * (K *
    linProd [(-1, c 2), (1, c 6), (-1, c 9)] t) := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [hK, c2, c3, c6, c7, c9]; field_simp; simp only [lkQ]; ring
  have dQ : ∀ t, 0 ≤ t → 1 - CQ * linProd [(1, c 7), (-1, c 9)] t = (1 - CQ) * linProd [(1, c 8),
    (-1, c 9)] t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCQ, hCQ, g2CQ, c7, c8, c9]; field_simp; simp only [lkQ]; ring
  have hi : i1J3Ratio y 2 ≠ 0 := by rw [r2]; positivity
  have H := t_split_one ht nA nCQ oCQ nK [(1, c 1), (1, c 9)] [(-1, c 2), (1, c 3), (1, c 7), (-1,
    c 9)] [(1, c 7), (-1, c 9)] [(-1, c 2), (1, c 6), (-1, c 9)] [(1, c 8), (-1, c 9)] (by simp
    [p1, p9]) (by simp [p2, p3, p7, p9]) (by simp [p7, p9]) (by simp [p2, p6, p9]) (by simp [p8,
    p9]) ea eP eQ hi dP dQ
  refine H.trans ?_
  have m0 := mword_mul_one (x := c 1) (y := c 3) (p1.le) (p3.le) ht
  have m1 := mword_mul_one (x := c 1) (y := c 2) (p1.le) (p2.le) ht
  have m2 := mword_mul_one (x := c 9) (y := c 3) (p9.le) (p3.le) ht
  have m3 := mword_mul_one (x := c 9) (y := c 2) (p9.le) (p2.le) ht
  have m4 := mword_mul_one (x := c 0) (y := c 3) (c0.ge) (p3.le) ht
  have m5 := mword_mul_one (x := c 0) (y := c 2) (c0.ge) (p2.le) ht
  rw [← c0]
  simp only [g2Words, g2K, g2Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    mword_nil, ← hA, ← hCQ]
  push_cast
  linear_combination (-1) * m0 + m1 + (-1) * m2 + m3 + (-1) * m4 + m5

/-- The `π ^ 2` terms of the pole `d` cancel. -/
theorem g2_corr (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hn : -lkTd u h D k > 0) : (g2Words.map fun w => g2K u h D k w *
      pvCorr (-lkTd u h D k) (w.map fun i => (g2Rat h D k i).val u)).sum = 0 := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E, hE⟩ : ∃ E, E = u * (D + k) * k - h * (h + D) := ⟨_, rfl⟩
  have e : -lkTd u h D k = (h + D) * (h + (D + k)) / E := by rw [lkTd, ← div_neg, hE, neg_sub]
  have hE0 : 0 < E := (div_pos_iff_of_pos_left (by positivity)).1 (e ▸ hn)
  have c0 : (g2Rat h D k 0).val u = 0 := by sl_unfold [g2Rat]
  have c1 : (g2Rat h D k 1).val u = 1 := by sl_unfold [g2Rat]
  have c2 : (g2Rat h D k 2).val u = (h + (D + k)) / h := by
    sl_unfold [g2Rat]
  have c3 : (g2Rat h D k 3).val u = lkQ h D k / (h * (h + (D + k))) := by
    sl_unfold [g2Rat]
  have c6 : (g2Rat h D k 6).val u = (h + (D + k) + u * (D + k)) / (h + u * (D + k)) := by
    sl_unfold [g2Rat]
  have c7 : (g2Rat h D k 7).val u = (h + (D + k)) * (1 + u) / (h + u * (h + (D + k))) := by
    sl_unfold [g2Rat]; congr 1; ring
  have c8 : (g2Rat h D k 8).val u = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D
    k) := by
    sl_unfold [g2Rat]; congr 1; ring
  have c9 : (g2Rat h D k 9).val u = lkQ h D k * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [g2Rat]; congr 1; ring
  have a1 : -lkTd u h D k + 1 = (D + k) * (h + D + u * k) / E := by
    rw [e]; field_simp; rw [hE]; ring
  have a2 : -lkTd u h D k + (h + (D + k)) / h = (D + k) * (h + (D + k)) * k * u / (h * E) := by
    rw [e]; field_simp; rw [hE]; ring
  have a3 : -lkTd u h D k + lkQ h D k / (h * (h + (D + k))) = (D + k) * k * (h * (h + D) + u * lkQ
    h D k) / (h * (h + (D + k)) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  have a6 : -lkTd u h D k + (h + (D + k) + u * (D + k)) / (h + u * (D + k)) = (D + k) * (k ^ 2 + (h
    + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * u / ((h + u * (D + k)) * E) := by
    rw [e]; field_simp; rw [hE]; ring
  have a8 : -lkTd u h D k + (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D k) = (h
    + D) * (h + (D + k)) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * u / ((h
    * (h + D) + u * lkQ h D k) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  simp only [g2Words, g2K, g2Coef, g2A, g2CQ, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, pvCorr, c0, c1, c2, c3, c6, c7, c8, c9, add_zero, mwordInf_c1, mwordInf_c0, a1,
    a2, a3, a6, a8]
  rw [e]
  simp (disch := positivity) only [mwordInf_singleton, log_div, log_mul]
  ring

/-- The value of the term `T(10,12;2)/δ`; the sign of the term in `i1J3_terms` is included. -/
noncomputable def i1BValG2 (h D k u : ℝ) : ℝ :=
  (g2Words.map fun w => g2K u h D k w * (lkPf u h D k 0 * g2V h D k u (1 :: w) + lkPf u h D k 1 *
    g2V h D k u (5 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * g2V h D k u (4 :: w) + lkPf u h D k
    2 * if w = [] then (lkTb h D)⁻¹ else (g2V h D k u w - g2V h D k u (4 :: w.tail)) / (lkTb h D -
    (g2Rat h D k (w.headD 0)).val u))).sum

/-- **The term `T(10,12;2)`.** Its `t` integral is a sum of words in `u` glued at the roots. -/
theorem g2_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ g2Z h D k) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * -(t * (1 + t) ^ 2 * (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
        (i1J3T y 10 12 2 / i1J3Beta y ^ 2)))) |lkTd u h D k| (i1BValG2 h D k u) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ h * k / ((h +
    D) * (D + k)) ∧ u ≠ h * k / (D * (D + k)) ∧ u ≠ h * k / (D * (h + (D + k))) ∧ u ≠ h * k * ((h +
    D) + h) / (D * lkQ h D k) := by
    simpa [g2Z, hu] using hZ
  have hd : h * (h + D) - u * (D + k) * k ≠ 0 := fun e => hne.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have c1 : (g2Rat h D k 1).val u = 1 := by sl_unfold [g2Rat]
  have c4 : (g2Rat h D k 4).val u = lkTb h D := by sl_unfold [g2Rat, lkTb]
  have c5 : (g2Rat h D k 5).val u = lkTd u h D k := by
    rw [lkTd]; sl_unfold [g2Rat]; congr 1; ring
  have p4 : 0 < lkTb h D := by unfold lkTb; positivity
  have hc : lkTd u h D k ≠ 0 := div_ne_zero (by positivity) hd
  have H := (g2_sys hh hH hG hk hD).term_value (l := 9) (e := 1) (m := 4) (y := u) (by decide)
    (T' := { g2Tab with gaps := (5, 9, []) :: g2Tab.gaps }) rfl (X := g2Group) (by decide)
    (W := g2Words₀) (L := g2Words) rfl (by unfold PvOk; decide) (by unfold PvOk; decide)
    (by unfold PvOk; decide) hu hZ (lkPf u h D k 0) (lkPf u h D k 1)
    (-(lkPf u h D k 0 + lkPf u h D k 1)) (lkPf u h D k 2) (g2K u h D k)
    (by simp [g2Group, g2K, g2Coef]) c1 (by decide) (c4 ▸ p4) (by decide) ?_
    (fun hn => c5 ▸ ?_)
  · simp only [c4, c5] at H
    convert H.congr (b := 0) (abs_pos.2 hc) fun t ht hne _ => ?_ using 1
    · exact congrArg List.sum (List.map_congr_left fun w _ => by simp only [g2V]; ring)
    · have h0 : t + lkTd u h D k ≠ 0 := fun h => hne (by
        rw [← abs_neg, ← eq_neg_of_add_eq_zero_left h, abs_of_pos ht])
      exact (congrArg (t * ·) (lk_pf hu hh hD hH hG hk hd ht h0 _)).trans (by
        rw [g2_words hh hH hG hk hu ht]
        simp only [g2Words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring)
  · have e0 : ∀ w ∈ g2Words, ∀ x ∈ w.head?,
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 8 := by
      decide
    intro w hw x hx
    rw [c4]
    rcases e0 w hw x hx with rfl | rfl | rfl | rfl | rfl | rfl
    · sl_unfold [g2Rat]; exact p4.ne
    · intro e0
      have e : (g2Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [g2Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (g2Rat h D k 2).val u - lkTb h D = k / h := by
        sl_unfold [g2Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (by positivity)
    · intro e0
      have e : (g2Rat h D k 3).val u - lkTb h D = k / (h + (D + k)) := by
        sl_unfold [g2Rat, lkTb]; field_simp; simp only [lkQ]; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (by positivity)
    · intro e0
      have e : (g2Rat h D k 6).val u - lkTb h D = -((u * (D * (D + k)) - h * k) / (h * (h + u * (D
        + k)))) := by
        sl_unfold [g2Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      have n0 : u * (D * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2.1 (by
        rw [eq_div_iff (by positivity)]; linarith)
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (g2Rat h D k 8).val u - lkTb h D = -((h + D) * (u * ((h + D) * (D + k)) - h * k) /
        (h * (h * (h + D) + u * lkQ h D k))) := by
        sl_unfold [g2Rat, lkTb]; field_simp; simp only [lkQ]; ring
      rw [e0, sub_self] at e
      have n0 : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.1 (by
        rw [eq_div_iff (by positivity)]; linarith)
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
  · have := g2_corr hh hH hG hk hu (by simpa [c5] using hn)
    simpa using this

end QED.ThreeLoopE
