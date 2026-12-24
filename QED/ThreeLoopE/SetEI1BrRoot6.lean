/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrConst
public import QED.ThreeLoopE.SetEI1N126
public import QED.ThreeLoopE.SetEI1N136
public import QED.ThreeLoopE.SetEI1N86
public import QED.ThreeLoopE.SetEI1R8126

/-!
# The words of the terms with `r_6` in the common table

The terms `N(8;6)`, `N(12;6)`, `N(13;6)`, `T(8,12;6)` contain `m` with `m ^ 2 = k * (D + k)` only in
the two roots `lk6N`, `-lk6P` of the quadratic kernel. In the table `i1IdT` these are the kernels
`14` and `15`:

* `i1IdKer_lk6N`, `i1IdKer_lk6P`: `i1IdKer h D k m 14 = -lk6N h D k m`, `i1IdKer h D k m 15 =
  lk6P h D k m`;
* `lk6N_mem`: the gluing point `lk6N` is one of the roots `i1IdL`;
* `n86V_eq`, `n126V_eq`, `n136V_eq`, `r8126V_eq`: the words of the four terms are words of `i1IdT`;
* `n86Z_not_mem` and the like: outside `i1IdL` one is outside the roots of the term.

For the use without a parameter, `i1Id_sqrt` gives the two hypotheses for `m = √(k * (D + k))`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The square root satisfies the two hypotheses on `m`. -/
theorem i1Id_sqrt (hG : 0 < D + k) (hk : 0 < k) :
    0 < √(k * (D + k)) ∧ √(k * (D + k)) ^ 2 = k * (D + k) :=
  ⟨sqrt_pos.2 (by positivity), sq_sqrt (by positivity)⟩

/-! ### The two roots -/

theorem lkQ_eq_mul (hm2 : m ^ 2 = k * (D + k)) :
    lkQ h D k = (h + D + k - m) * (h + D + k + m) := by
  simp only [lkQ]; linear_combination hm2

theorem lk6_sub_pos (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) : 0 < h + D + k - m := by
  have hQ := lkQ_pos hh hH hG
  rw [lkQ_eq_mul hm2] at hQ
  exact pos_of_mul_pos_left hQ (by linarith)

/-- **The kernel `15` of the table is the negative root of the quadratic polynomial.** -/
theorem i1IdKer_lk6P (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) : i1IdKer h D k m 15 = lk6P h D k m := by
  have hQ := lkQ_pos hh hH hG
  have h1 : 0 < h + D + k + m := by linarith
  simp only [i1IdKer, lk6P]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  simp only [lkQ]
  linear_combination (-(m * h * (h + D))) * hm2

/-- **The kernel `14` of the table is the positive root of the quadratic polynomial.** -/
theorem i1IdKer_lk6N (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) : i1IdKer h D k m 14 = -lk6N h D k m := by
  have hQ := lkQ_pos hh hH hG
  have h1 := lk6_sub_pos hh hH hG hm hm2
  simp only [i1IdKer, lk6N]
  rw [neg_inj, div_eq_div_iff (by positivity) (by positivity)]
  simp only [lkQ]
  linear_combination (-(m * h * (h + D))) * hm2

/-- **The gluing point `lk6N` is a root of the common table.** -/
theorem lk6N_mem (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) : lk6N h D k m ∈ i1IdL h D k m :=
  i1IdL_mem.2 ⟨⟨14, by norm_num, by rw [i1IdKer_lk6N hh hH hG hm hm2, neg_neg]⟩,
    lk6N_pos hh hH hG hk hm hm2⟩

/-- The words `[0]` and `[0, 0]` of the common table vanish; they do not occur in the rows. -/
theorem i1IdH_zeros (L : List ℝ) (h D k m u : ℝ) :
    i1IdH L h D k m u [0] = 0 ∧ i1IdH L h D k m u [0, 0] = 0 := by
  have h1 : equal (i1IdT.fib 1 [0]) [] = true := by decide +kernel
  have h2 : equal (i1IdT.fib 2 [0, 0]) [] = true := by decide +kernel
  constructor
  · rw [i1IdH, List.length_singleton, value_eq_of_equal h1, value_nil]
  · rw [i1IdH, show [0, 0].length = 2 from rfl, value_eq_of_equal h2, value_nil]

/-- The rational kernels of the four terms, in the form of their root functions. -/
theorem i1IdKer_rat (h D k m : ℝ) :
    i1IdKer h D k m 2 = h * (h + D) / lkQ h D k ∧
    i1IdKer h D k m 3 = -(h * k / ((h + D) * (D + k))) ∧
    i1IdKer h D k m 6 = -((h + D) * (D + k) / (h * k)) ∧
    i1IdKer h D k m 8 = -(h * (h + D) / ((D + k) * k)) ∧
    i1IdKer h D k m 9 = (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k) ∧
    i1IdKer h D k m 16 = ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 +
      2 * h * (h + D) * k) / (k * lkQ h D k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [i1IdKer, lkQ] <;> ring_nf

/-- The limits of the letters of the four terms. -/
theorem i1IdLim_g6 (h D k : ℝ) :
    i1IdLim h D k 2 = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) /
      (h * (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k))) ∧
    i1IdLim h D k 3 = (h + (D + k)) / h ∧
    i1IdLim h D k 12 = (h + (D + k)) * ((h + D) * (D + k) + h * k) /
      (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k))) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [i1IdLim] <;> congr 1 <;> ring

/-- The candidates for the gluing points of the four terms. -/
theorem i1Id_g6_root (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {z : ℝ} (hz : z = h * (h + D) / ((D + k) * k) ∨ z = 1 ∨
      z = lk6N h D k m ∨ z = h * k / ((h + D) * (D + k)) ∨ z = (h + D) * (D + k) / (h * k)) :
    ∃ j < 21, -i1IdKer h D k m j = z := by
  obtain ⟨-, k3, k6, k8, -, -⟩ := i1IdKer_rat h D k m
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, by norm_num, by rw [k8, neg_neg]⟩
  · exact ⟨13, by norm_num, by simp [i1IdKer]⟩
  · exact ⟨14, by norm_num, by rw [i1IdKer_lk6N hh hH hG hm hm2, neg_neg]⟩
  · exact ⟨3, by norm_num, by rw [k3, neg_neg]⟩
  · exact ⟨6, by norm_num, by rw [k6, neg_neg]⟩

/-! ### The term `N(8;6)` -/

/-- The letters of `n86Rat` in the common table. -/
def n86BrLet : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 23
  | 3 => 16
  | 4 => 3
  | _ => 2

/-- The kernels `n86Root` in the common table. -/
def n86BrKer : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 1
  | 3 => 2
  | 4 => 9
  | 5 => 15
  | 6 => 16
  | 7 => 14
  | 8 => 3
  | _ => 6

/-- The limits `n86Lim` in the common table. -/
def n86BrLim : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 17
  | 3 => 3
  | _ => 2

/-- The words in the value of `N(8;6)`. -/
def n86BrWords : List (List ℕ) := [[0], [0, 0], [0, 1], [0, 5], [1], [1, 0], [1, 1], [1, 5], [2],
  [2, 0], [2, 1], [2, 5], [4], [4, 5]]

theorem n86BrKer_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (i : ℕ) :
    i1IdKer h D k m (n86BrKer i) = n86Root h D k m i := by
  obtain ⟨k2, k3, k6, k8, k9, k16⟩ := i1IdKer_rat h D k m
  have k14 := i1IdKer_lk6N hh hH hG hm hm2
  have k15 := i1IdKer_lk6P hh hH hG hm hm2
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 =>
    first | rfl | exact k2 | exact k3 | exact k6 | exact k8 | exact k9 | exact k14 | exact k15 |
      exact k16

theorem n86BrLim_eq (i : ℕ) : i1IdLim h D k (n86BrLim i) = n86Lim h D k i := by
  obtain ⟨l2, l3, -⟩ := i1IdLim_g6 h D k
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    first | rfl | exact l2 | exact l3

theorem n86Z_root (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {z : ℝ} (hz : z ∈ n86Z h D k m) :
    0 < z ∧ ∃ j < 21, -i1IdKer h D k m j = z := by
  simp only [n86Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  exact ⟨hz.2, i1Id_g6_root hh hH hG hm hm2 (by tauto)⟩

/-- Outside the roots of the common table one is outside the roots of `N(8;6)`. -/
theorem n86Z_not_mem (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (huL : u ∉ i1IdL h D k m) : u ∉ n86Z h D k m := fun hz =>
  huL (i1IdL_mem.2 (n86Z_root hh hH hG hm hm2 hz).symm)

theorem n86Br_fib : (n86BrWords.all fun w => equal (ren n86BrKer n86BrLim
    (n86Tab.fib w.length w)) (i1IdT.fib (w.map n86BrLet).length (w.map n86BrLet))) =
      true := by
  decide +kernel

/-- **The words of `N(8;6)` are words of the common table.** -/
theorem n86V_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {w : List ℕ}
    (hw : w ∈ n86BrWords) :
    n86V h D k m u w = i1IdH (i1IdL h D k m) h D k m u (w.map n86BrLet) := by
  refine i1IdH_of_fib n86BrKer n86BrLim (n86BrKer_eq hh hH hG hm hm2) n86BrLim_eq
    (fun z => n86Z_root hh hH hG hm hm2) (fun i hi => ?_) hu huL
    (List.all_eq_true.1 n86Br_fib w hw)
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  refine Finset.mem_filter.2 ⟨?_, neg_pos.2 hi⟩
  match i, hi with
  | 0, hi | 1, hi | 2, hi | 3, hi | 4, hi | 5, hi | 6, hi | 7, hi | 8, hi | _ + 9, hi =>
    first
    | exact absurd hi (not_lt.2 (by simp only [n86Root]; positivity))
    | simp [n86Root]

/-! ### The term `N(12;6)` -/

/-- The letters of `n126Rat` in the common table. -/
def n126BrLet : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 23
  | 3 => 16
  | 4 => 8
  | 5 => 3
  | _ => 2

/-- The kernels `n126Root` in the common table. -/
def n126BrKer : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 9
  | 6 => 15
  | 7 => 13
  | 8 => 14
  | 9 => 3
  | _ => 6

/-- The limits `n126Lim` in the common table. -/
def n126BrLim : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 17
  | 3 => 3
  | _ => 2

/-- The words in the value of `N(12;6)`. -/
def n126BrWords : List (List ℕ) := [[0], [0, 0], [0, 1], [0, 6], [1], [1, 0], [1, 1], [1, 6],
  [0, 4], [1, 4], [5], [5, 4], [5, 6]]

theorem n126BrKer_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (i : ℕ) :
    i1IdKer h D k m (n126BrKer i) = n126Root h D k m i := by
  obtain ⟨k2, k3, k6, k8, k9, -⟩ := i1IdKer_rat h D k m
  have k14 := i1IdKer_lk6N hh hH hG hm hm2
  have k15 := i1IdKer_lk6P hh hH hG hm hm2
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 =>
    first | rfl | exact k2 | exact k3 | exact k6 | exact k8 | exact k9 | exact k14 | exact k15

theorem n126BrLim_eq (i : ℕ) : i1IdLim h D k (n126BrLim i) = n126Lim h D k i := by
  obtain ⟨l2, l3, -⟩ := i1IdLim_g6 h D k
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    first | rfl | exact l2 | exact l3

theorem n126Z_root (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {z : ℝ} (hz : z ∈ n126Z h D k m) :
    0 < z ∧ ∃ j < 21, -i1IdKer h D k m j = z := by
  simp only [n126Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  exact ⟨hz.2, i1Id_g6_root hh hH hG hm hm2 (by tauto)⟩

/-- Outside the roots of the common table one is outside the roots of `N(12;6)`. -/
theorem n126Z_not_mem (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (huL : u ∉ i1IdL h D k m) : u ∉ n126Z h D k m := fun hz =>
  huL (i1IdL_mem.2 (n126Z_root hh hH hG hm hm2 hz).symm)

theorem n126Br_fib : (n126BrWords.all fun w => equal (ren n126BrKer n126BrLim
    (n126Tab.fib w.length w)) (i1IdT.fib (w.map n126BrLet).length (w.map n126BrLet))) =
      true := by
  decide +kernel

/-- **The words of `N(12;6)` are words of the common table.** -/
theorem n126V_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {w : List ℕ}
    (hw : w ∈ n126BrWords) :
    n126V h D k m u w = i1IdH (i1IdL h D k m) h D k m u (w.map n126BrLet) := by
  refine i1IdH_of_fib n126BrKer n126BrLim (n126BrKer_eq hh hH hG hm hm2) n126BrLim_eq
    (fun z => n126Z_root hh hH hG hm hm2) (fun i hi => ?_) hu huL
    (List.all_eq_true.1 n126Br_fib w hw)
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  refine Finset.mem_filter.2 ⟨?_, neg_pos.2 hi⟩
  match i, hi with
  | 0, hi | 1, hi | 2, hi | 3, hi | 4, hi | 5, hi | 6, hi | 7, hi | 8, hi | 9, hi | _ + 10, hi =>
    first
    | exact absurd hi (not_lt.2 (by simp only [n126Root]; positivity))
    | simp [n126Root]

/-! ### The term `N(13;6)` -/

/-- The letters of `n136Rat` in the common table. -/
def n136BrLet : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 23
  | 3 => 16
  | 4 => 14
  | _ => 2

/-- The kernels `n136Root` in the common table. -/
def n136BrKer : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 9
  | 3 => 1
  | 4 => 2
  | 5 => 15
  | 6 => 16
  | 7 => 6
  | 8 => 14
  | _ => 3

/-- The limits `n136Lim` in the common table. -/
def n136BrLim : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 17
  | 3 => 3
  | 4 => 12
  | _ => 2

/-- The words in the value of `N(13;6)`. -/
def n136BrWords : List (List ℕ) := [[1], [1, 0], [1, 1], [1, 5], [2], [2, 0], [2, 1], [2, 5], [4],
  [4, 0], [4, 1], [4, 5], [1, 4], [2, 4]]

theorem n136BrKer_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (i : ℕ) :
    i1IdKer h D k m (n136BrKer i) = n136Root h D k m i := by
  obtain ⟨k2, k3, k6, k8, k9, k16⟩ := i1IdKer_rat h D k m
  have k14 := i1IdKer_lk6N hh hH hG hm hm2
  have k15 := i1IdKer_lk6P hh hH hG hm hm2
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 =>
    first | rfl | exact k2 | exact k3 | exact k6 | exact k8 | exact k9 | exact k14 | exact k15 |
      exact k16

theorem n136BrLim_eq (i : ℕ) : i1IdLim h D k (n136BrLim i) = n136Lim h D k i := by
  obtain ⟨l2, l3, l12⟩ := i1IdLim_g6 h D k
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    first | rfl | exact l2 | exact l3 | exact l12

theorem n136Z_root (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {z : ℝ} (hz : z ∈ n136Z h D k m) :
    0 < z ∧ ∃ j < 21, -i1IdKer h D k m j = z := by
  simp only [n136Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  exact ⟨hz.2, i1Id_g6_root hh hH hG hm hm2 (by tauto)⟩

/-- Outside the roots of the common table one is outside the roots of `N(13;6)`. -/
theorem n136Z_not_mem (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (huL : u ∉ i1IdL h D k m) : u ∉ n136Z h D k m := fun hz =>
  huL (i1IdL_mem.2 (n136Z_root hh hH hG hm hm2 hz).symm)

theorem n136Br_fib : (n136BrWords.all fun w => equal (ren n136BrKer n136BrLim
    (n136Tab.fib w.length w)) (i1IdT.fib (w.map n136BrLet).length (w.map n136BrLet))) =
      true := by
  decide +kernel

/-- **The words of `N(13;6)` are words of the common table.** -/
theorem n136V_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {w : List ℕ}
    (hw : w ∈ n136BrWords) :
    n136V h D k m u w = i1IdH (i1IdL h D k m) h D k m u (w.map n136BrLet) := by
  refine i1IdH_of_fib n136BrKer n136BrLim (n136BrKer_eq hh hH hG hm hm2) n136BrLim_eq
    (fun z => n136Z_root hh hH hG hm hm2) (fun i hi => ?_) hu huL
    (List.all_eq_true.1 n136Br_fib w hw)
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  refine Finset.mem_filter.2 ⟨?_, neg_pos.2 hi⟩
  match i, hi with
  | 0, hi | 1, hi | 2, hi | 3, hi | 4, hi | 5, hi | 6, hi | 7, hi | 8, hi | _ + 9, hi =>
    first
    | exact absurd hi (not_lt.2 (by simp only [n136Root]; positivity))
    | simp [n136Root]

/-! ### The term `T(8,12;6)` -/

/-- The letters of `r8126Rat` in the common table. -/
def r8126BrLet : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 23
  | 3 => 16
  | 4 => 8
  | 5 => 3
  | _ => 2

/-- The kernels `r8126Root` in the common table. -/
def r8126BrKer : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 9
  | 6 => 15
  | 7 => 16
  | 8 => 13
  | 9 => 6
  | 10 => 14
  | _ => 3

/-- The limits `r8126Lim` in the common table. -/
def r8126BrLim : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 17
  | 3 => 3
  | _ => 2

/-- The words in the value of `T(8,12;6)`. -/
def r8126BrWords : List (List ℕ) := [[0], [0, 0], [0, 1], [0, 4], [0, 5], [0, 0, 4], [0, 1, 4],
  [0, 4, 0], [0, 4, 1], [0, 4, 6], [0, 5, 4], [1], [1, 0], [1, 1], [1, 4], [1, 5], [1, 0, 4],
  [1, 1, 4], [1, 4, 0], [1, 4, 1], [1, 4, 6], [1, 5, 4], [2], [2, 0], [2, 1], [2, 4], [2, 5],
  [2, 0, 4], [2, 1, 4], [2, 4, 0], [2, 4, 1], [2, 4, 6], [2, 5, 4], [4], [5], [4, 0], [4, 1],
  [4, 6], [5, 4], [2, 6]]

theorem r8126BrKer_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (i : ℕ) :
    i1IdKer h D k m (r8126BrKer i) = r8126Root h D k m i := by
  obtain ⟨k2, k3, k6, k8, k9, k16⟩ := i1IdKer_rat h D k m
  have k14 := i1IdKer_lk6N hh hH hG hm hm2
  have k15 := i1IdKer_lk6P hh hH hG hm hm2
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 =>
    first | rfl | exact k2 | exact k3 | exact k6 | exact k8 | exact k9 | exact k14 | exact k15 |
      exact k16

theorem r8126BrLim_eq (i : ℕ) : i1IdLim h D k (r8126BrLim i) = r8126Lim h D k i := by
  obtain ⟨l2, l3, -⟩ := i1IdLim_g6 h D k
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    first | rfl | exact l2 | exact l3

theorem r8126Z_root (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) {z : ℝ} (hz : z ∈ r8126Z h D k m) :
    0 < z ∧ ∃ j < 21, -i1IdKer h D k m j = z := by
  simp only [r8126Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  exact ⟨hz.2, i1Id_g6_root hh hH hG hm hm2 (by tauto)⟩

/-- Outside the roots of the common table one is outside the roots of `T(8,12;6)`. -/
theorem r8126Z_not_mem (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (huL : u ∉ i1IdL h D k m) :
    u ∉ r8126Z h D k m := fun hz =>
  huL (i1IdL_mem.2 (r8126Z_root hh hH hG hm hm2 hz).symm)

theorem r8126Br_fib : (r8126BrWords.all fun w => equal (ren r8126BrKer r8126BrLim
    (r8126Tab.fib w.length w)) (i1IdT.fib (w.map r8126BrLet).length (w.map r8126BrLet))) =
      true := by
  decide +kernel

/-- **The words of `T(8,12;6)` are words of the common table.** -/
theorem r8126V_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {w : List ℕ}
    (hw : w ∈ r8126BrWords) :
    r8126V h D k m u w = i1IdH (i1IdL h D k m) h D k m u (w.map r8126BrLet) := by
  refine i1IdH_of_fib r8126BrKer r8126BrLim (r8126BrKer_eq hh hH hG hm hm2) r8126BrLim_eq
    (fun z => r8126Z_root hh hH hG hm hm2) (fun i hi => ?_) hu huL
    (List.all_eq_true.1 r8126Br_fib w hw)
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  refine Finset.mem_filter.2 ⟨?_, neg_pos.2 hi⟩
  match i, hi with
  | 0, hi | 1, hi | 2, hi | 3, hi | 4, hi | 5, hi | 6, hi | 7, hi | 8, hi | 9, hi | 10, hi
  | _ + 11, hi =>
    first
    | exact absurd hi (not_lt.2 (by simp only [r8126Root]; positivity))
    | simp [r8126Root]

end QED.ThreeLoopE
