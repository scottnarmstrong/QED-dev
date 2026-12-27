/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.TailOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sum over the six assignments

The lengths are `M r`, `M`, `M (1 + r w)` with `0 < r, w < 1`, and `K = majorantTotal M (r M)`.

* `sixSum_pair_le`: for `M ≥ 1` the number `r³ M⁶ |sixSum|` is at most `r * K * pairTotal`. The
  factor `r` comes from the pairs of assignments in which the two long sides are exchanged.
* `sixSum_plain_le`: the same number is at most `K` times a sum of bounds of the numerators.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Tail

variable {M r w : ℝ}

/-! ### The shape -/

theorem sides_shape (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) : Sides r 1 (1 + r * w) := by
  have h₁ := mul_pos hr.1 hw.1
  have h₂ : r * w < r := mul_lt_of_lt_one_right hr.1 hw.2
  constructor <;> linarith [hr.1, hr.2]

theorem Sides.swap_first {a b c : ℝ} (h : Sides a b c) : Sides b a c :=
  ⟨h.pos₂, h.pos₁, h.pos₃, h.lt₂, h.lt₁, by linarith [h.lt₃]⟩

theorem Sides.swap_last {a b c : ℝ} (h : Sides a b c) : Sides a c b :=
  ⟨h.pos₁, h.pos₃, h.pos₂, by linarith [h.lt₁], h.lt₃, h.lt₂⟩

theorem outerCos_comm (a b c : ℝ) : outerCos a b c = outerCos b a c := by
  rw [outerCos, outerCos]; congr 1 <;> ring

/-- The two cosines at the short side are near to `w` and `-w`. -/
theorem outerCos_near (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |outerCos r 1 (1 + r * w) - w| ≤ r ∧ |outerCos r (1 + r * w) 1 - -w| ≤ r := by
  obtain ⟨r₀, r₁⟩ := hr
  obtain ⟨w₀, w₁⟩ := hw
  have rw₀ := mul_pos r₀ w₀
  have w₂ : 0 ≤ 1 - w ^ 2 := by nlinarith
  have w₃ : 1 - w ^ 2 ≤ 1 := by nlinarith
  have k : r * (1 - w ^ 2) ≤ r := mul_le_of_le_one_right r₀.le w₃
  have k' : 0 ≤ r * (1 - w ^ 2) := by positivity
  constructor
  · have e : outerCos r 1 (1 + r * w) - w = -(r * (1 - w ^ 2) / 2) := by
      rw [outerCos]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  · have e : outerCos r (1 + r * w) 1 - -w = -(r * (1 - w ^ 2) / (2 * (1 + r * w))) := by
      rw [outerCos]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    refine (div_le_self k' (by linarith)).trans k

/-- The three squares for the two triples with the short side first. -/
theorem slots_shape (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (M : ℝ) :
    Slots M (r * M) (3 * r) ((M * r) ^ 2) (M ^ 2) (M ^ 2) ((M * r) ^ 2) ((M * 1) ^ 2)
      ((M * (1 + r * w)) ^ 2) := by
  obtain ⟨r₀, r₁⟩ := hr
  obtain ⟨w₀, w₁⟩ := hw
  have rw₀ := mul_pos r₀ w₀
  have rw₁ : r * w ≤ r := mul_le_of_le_one_right r₀.le w₁.le
  have hM := sq_nonneg M
  refine Or.inl ⟨⟨by ring, by ring⟩, ⟨rfl, by rw [mul_one], ?_⟩, rfl, ?_, ?_⟩
  · rw [mul_one]; nlinarith
  · rw [mul_pow]
    exact le_mul_of_one_le_right hM (one_le_pow₀ (by linarith))
  · rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hM
    have : (1 + r * w) ^ 2 ≤ (1 + r) ^ 2 := by gcongr
    nlinarith

/-! ### One pair -/

/-- Two products with nearly opposite first factors and nearly equal second factors. -/
theorem pair_scalar {K E S N c d v₁ v₂ β P₁ P₂ P₀ μ₁ μ₂ : ℝ} (hr : 0 ≤ r) (hE : 0 ≤ E)
    (h₁ : |v₁ - β| ≤ r * E) (h₂ : |v₂ + β| ≤ r * E) (hβ : |β| ≤ S) (n₁ : |v₁| ≤ N) (n₂ : |v₂| ≤ N)
    (p₁ : |P₁| ≤ c * K) (p₂ : |P₂| ≤ c * K) (q₁ : |P₁ - P₀| ≤ 3 * r * d * K)
    (q₂ : |P₂ - P₀| ≤ 3 * r * d * K) (l₁ : 0 ≤ 1 - μ₁) (l₁' : 1 - μ₁ ≤ 3 * r) (l₂ : 0 ≤ 1 - μ₂)
    (l₂' : 1 - μ₂ ≤ 3 * r) :
    |μ₁ * (v₁ * P₁) + μ₂ * (v₂ * P₂)| ≤ r * K * (2 * E * c + 6 * S * d + 6 * N * c) := by
  have hN := (abs_nonneg _).trans n₁
  have hS := (abs_nonneg _).trans hβ
  have e : μ₁ * (v₁ * P₁) + μ₂ * (v₂ * P₂) = (v₁ - β) * P₁ + (v₂ + β) * P₂ +
      β * (P₁ - P₀) + -(β * (P₂ - P₀)) + -((1 - μ₁) * (v₁ * P₁)) + -((1 - μ₂) * (v₂ * P₂)) := by
    ring
  have s₁ : |(v₁ - β) * P₁| ≤ r * E * (c * K) := by rw [abs_mul]; gcongr
  have s₂ : |(v₂ + β) * P₂| ≤ r * E * (c * K) := by rw [abs_mul]; gcongr
  have s₃ : |β * (P₁ - P₀)| ≤ S * (3 * r * d * K) := by rw [abs_mul]; gcongr
  have s₄ : |-(β * (P₂ - P₀))| ≤ S * (3 * r * d * K) := by rw [abs_neg, abs_mul]; gcongr
  have s₅ : |-((1 - μ₁) * (v₁ * P₁))| ≤ 3 * r * (N * (c * K)) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg l₁]; gcongr
  have s₆ : |-((1 - μ₂) * (v₂ * P₂))| ≤ 3 * r * (N * (c * K)) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg l₂]; gcongr
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add s₁ s₂)) s₃)) s₄)) s₅)
  linarith

/-- The bound of a pair for the table `l` in the row `i`. -/
noncomputable def pairSize (l : List Term) (i : Fin 12) : ℝ :=
  2 * change l * loopSize i + 6 * baseNorm l * loopChange i + 6 * norm l 1 2 * loopSize i

theorem loopSize_nonneg (i : Fin 12) : 0 ≤ loopSize i := by
  fin_cases i <;> simp [loopSize]

theorem loopChange_nonneg (i : Fin 12) : 0 ≤ loopChange i := by
  fin_cases i <;> simp [loopChange]

theorem abs_le_one_of_mem {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) : |u| ≤ 1 ∧ |1 - u| ≤ 1 := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The factors of the denominators of the two assignments of a pair. -/
theorem denominator_factors (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (i : Fin 12) :
    (0 ≤ 1 - (rowDen (1 + r * w) i)⁻¹ ∧ 1 - (rowDen (1 + r * w) i)⁻¹ ≤ 3 * r) ∧
      0 ≤ 1 - ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹ ∧
        1 - ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹ ≤ 3 * r := by
  obtain ⟨r₀, r₁⟩ := hr
  obtain ⟨w₀, w₁⟩ := hw
  have rw₀ := mul_pos r₀ w₀
  have rw₁ : r * w ≤ r := mul_le_of_le_one_right r₀.le w₁.le
  have L : 1 ≤ 1 + r * w := by linarith
  have inv {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ (1 + r * w) ^ 3) : 0 ≤ 1 - u⁻¹ ∧ 1 - u⁻¹ ≤ 3 * r := by
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h₁), ?_⟩
    have k₁ : ((1 + r * w) ^ 3)⁻¹ ≤ u⁻¹ := by gcongr
    have k₂ : 1 - 3 * r ≤ ((1 + r * w) ^ 3)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      have : (1 - 3 * r) * (1 + r * w) ^ 3 ≤ (1 - 3 * (r * w)) * (1 + r * w) ^ 3 := by gcongr
      nlinarith [pow_pos rw₀ 2, pow_pos rw₀ 3, pow_pos rw₀ 4]
    linarith
  constructor
  · rw [rowDen]
    split_ifs
    · exact inv le_rfl (one_le_pow₀ L)
    · exact inv (one_le_pow₀ L) (pow_le_pow_right₀ L (by norm_num))
  · have : rowDen 1 i = 1 := by rw [rowDen]; split_ifs <;> norm_num
    rw [this, mul_one]
    exact inv (one_le_pow₀ L) le_rfl

/-- The numerators of the two assignments of a pair, for a table with the short length first. -/
theorem pair_values {l : List Term} (hl : parity l = true) (hM : 1 ≤ M) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) {v₁ v₂ : ℝ}
    (e₁ : v₁ = value l (1 - shrink (M * r) 1) (1 - shrink (M * 1) 1) (angleZ (M * r) (M * 1) 1)
      (angleRem (M * r) (M * 1) (outerCos r 1 (1 + r * w)) 1) (outerCos r 1 (1 + r * w)) r 1)
    (e₂ : v₂ = value l (1 - shrink (M * r) 1) (1 - shrink (M * (1 + r * w)) 1)
      (angleZ (M * r) (M * (1 + r * w)) 1) (angleRem (M * r) (M * (1 + r * w))
        (outerCos r (1 + r * w) 1) 1) (outerCos r (1 + r * w) 1) r (1 + r * w)) :
    ∃ β : ℝ, |v₁ - β| ≤ r * change l ∧ |v₂ + β| ≤ r * change l ∧ |β| ≤ baseNorm l ∧
      |v₁| ≤ norm l 1 2 ∧ |v₂| ≤ norm l 1 2 := by
  have M₀ : 0 < M := by linarith
  have s₁ := sides_shape hr hw
  have s₂ := s₁.swap_last
  obtain ⟨n₁, n₂⟩ := outerCos_near hr hw
  obtain ⟨r₀, r₁⟩ := hr
  obtain ⟨w₀, w₁⟩ := hw
  have rw₀ := mul_pos r₀ w₀
  have rw₁ : r * w ≤ r := mul_le_of_le_one_right r₀.le w₁.le
  have cos {a b c : ℝ} (h : Sides a b c) : |outerCos a b c| ≤ 1 :=
    ((sq_lt_one_iff_abs_lt_one _).mp h.cos_sq_lt).le
  have shr {Q : ℝ} (hQ : 0 < Q) : |1 - shrink Q 1| ≤ 1 :=
    (abs_le_one_of_mem (shrink_pos Q 1) (shrink_lt_one hQ one_pos)).2
  have hq : 0 < M * r := by positivity
  have h1 : 0 < M * 1 := by positivity
  have hL : 0 < M * (1 + r * w) := by positivity
  have zz {Q : ℝ} (hQ : 0 < Q) : |angleZ (M * r) Q 1| ≤ 1 :=
    (abs_le_one_of_mem (angleZ_pos hq hQ one_pos) (angleZ_lt_one hq hQ one_pos)).1
  have hτ : |w| ≤ 1 := (abs_le_one_of_mem w₀ w₁).1
  have hML : M ≤ M * (1 + r * w) := le_mul_of_one_le_right M₀.le (by linarith)
  have hML' : M * (1 + r * w) ≤ (1 + r) * M := by rw [mul_comm]; gcongr
  have MM : 0 < M * M := mul_pos M₀ M₀
  refine ⟨base l (1 - shrink (M * r) 1) (1 - shrink M 1) w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁]
    refine value_near_base hl (shr hq) (shr h1) (shr M₀) (zz h1)
      (abs_angleRem_le hq h1 one_pos s₁.cos_sq_lt) (cos s₁) hτ r₀.le r₁.le le_rfl (by linarith)
      (by rw [mul_one, sub_self, abs_zero]; positivity) n₁ ?_
    exact short_angleRem_le (h := M * 1) hq h1 s₁.cos_sq_lt (by linarith) r₀.le (Or.inr rfl)
      (le_of_eq (by ring))
  · rw [e₂, ← sub_neg_eq_add, ← base_neg hl]
    refine value_near_base hl (shr hq) (shr hL) (shr M₀) (zz hL)
      (abs_angleRem_le hq hL one_pos s₂.cos_sq_lt) (cos s₂) (by rwa [abs_neg]) r₀.le r₁.le
      (by linarith) (by linarith) ?_ n₂ ?_
    · rw [show 1 - shrink (M * (1 + r * w)) 1 - (1 - shrink M 1) =
        -(shrink (M * (1 + r * w)) 1 - shrink M 1) by ring, abs_neg]
      exact shrink_sub_le hM r₀.le r₁.le hML hML'
    · refine short_angleRem_le (h := M * (1 + r * w)) hq hL s₂.cos_sq_lt (by linarith) r₀.le
        (Or.inr rfl) ?_
      have : M * r * (M * (1 + r * w)) ≤ r * (M * (1 + r * w)) * (M * (1 + r * w)) := by
        calc _ = r * (M * (1 + r * w)) * M := by ring
          _ ≤ _ := by gcongr
      linarith
  · exact abs_base_le (shr hq) (shr M₀) hτ l
  · rw [e₁]
    exact abs_value_le (shr hq) (shr h1) (zz h1) (abs_angleRem_le hq h1 one_pos s₁.cos_sq_lt)
      (cos s₁) r₀.le (by simpa using r₁.le) zero_le_one (by norm_num) l
  · rw [e₂]
    exact abs_value_le (shr hq) (shr hL) (zz hL) (abs_angleRem_le hq hL one_pos s₂.cos_sq_lt)
      (cos s₂) r₀.le (by simpa using r₁.le) (by linarith) (by push_cast; linarith) l

/-- The pair with the short side first. -/
theorem pair_first (hM : 1 ≤ M) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (i : Fin 12) :
    |(rowDen (1 + r * w) i)⁻¹ * (rowValue M r 1 (1 + r * w) i * rowLoop M r 1 (1 + r * w) i) +
      ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹ *
        (rowValue M r (1 + r * w) 1 i * rowLoop M r (1 + r * w) 1 i)| ≤
      r * majorantTotal M (r * M) * pairSize (numerTable i) i := by
  have hq : 0 ≤ r * M := mul_nonneg hr.1.le (by linarith)
  have hqM : r * M ≤ M := mul_le_of_le_one_left (by linarith) hr.2.le
  have hε : 0 ≤ 3 * r := by linarith [hr.1]
  have hε₃ : 3 * r ≤ 3 := by linarith [hr.2]
  have s := slots_shape hr hw M
  obtain ⟨p₁, q₁⟩ := loopTotal_bounds s hε hε₃ hq hqM i
  obtain ⟨p₂, q₂⟩ := loopTotal_bounds s.swap_last hε hε₃ hq hqM i
  obtain ⟨β, h₁, h₂, hβ, n₁, n₂⟩ :=
    pair_values (parity_numerTable i).1 hM hr hw (v₁ := rowValue M r 1 (1 + r * w) i)
      (v₂ := rowValue M r (1 + r * w) 1 i) rfl rfl
  obtain ⟨⟨l₁, l₁'⟩, l₂, l₂'⟩ := denominator_factors hr hw i
  exact pair_scalar hr.1.le (Nat.cast_nonneg _) h₁ h₂ hβ n₁ n₂ p₁ p₂ q₁ q₂ l₁ l₁' l₂ l₂'

/-- The pair with the short side second. -/
theorem pair_second (hM : 1 ≤ M) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (i : Fin 12) :
    |(rowDen (1 + r * w) i)⁻¹ * (rowValue M 1 r (1 + r * w) i * rowLoop M 1 r (1 + r * w) i) +
      ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹ *
        (rowValue M (1 + r * w) r 1 i * rowLoop M (1 + r * w) r 1 i)| ≤
      r * majorantTotal M (r * M) * pairSize (mirror (numerTable i)) i := by
  have hq : 0 ≤ r * M := mul_nonneg hr.1.le (by linarith)
  have hqM : r * M ≤ M := mul_le_of_le_one_left (by linarith) hr.2.le
  have hε : 0 ≤ 3 * r := by linarith [hr.1]
  have hε₃ : 3 * r ≤ 3 := by linarith [hr.2]
  have s := slots_shape hr hw M
  obtain ⟨p₁, q₁⟩ := loopTotal_bounds s.swap_first hε hε₃ hq hqM i
  obtain ⟨p₂, q₂⟩ := loopTotal_bounds s.swap_last.swap_first hε hε₃ hq hqM i
  have mir {b c : ℝ} : rowValue M b r c i = value (mirror (numerTable i)) (1 - shrink (M * r) 1)
      (1 - shrink (M * b) 1) (angleZ (M * r) (M * b) 1)
        (angleRem (M * r) (M * b) (outerCos r b c) 1) (outerCos r b c) r b := by
    have e₁ : angleZ (M * r) (M * b) 1 = angleZ (M * b) (M * r) 1 := by
      rw [angleZ, angleZ]; ring
    have e₂ (t : ℝ) : angleRem (M * r) (M * b) t 1 = angleRem (M * b) (M * r) t 1 := by
      rw [angleRem, angleRem, angleTerm, angleTerm, e₁, mul_comm (M * r) (M * b),
        mul_comm (shrink (M * r) 1)]
    rw [value_mirror, e₁, e₂, outerCos_comm r b c, rowValue]
  obtain ⟨β, h₁, h₂, hβ, n₁, n₂⟩ :=
    pair_values (parity_numerTable i).2 hM hr hw (v₁ := rowValue M 1 r (1 + r * w) i)
      (v₂ := rowValue M (1 + r * w) r 1 i) mir mir
  obtain ⟨⟨l₁, l₁'⟩, l₂, l₂'⟩ := denominator_factors hr hw i
  exact pair_scalar hr.1.le (Nat.cast_nonneg _) h₁ h₂ hβ n₁ n₂ p₁ p₂ q₁ q₂ l₁ l₁' l₂ l₂'

/-! ### All assignments -/

/-- A row of the sum over the six assignments, times `r³ M⁶`. -/
noncomputable def rowSum (M r w : ℝ) (i : Fin 12) : ℝ :=
  ((rowDen (1 + r * w) i)⁻¹ * (rowValue M r 1 (1 + r * w) i * rowLoop M r 1 (1 + r * w) i) +
    ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹ *
      (rowValue M r (1 + r * w) 1 i * rowLoop M r (1 + r * w) 1 i)) +
  ((rowDen (1 + r * w) i)⁻¹ * (rowValue M 1 r (1 + r * w) i * rowLoop M 1 r (1 + r * w) i) +
    ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹ *
      (rowValue M (1 + r * w) r 1 i * rowLoop M (1 + r * w) r 1 i)) +
  r ^ 3 * ((1 + r * w) ^ 3 * rowDen r i)⁻¹ *
    (rowValue M 1 (1 + r * w) r i * rowLoop M 1 (1 + r * w) r i +
      rowValue M (1 + r * w) 1 r i * rowLoop M (1 + r * w) 1 r i)

theorem sixSum_eq_rowSum (x : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    r ^ 3 * Real.exp x ^ 6 * sixSum (sideLen x r w) = ∑ i, rowSum (Real.exp x) r w i := by
  have M₀ := Real.exp_pos x
  have s := sides_shape hr hw
  have r₀ := hr.1
  have L₀ : 0 < 1 + r * w := s.pos₃
  rw [sixSum_eq]
  change _ * _ * ((orderTerm (Real.exp x * r) (Real.exp x * 1) (Real.exp x * (1 + r * w)) +
    orderTerm (Real.exp x * r) (Real.exp x * (1 + r * w)) (Real.exp x * 1)) +
    (orderTerm (Real.exp x * 1) (Real.exp x * r) (Real.exp x * (1 + r * w)) +
      orderTerm (Real.exp x * (1 + r * w)) (Real.exp x * r) (Real.exp x * 1)) +
    (orderTerm (Real.exp x * 1) (Real.exp x * (1 + r * w)) (Real.exp x * r) +
      orderTerm (Real.exp x * (1 + r * w)) (Real.exp x * 1) (Real.exp x * r))) = _
  rw [orderTerm_eq s M₀, orderTerm_eq s.swap_last M₀, orderTerm_eq s.swap_first M₀,
    orderTerm_eq s.swap_last.swap_first M₀, orderTerm_eq s.swap_first.swap_last M₀,
    orderTerm_eq s.swap_first.swap_last.swap_first M₀]
  generalize Real.exp x = M at *
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have d {c : ℝ} (hc : 0 < c) : rowDen c i ≠ 0 := by
    rw [rowDen]; split_ifs <;> positivity
  have d₁ := d r₀
  have d₂ := d one_pos
  have d₃ := d L₀
  rw [rowSum]
  field_simp

/-- The factor of the two assignments with the short side third. -/
theorem third_factor (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (i : Fin 12) :
    0 ≤ r ^ 3 * ((1 + r * w) ^ 3 * rowDen r i)⁻¹ ∧
      r ^ 3 * ((1 + r * w) ^ 3 * rowDen r i)⁻¹ ≤ r := by
  obtain ⟨r₀, r₁⟩ := hr
  have L : 1 ≤ (1 + r * w) ^ 3 := one_le_pow₀ (by linarith [mul_pos r₀ hw.1])
  have h : 0 < rowDen r i ∧ r ^ 2 ≤ rowDen r i := by
    rw [rowDen]
    split_ifs
    · exact ⟨one_pos, pow_le_one₀ r₀.le r₁.le⟩
    · exact ⟨by positivity, le_rfl⟩
  have pos : 0 < (1 + r * w) ^ 3 * rowDen r i := mul_pos (by linarith) h.1
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ pos]
  calc r ^ 3 = r * (1 * r ^ 2) := by ring
    _ ≤ _ := by gcongr; exact h.2

/-- The loop functions with the short side third. -/
theorem third_loops (hM : 0 < M) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (i : Fin 12) :
    |rowLoop M 1 (1 + r * w) r i| ≤ loopSize i * majorantTotal M (r * M) ∧
      |rowLoop M (1 + r * w) 1 r i| ≤ loopSize i * majorantTotal M (r * M) := by
  have hq : 0 ≤ r * M := mul_nonneg hr.1.le hM.le
  have hqM : r * M ≤ M := mul_le_of_le_one_left hM.le hr.2.le
  have hε : 0 ≤ 3 * r := by linarith [hr.1]
  have hε₃ : 3 * r ≤ 3 := by linarith [hr.2]
  have s := slots_shape hr hw M
  exact ⟨(loopTotal_bounds s.swap_first.swap_last hε hε₃ hq hqM i).1,
    (loopTotal_bounds s.swap_first.swap_last.swap_first hε hε₃ hq hqM i).1⟩

/-- The variables of one assignment are in the unit interval. -/
theorem abs_rowValue_le {a b c : ℝ} (h : Sides a b c) (hM : 0 < M) {α β : ℕ} (ha : a ≤ α)
    (hb : b ≤ β) (i : Fin 12) : |rowValue M a b c i| ≤ norm (numerTable i) α β := by
  have h' := h.scale hM
  have shr {Q : ℝ} (hQ : 0 < Q) : |1 - shrink Q 1| ≤ 1 :=
    (abs_le_one_of_mem (shrink_pos Q 1) (shrink_lt_one hQ one_pos)).2
  exact abs_value_le (shr h'.pos₁) (shr h'.pos₂) (abs_le_one_of_mem
    (angleZ_pos h'.pos₁ h'.pos₂ one_pos) (angleZ_lt_one h'.pos₁ h'.pos₂ one_pos)).1
    (abs_angleRem_le h'.pos₁ h'.pos₂ one_pos h.cos_sq_lt)
    ((sq_lt_one_iff_abs_lt_one _).mp h.cos_sq_lt).le h.pos₁.le ha h.pos₂.le hb _

/-- The bound of all pairs. -/
noncomputable def pairTotal : ℝ := ∑ i, (pairSize (numerTable i) i +
  pairSize (mirror (numerTable i)) i +
    (norm (numerTable i) 1 2 + norm (numerTable i) 2 1) * loopSize i)

/-- **The sum over the six assignments for `M ≥ 1`, with the gain of one power of `r`.** -/
theorem sixSum_pair_le {x : ℝ} (hx : 0 ≤ x) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)| ≤
      r * majorantTotal (Real.exp x) (r * Real.exp x) * pairTotal := by
  have hM : 1 ≤ Real.exp x := Real.one_le_exp hx
  have M₀ := Real.exp_pos x
  have r₀ := hr.1
  rw [← abs_of_nonneg (by positivity : 0 ≤ r ^ 3 * Real.exp x ^ 6), ← abs_mul,
    sixSum_eq_rowSum x hr hw, pairTotal, Finset.mul_sum]
  generalize Real.exp x = M at *
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have K₀ := majorantTotal_nonneg M (r * M)
  have c₀ := loopSize_nonneg i
  have s := sides_shape hr hw
  have rw₀ := mul_pos r₀ hw.1
  have rw₁ : r * w ≤ 1 := (mul_le_of_le_one_right r₀.le hw.2.le).trans hr.2.le
  obtain ⟨f₀, f₁⟩ := third_factor hr hw i
  obtain ⟨p₁, p₂⟩ := third_loops M₀ hr hw i
  have v₁ := abs_rowValue_le s.swap_first.swap_last M₀ (α := 1) (β := 2) (by simp)
    (by push_cast; linarith) i
  have v₂ := abs_rowValue_le s.swap_first.swap_last.swap_first M₀ (α := 2) (β := 1)
    (by push_cast; linarith) (by simp) i
  have t : |r ^ 3 * ((1 + r * w) ^ 3 * rowDen r i)⁻¹ *
      (rowValue M 1 (1 + r * w) r i * rowLoop M 1 (1 + r * w) r i +
        rowValue M (1 + r * w) 1 r i * rowLoop M (1 + r * w) 1 r i)| ≤
      r * (norm (numerTable i) 1 2 * (loopSize i * majorantTotal M (r * M)) +
        norm (numerTable i) 2 1 * (loopSize i * majorantTotal M (r * M))) := by
    rw [abs_mul, abs_of_nonneg f₀]
    refine mul_le_mul f₁ ((abs_add_le _ _).trans ?_) (abs_nonneg _) r₀.le
    rw [abs_mul, abs_mul]
    gcongr
  rw [rowSum]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (pair_first hM hr hw i) (pair_second hM hr hw i))) t).trans (le_of_eq ?_))
  ring

/-- **The sum over the six assignments without pairing**, from bounds of the numerators. -/
theorem sixSum_plain_le {x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    {V : Fin 12 → ℝ} (hV : ∀ {a b c : ℝ}, Sides a b c →
      (a ≤ 1 ∧ b ≤ 2 ∨ a ≤ 2 ∧ b ≤ 1) → ∀ i, |rowValue (Real.exp x) a b c i| ≤ V i) :
    r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)| ≤
      majorantTotal (Real.exp x) (r * Real.exp x) * ∑ i, 6 * V i * loopSize i := by
  have M₀ := Real.exp_pos x
  have r₀ := hr.1
  rw [← abs_of_nonneg (by positivity : 0 ≤ r ^ 3 * Real.exp x ^ 6), ← abs_mul,
    sixSum_eq_rowSum x hr hw, Finset.mul_sum]
  generalize Real.exp x = M at *
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have K₀ := majorantTotal_nonneg M (r * M)
  have c₀ := loopSize_nonneg i
  have s := sides_shape hr hw
  have rw₀ := mul_pos r₀ hw.1
  have rw₁ : r * w ≤ 1 := (mul_le_of_le_one_right r₀.le hw.2.le).trans hr.2.le
  have V₀ : 0 ≤ V i := (abs_nonneg _).trans (hV s (Or.inl ⟨hr.2.le, by norm_num⟩) i)
  have hq : 0 ≤ r * M := mul_nonneg r₀.le M₀.le
  have hqM : r * M ≤ M := mul_le_of_le_one_left M₀.le hr.2.le
  have hε : 0 ≤ 3 * r := by linarith
  have hε₃ : 3 * r ≤ 3 := by linarith [hr.2]
  have z := slots_shape hr hw M
  obtain ⟨⟨l₁, -⟩, l₂, -⟩ := denominator_factors hr hw i
  obtain ⟨f₀, f₁⟩ := third_factor hr hw i
  have g₀ {c : ℝ} (hc : 0 < c) : 0 ≤ rowDen c i := by rw [rowDen]; split_ifs <;> positivity
  have g₁ := g₀ s.pos₃
  have g₂ := g₀ one_pos
  have L₀ := s.pos₃
  have term {μ a b c : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 1) (h : Sides a b c)
      (hab : a ≤ 1 ∧ b ≤ 2 ∨ a ≤ 2 ∧ b ≤ 1)
      (hp : |rowLoop M a b c i| ≤ loopSize i * majorantTotal M (r * M)) :
      |μ * (rowValue M a b c i * rowLoop M a b c i)| ≤
        V i * (loopSize i * majorantTotal M (r * M)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hμ₀]
    calc _ ≤ 1 * (V i * (loopSize i * majorantTotal M (r * M))) := by
          gcongr
          exact hV h hab i
      _ = _ := one_mul _
  have b {a b c a' b' c' : ℝ} (h : Slots M (r * M) (3 * r) a b c a' b' c') :=
    (loopTotal_bounds h hε hε₃ hq hqM i).1
  have t₁ := term (inv_nonneg.mpr g₁) (by linarith) s (Or.inl ⟨hr.2.le, by norm_num⟩) (b z)
  have t₂ := term (μ := ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹)
    (inv_nonneg.mpr (by positivity)) (by linarith)
    s.swap_last (Or.inl ⟨hr.2.le, by linarith⟩) (b z.swap_last)
  have t₃ := term (inv_nonneg.mpr g₁) (by linarith) s.swap_first
    (Or.inr ⟨by norm_num, hr.2.le⟩) (b z.swap_first)
  have t₄ := term (μ := ((1 + r * w) ^ 3 * rowDen 1 i)⁻¹)
    (inv_nonneg.mpr (by positivity)) (by linarith)
    s.swap_last.swap_first (Or.inr ⟨by linarith, hr.2.le⟩) (b z.swap_last.swap_first)
  have t₅ := term f₀ (f₁.trans hr.2.le) s.swap_first.swap_last
    (Or.inl ⟨le_rfl, by linarith⟩) (b z.swap_first.swap_last)
  have t₆ := term f₀ (f₁.trans hr.2.le) s.swap_first.swap_last.swap_first
    (Or.inr ⟨by linarith, le_rfl⟩) (b z.swap_first.swap_last.swap_first)
  rw [rowSum, mul_add (r ^ 3 * _)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t₁ t₂))
      ((abs_add_le _ _).trans (add_le_add t₃ t₄))))
        ((abs_add_le _ _).trans (add_le_add t₅ t₆))).trans (le_of_eq ?_))
  ring

end QED.FourLoop.SetFourA.Num.Tail

end
