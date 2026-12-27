/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
public import QED.FourLoop.SetFourA.Num.TailElectron
public import QED.FourLoop.SetFourA.Num.TailLoop
public import QED.FourLoop.SetFourA.Num.TailPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One assignment of the lengths, in units of the middle length

* `orderTerm_eq`: for the lengths `M a`, `M b`, `M c` the term `orderTerm` is
  `M ^ (-6) (a b) ^ (-3)` times a sum over the twelve rows of `rowValue * rowLoop / rowDen`.
* `loopTotal_bounds`: the integrated loop functions and their change.
* `sixSum_eq`: the sum over the six assignments, written out.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Tail

/-! ### The angle -/

/-- Three sides of a proper triangle. -/
structure Sides (a b c : ℝ) : Prop where
  pos₁ : 0 < a
  pos₂ : 0 < b
  pos₃ : 0 < c
  lt₁ : a < b + c
  lt₂ : b < a + c
  lt₃ : c < a + b

variable {a b c M : ℝ}

theorem outerCos_scale (hM : 0 < M) (a b c : ℝ) :
    outerCos (M * a) (M * b) (M * c) = outerCos a b c := by
  rw [outerCos, outerCos, show (M * c) ^ 2 - (M * a) ^ 2 - (M * b) ^ 2 =
    M ^ 2 * (c ^ 2 - a ^ 2 - b ^ 2) by ring,
    show 2 * (M * a) * (M * b) = M ^ 2 * (2 * a * b) by ring, mul_div_mul_left _ _ (by positivity)]

theorem Sides.third (h : Sides a b c) : a ^ 2 + 2 * a * b * outerCos a b c + b ^ 2 = c ^ 2 := by
  have := h.pos₁
  have := h.pos₂
  rw [outerCos]; field_simp; ring

theorem Sides.cos_sq_lt (h : Sides a b c) : outerCos a b c ^ 2 < 1 := by
  have ab : 0 < 2 * a * b := by have := h.pos₁; have := h.pos₂; positivity
  have e := h.third
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  constructor
  · have : (a - b) ^ 2 < c ^ 2 := by
      rw [sq_lt_sq, abs_of_pos h.pos₃, abs_lt]
      constructor <;> linarith [h.lt₁, h.lt₂]
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hn) ab.le]
  · have : c ^ 2 < (a + b) ^ 2 := pow_lt_pow_left₀ h.lt₃ h.pos₃.le two_ne_zero
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hn) ab.le]

theorem Sides.scale (h : Sides a b c) (hM : 0 < M) : Sides (M * a) (M * b) (M * c) where
  pos₁ := mul_pos hM h.pos₁
  pos₂ := mul_pos hM h.pos₂
  pos₃ := mul_pos hM h.pos₃
  lt₁ := by rw [← mul_add]; exact mul_lt_mul_of_pos_left h.lt₁ hM
  lt₂ := by rw [← mul_add]; exact mul_lt_mul_of_pos_left h.lt₂ hM
  lt₃ := by rw [← mul_add]; exact mul_lt_mul_of_pos_left h.lt₃ hM

/-! ### Homogeneity -/

/-- The degree of the numerator in the two lengths. -/
def degree (i : Fin 12) : ℕ := if (i : ℕ) < 4 ∨ (i : ℕ) = 8 then 2 else 4

/-- All terms have the degree `n`. -/
def homogeneous (n : ℕ) : List Term → Bool
  | [] => true
  | (_, _, _, _, _, _, d, e) :: l => d + e == n && homogeneous n l

theorem homogeneous_numerTable (i : Fin 12) : homogeneous (degree i) (numerTable i) = true := by
  fin_cases i <;> decide +kernel

theorem value_scale {n : ℕ} {l : List Term} (hl : homogeneous n l = true)
    (u v z w t x y M : ℝ) : value l u v z w t (M * x) (M * y) = M ^ n * value l u v z w t x y := by
  induction l with
  | nil => simp [value]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [homogeneous, Bool.and_eq_true, beq_iff_eq] at hl
    rw [value, value, ih hl.2, ← hl.1]; ring

/-! ### One row -/

/-- The numerator in units of the middle length. -/
noncomputable def rowValue (M a b c : ℝ) (i : Fin 12) : ℝ :=
  value (numerTable i) (1 - shrink (M * a) 1) (1 - shrink (M * b) 1) (angleZ (M * a) (M * b) 1)
    (angleRem (M * a) (M * b) (outerCos a b c) 1) (outerCos a b c) a b

/-- The integrated loop function at three squares, the last eight in units of the middle length. -/
noncomputable def loopTotal (U s₁ s₂ s₃ : ℝ) (i : Fin 12) : ℝ :=
  ∫ p in feynTri, loopScale U i * loopInt s₁ s₂ s₃ p.1 p.2 i

/-- The loop function of a row. -/
noncomputable def rowLoop (M a b c : ℝ) (i : Fin 12) : ℝ :=
  loopTotal M ((M * a) ^ 2) ((M * b) ^ 2) ((M * c) ^ 2) i

/-- The denominator of a row. -/
def rowDen (c : ℝ) (i : Fin 12) : ℝ := if (i : ℕ) = 8 then 1 else c ^ 2

theorem denom_eq (Q₁ Q₂ t : ℝ) (i : Fin 12) :
    denom Q₁ Q₂ t i = if (i : ℕ) = 8 then 1 else Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := by
  fin_cases i <;> rfl

/-- **One assignment of the lengths.** -/
theorem orderTerm_eq (h : Sides a b c) (hM : 0 < M) : orderTerm (M * a) (M * b) (M * c) =
    (M ^ 6)⁻¹ * ((a * b) ^ 3)⁻¹ * ∑ i, rowValue M a b c i * rowLoop M a b c i / rowDen c i := by
  have h' := h.scale hM
  have ht := h.cos_sq_lt
  have ht' : -1 < outerCos a b c := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp ht)).1
  have third : (M * a) ^ 2 + 2 * (M * a) * (M * b) * outerCos a b c + (M * b) ^ 2 =
      (M * c) ^ 2 := by linear_combination M ^ 2 * h.third
  rw [orderTerm, outerCos_scale hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := kernel_eq_numer h'.pos₁ h'.pos₂ one_pos ht i
  rw [numer_eq_value, value_scale (homogeneous_numerTable i), denom_eq, third, one_pow,
    one_mul] at k
  have l : loopFun (M * a) (M * b) (outerCos a b c) i =
      ∫ p in feynTri, loopInt ((M * a) ^ 2) ((M * b) ^ 2) ((M * c) ^ 2) p.1 p.2 i := by
    rw [loopFun_eq h'.pos₁ h'.pos₂ ht', thirdSq, third]
  have l' : rowLoop M a b c i = loopScale M i * loopFun (M * a) (M * b) (outerCos a b c) i := by
    rw [l, rowLoop, loopTotal, integral_const_mul]
  rw [l']
  change _ = _ * (value _ _ _ _ _ _ _ _ * _ / _)
  generalize value (numerTable i) (1 - shrink (M * a) 1) (1 - shrink (M * b) 1)
    (angleZ (M * a) (M * b) 1) (angleRem (M * a) (M * b) (outerCos a b c) 1) (outerCos a b c)
      a b = v at k ⊢
  generalize loopFun (M * a) (M * b) (outerCos a b c) i = f
  have a₀ := h.pos₁.ne'
  have b₀ := h.pos₂.ne'
  have c₀ := h.pos₃.ne'
  have k' : kernel (M * a) (M * b) (outerCos a b c) 1 i =
      M ^ degree i * v / (if (i : ℕ) = 8 then 1 else (M * c) ^ 2) /
        ((M * a) ^ 3 * (M * b) ^ 3) := by
    rw [← k]; field_simp
  rw [k']
  rcases eq_or_ne (i : ℕ) 8 with e | e
  · simp only [degree, rowDen, loopScale, e]
    norm_num
    field_simp
  · rcases lt_or_ge (i : ℕ) 4 with e' | e'
    · simp only [degree, rowDen, loopScale, e, e', true_or, ite_true, ite_false]
      field_simp
    · simp only [degree, rowDen, loopScale, e, not_lt.mpr e', or_self, ite_false]
      field_simp

/-! ### The integrated loop functions -/

/-- The integral of the majorant. -/
noncomputable def majorantTotal (U q : ℝ) : ℝ := ∫ p in feynTri, majorant U q p

theorem integrableOn_majorant (U q : ℝ) : IntegrableOn (majorant U q) feynTri :=
  integrable_finsetSum _ fun k _ => integrableOn_shortForm U q k

theorem majorantTotal_eq (U q : ℝ) :
    majorantTotal U q = ∑ k, ∫ p in feynTri, (shortForm U q p k ^ 2)⁻¹ :=
  integral_finsetSum _ fun k _ => integrableOn_shortForm U q k

theorem majorantTotal_nonneg (U q : ℝ) : 0 ≤ majorantTotal U q :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)

theorem majorantTotal_le {U q : ℝ} (hU : 0 < U) (hq : 0 ≤ q) (hqU : q ≤ U) :
    majorantTotal U q ≤ 192 * (1 + max 0 (Real.log U)) / (U ^ 2 * (1 + q ^ 2)) := by
  rw [majorantTotal_eq]
  refine (Finset.sum_le_sum fun k _ => integral_shortForm_le hU hq hqU k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem majorantTotal_le_area (U q : ℝ) : majorantTotal U q ≤ 3 / 2 := by
  rw [majorantTotal_eq]
  refine (Finset.sum_le_sum fun k _ => integral_shortForm_le_half U q k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem Slots.nonneg {U q ε a b c a' b' c' : ℝ} (h : Slots U q ε a b c a' b' c') :
    0 ≤ a' ∧ 0 ≤ b' ∧ 0 ≤ c' := by
  have l {b b' : ℝ} (h : Long U ε b b') : 0 ≤ b' := (sq_nonneg U).trans h.2.1
  have s {b b' : ℝ} (h : Short q b b') : 0 ≤ b' := by rw [h.2]; exact sq_nonneg q
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact ⟨s h₁, l h₂, l h₃⟩
  · exact ⟨l h₂, s h₁, l h₃⟩
  · exact ⟨l h₂, l h₃, s h₁⟩

/-- **The integrated loop functions and their change.** -/
theorem loopTotal_bounds {U q ε a b c a' b' c' : ℝ} (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε)
    (hε₃ : ε ≤ 3) (hq : 0 ≤ q) (hqU : q ≤ U) (i : Fin 12) :
    |loopTotal U a' b' c' i| ≤ loopSize i * majorantTotal U q ∧
      |loopTotal U a' b' c' i - loopTotal U a b c i| ≤ ε * loopChange i * majorantTotal U q := by
  obtain ⟨n₁, n₂, n₃⟩ := h.nonneg
  obtain ⟨m₁, m₂, m₃⟩ := (h.start hε).nonneg
  have i₁ := (integrableOn_loopInt_of_nonneg n₁ n₂ n₃ i).const_mul (loopScale U i)
  have i₂ := (integrableOn_loopInt_of_nonneg m₁ m₂ m₃ i).const_mul (loopScale U i)
  constructor
  · rw [majorantTotal, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun p : ℝ × ℝ =>
        loopScale U i * loopInt a' b' c' p.1 p.2 i)
      ((integrableOn_majorant U q).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp =>
        (loopInt_bounds h hε hε₃ hq hqU hp i).1)
  · rw [majorantTotal, ← integral_const_mul, loopTotal, loopTotal, ← integral_sub i₁ i₂]
    exact norm_integral_le_of_norm_le (f := fun p : ℝ × ℝ =>
        loopScale U i * loopInt a' b' c' p.1 p.2 i - loopScale U i * loopInt a b c p.1 p.2 i)
      ((integrableOn_majorant U q).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp =>
        (loopInt_bounds h hε hε₃ hq hqU hp i).2)

/-! ### The six assignments -/

theorem sixSum_eq (Q : Fin 3 → ℝ) : sixSum Q =
    (orderTerm (Q 0) (Q 1) (Q 2) + orderTerm (Q 0) (Q 2) (Q 1)) +
      (orderTerm (Q 1) (Q 0) (Q 2) + orderTerm (Q 2) (Q 0) (Q 1)) +
        (orderTerm (Q 1) (Q 2) (Q 0) + orderTerm (Q 2) (Q 1) (Q 0)) := by
  have e : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, (finRotate 3).symm, finRotate 3, Equiv.swap 0 2} := by
    decide
  have v (σ : Equiv.Perm (Fin 3)) (i j k : Fin 3) (h : σ 0 = i ∧ σ 1 = j ∧ σ 2 = k) :
      orderTerm (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) = orderTerm (Q i) (Q j) (Q k) := by
    rw [h.1, h.2.1, h.2.2]
  rw [sixSum, e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, v 1 0 1 2 (by decide), v (Equiv.swap 1 2) 0 2 1 (by decide),
    v (Equiv.swap 0 1) 1 0 2 (by decide), v (finRotate 3).symm 2 0 1 (by decide),
    v (finRotate 3) 1 2 0 (by decide), v (Equiv.swap 0 2) 2 1 0 (by decide)]
  ring

end QED.FourLoop.SetFourA.Num.Tail

end
