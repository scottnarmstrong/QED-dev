/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Chart
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The charts cover all Schwinger parameters

`exists_chart`: each point of the positive orthant lies in a chart at a point of the cube, and the
logarithms of the ratios are bounded below by those of the parameters. The chart comes from the
order of the four parameters: the photons below `1` in nested groups from the shortest on, those
above `1` in nested groups from the longest on.
-/

@[expose] public section

open QED.DimReg.DilVal Set

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The chart of four half logarithms `a` in increasing order, with the order `σ` of the photons:
the groups of the hard ratios begin at the shortest photon, those of the soft ratios at the
longest. -/
def ratioChart (a : Times) (ha : Monotone a) (σ : Equiv.Perm Photon) : Chart where
  hard := Finset.univ.filter (fun i => a i ≤ 0)
  group i := Finset.univ.filter (fun j =>
    if a i ≤ 0 then σ.symm j ≤ i else i ≤ σ.symm j)
  nonempty i := by
    refine ⟨σ i, ?_⟩
    simp
  nested i j hij := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    by_cases hi : a i ≤ 0
    · have hj := hij.mp hi
      simp only [ite_eq_left hi, ite_eq_left hj, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact (le_total i j).imp (fun h _ hl => hl.trans h) (fun h _ hl => hl.trans h)
    · have hj : ¬ a j ≤ 0 := mt hij.mpr hi
      simp only [ite_eq_right hi, ite_eq_right hj, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact (le_total j i).imp (fun h _ hl => h.trans hl) (fun h _ hl => h.trans hl)
  disjoint := by
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left hi] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right hj] at hl'
    exact hj ((ha (le_trans hl' hl)).trans hi)

/-- The gap from each half logarithm to the next one, for the part below zero. -/
def leftGap (a : Times) : Times :=
  ![min (a 1) 0 - min (a 0) 0, min (a 2) 0 - min (a 1) 0,
    min (a 3) 0 - min (a 2) 0, -min (a 3) 0]

/-- The gap from each half logarithm to the previous one, for the part above zero. -/
def rightGap (a : Times) : Times :=
  ![max (a 0) 0, max (a 1) 0 - max (a 0) 0,
    max (a 2) 0 - max (a 1) 0, max (a 3) 0 - max (a 2) 0]

/-- The gaps are nonnegative; the left gaps vanish above zero and the right gaps below zero. -/
theorem ratio_gap_properties (a : Times) (ha : Monotone a) (i : Photon) :
    0 ≤ leftGap a i ∧ 0 ≤ rightGap a i ∧
    (0 < a i → leftGap a i = 0) ∧ (a i ≤ 0 → rightGap a i = 0) := by
  have h01 : a 0 ≤ a 1 := ha (by decide)
  have h12 : a 1 ≤ a 2 := ha (by decide)
  have h23 : a 2 ≤ a 3 := ha (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact sub_nonneg.mpr (min_le_min h01 le_rfl)
    · exact sub_nonneg.mpr (min_le_min h12 le_rfl)
    · exact sub_nonneg.mpr (min_le_min h23 le_rfl)
    · exact neg_nonneg.mpr (min_le_right ..)
  · fin_cases i
    · exact le_max_right ..
    · exact sub_nonneg.mpr (max_le_max h01 le_rfl)
    · exact sub_nonneg.mpr (max_le_max h12 le_rfl)
    · exact sub_nonneg.mpr (max_le_max h23 le_rfl)
  · fin_cases i <;> intro h <;> norm_num [leftGap] at h ⊢
    · rw [min_eq_right h.le, min_eq_right (h.le.trans h01), sub_self]
    · rw [min_eq_right h.le, min_eq_right (h.le.trans h12), sub_self]
    · rw [min_eq_right h.le, min_eq_right (h.le.trans h23), sub_self]
    · exact h.le
  · fin_cases i <;> intro h <;> norm_num [rightGap] at h ⊢
    · exact h
    · rw [max_eq_right h, max_eq_right (h01.trans h), sub_self]
    · rw [max_eq_right h, max_eq_right (h12.trans h), sub_self]
    · rw [max_eq_right h, max_eq_right (h23.trans h), sub_self]

/-- Each half logarithm is a sum of right gaps minus a sum of left gaps. -/
theorem ratio_gap_sum (a : Times) (j : Photon) :
    (∑ i : Photon, ((if i ≤ j then rightGap a i else 0) -
        (if j ≤ i then leftGap a i else 0))) = a j := by
  have h (i : Photon) := min_add_max (a i) (0 : ℝ)
  fin_cases j <;> norm_num [Fin.sum_univ_four, leftGap, rightGap] <;>
    linarith [h 0, h 1, h 2, h 3]

/-- **The ratios of the chart** are the exponentials of the negative gaps: they give back the photon
parameters `exp (2 * a)`. -/
theorem ratio_reconstruction (a : Times) (ha : Monotone a) (σ : Equiv.Perm Photon)
    (j : Photon) :
    (ratioChart a ha σ).times
      (fun i => Real.exp (-(if a i ≤ 0 then leftGap a i else rightGap a i))) j =
        Real.exp (2 * a (σ.symm j)) := by
  classical
  let x (i : Photon) := (if i ≤ σ.symm j then rightGap a i else 0) -
        (if σ.symm j ≤ i then leftGap a i else 0)
  have hf (i : Photon) :
      (if j ∈ (ratioChart a ha σ).group i then
        if i ∈ (ratioChart a ha σ).hard then
          Real.exp (-(if a i ≤ 0 then leftGap a i else rightGap a i))
        else (Real.exp (-(if a i ≤ 0 then leftGap a i else rightGap a i)))⁻¹
      else 1) = Real.exp (x i) := by
    by_cases hi : a i ≤ 0
    · simp only [ratioChart, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left hi]
      simp only [x, (ratio_gap_properties a ha i).2.2.2 hi, ite_self, zero_sub]
      split_ifs <;> simp
    · simp only [ratioChart, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right hi]
      simp only [x, (ratio_gap_properties a ha i).2.2.1 (lt_of_not_ge hi), ite_self, sub_zero]
      split_ifs <;> simp [Real.exp_neg]
  simp only [Chart.times, hf]
  rw [← Real.exp_sum, ratio_gap_sum, pow_two, ← Real.exp_add, two_mul]

/-- Each selected logarithmic gap contributes at most once to a given length. -/
private theorem ratio_log_bound (a : Times) (ha : Monotone a) (j : Photon) :
    |a j| ≤ ∑ i : Photon, (if a i ≤ 0 then leftGap a i else rightGap a i) := by
  rw [← ratio_gap_sum a j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have ⟨hl, hr, hls, hrs⟩ := ratio_gap_properties a ha i
  by_cases hi : a i ≤ 0
  · simp only [ite_eq_left hi, hrs hi, ite_self, zero_sub, abs_neg]
    split_ifs <;> simp [hl, abs_of_nonneg hl]
  · simp only [ite_eq_right hi, hls (lt_of_not_ge hi), ite_self, sub_zero]
    split_ifs <;> simp [hr, abs_of_nonneg hr]

/-- Sorting the logarithms of the four lengths gives the required chart and bound. -/
theorem exists_chart {t : Times} (ht : t ∈ orth Photon) :
    ∃ C : Chart, ∃ r ∈ positiveCube, C.times r = t ∧
      (∑ i, |Real.log (t i)|) ≤ 8 * ∑ i, -Real.log (r i) := by
  have ht' := mem_orth.mp ht
  let b : Times := fun j => Real.log (t j) / 2
  let σ := Tuple.sort b
  let a : Times := b ∘ σ
  have ha : Monotone a := Tuple.monotone_sort b
  let d (i : Photon) := if a i ≤ 0 then leftGap a i else rightGap a i
  let r (i : Photon) := Real.exp (-d i)
  have hd (i : Photon) : 0 ≤ d i := by
    dsimp [d]
    split_ifs
    · exact (ratio_gap_properties a ha i).1
    · exact (ratio_gap_properties a ha i).2.1
  refine ⟨ratioChart a ha σ, r, ⟨⟨fun i => (Real.exp_pos _).le, fun i =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hd i))⟩, mem_orth.mpr fun i =>
      Real.exp_pos _⟩, ?_, ?_⟩
  · funext j
    rw [ratio_reconstruction]
    have he : 2 * a (σ.symm j) = Real.log (t j) := by
      simp [a, b]; ring
    rw [he, Real.exp_log (ht' j)]
  · have h (j : Photon) : |Real.log (t j)| ≤ 2 * ∑ i, d i := by
      have h := ratio_log_bound a ha (σ.symm j)
      have he : Real.log (t j) = 2 * a (σ.symm j) := by simp [a, b]; ring
      simpa [he, abs_mul] using mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) by norm_num)
    calc
      (∑ j, |Real.log (t j)|) ≤ ∑ _j : Photon, 2 * ∑ i, d i :=
        Finset.sum_le_sum fun j _ => h j
      _ = 8 * ∑ i, -Real.log (r i) := by
        simp [r, Fin.sum_univ_four]
        ring

end

end QED.FourLoop.ProperTime

end
