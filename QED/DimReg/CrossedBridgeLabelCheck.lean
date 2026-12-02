/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopSEVal
public import QED.DimReg.CrossedBridgeFamily
import Mathlib.Tactic.Ring

/-!
# Convergence certificates for crossed-ladder scalar labels

A group monomial produces a positive integer label in the self-energy family.
The checks here require strict positivity of all sector exponents at the
central shifted dimension. This gives a common convergence disc at the
appropriately shifted dimension of each label.
-/

@[expose] public section

namespace QED.DimReg.CrossedBridge

open Complex TwoLoopSESector QED.DimReg.Sector

/-- Shift the exponents by one and express them in self-energy line order. -/
def crossedLabel (n : Fin 5 → ℕ) (i : Fin 5) : ℤ := n (crossedLinePerm i) + 1

/-- The shifted dimension for the term with central (UE) power (m). -/
def crossedShift (m : ℕ) (d : ℂ) : ℂ := d + (2 * (m : ℂ) + 4)

theorem crossedLabel_pos (n : Fin 5 → ℕ) (i : Fin 5) :
    1 ≤ crossedLabel n i := by
  unfold crossedLabel
  omega

/-- The distinct forms in the existing self-energy sector table. -/
def crossedDistinctForms : List AffForm := [
  (0, [-2, -4, -1, -2, -1], 6),
  (0, [-2, -4, 0, -2, -1], 6),
  (0, [-2, -2, -1, -1, -1], 4),
  (0, [-2, -2, -1, -1, 0], 4),
  (0, [-2, -2, -1, 0, -1], 4),
  (0, [-2, -2, 0, -1, -1], 4),
  (0, [-2, -2, 0, 0, -1], 4),
  (0, [-2, -1, 0, -1, -1], 4),
  (0, [-2, 0, -1, 0, 0], 2),
  (0, [-2, 0, 0, -1, -1], 4),
  (0, [-1, -3, 0, -1, 0], 4),
  (0, [-1, -2, -1, 0, -1], 4),
  (0, [-1, -2, 0, -1, 0], 3),
  (0, [-1, -1, -1, -1, -1], 3),
  (0, [-1, -1, -1, -1, 0], 3),
  (0, [-1, -1, -1, 0, -1], 3),
  (0, [-1, -1, 0, -1, -1], 3),
  (0, [-1, -1, 0, -1, 0], 3),
  (0, [-1, -1, 0, 0, -1], 3),
  (0, [-1, -1, 0, 0, 0], 2),
  (0, [-1, 0, -1, -1, -1], 3),
  (0, [-1, 0, -1, -1, 0], 3),
  (0, [-1, 0, -1, 0, -1], 3),
  (0, [-1, 0, -1, 0, 0], 2),
  (0, [-1, 0, 0, -1, -1], 3),
  (0, [-1, 0, 0, -1, 0], 3),
  (0, [-1, 0, 0, 0, 0], 1),
  (0, [0, -2, -1, 0, -1], 4),
  (0, [0, -2, 0, -1, 0], 2),
  (0, [0, -1, -1, -1, -1], 3),
  (0, [0, -1, -1, -1, 0], 3),
  (0, [0, -1, -1, 0, -1], 3),
  (0, [0, -1, 0, -1, -1], 3),
  (0, [0, -1, 0, -1, 0], 2),
  (0, [0, -1, 0, 0, 0], 1),
  (0, [0, 0, -1, -1, -1], 3),
  (0, [0, 0, -1, -1, 0], 3),
  (0, [0, 0, -1, 0, -1], 3),
  (0, [0, 0, -1, 0, 0], 2),
  (0, [0, 0, 0, -1, -1], 3),
  (0, [0, 0, 0, -1, 0], 2),
  (0, [0, 0, 0, 0, -1], 2),
  (0, [0, 0, 0, 0, 1], 0),
  (0, [0, 0, 0, 1, 0], 0),
  (0, [0, 0, 1, 0, 0], 0),
  (0, [0, 1, 0, 0, 0], 0),
  (0, [0, 1, 0, 1, 0], 0),
  (0, [0, 1, 0, 1, 1], -1),
  (0, [1, 0, 0, 0, 0], 0),
  (0, [1, 0, 1, 0, 0], 0),
  (0, [1, 0, 1, 0, 1], -1),
  (0, [1, 1, 0, 0, 0], 0),
  (0, [1, 1, 1, 0, 0], 0),
  (0, [1, 1, 1, 1, 0], -1),
  (0, [1, 1, 1, 1, 1], -2),
]

private theorem crossedForms_contained :
    allForms.all (fun f => crossedDistinctForms.contains f) = true := by decide +kernel

private theorem crossedForms_bound :
    crossedDistinctForms.all (fun f => decide (|f.2.2| ≤ 6)) = true := by decide +kernel

def crossedCenteredForm (m : ℕ) (n : Fin 5 → ℕ) (f : AffForm) : ℤ :=
  f.1 + (List.ofFn fun i : Fin 5 => f.2.1.getD i 0 * crossedLabel n i).sum +
    f.2.2 * ((m : ℤ) + 4)

/-- Check the total degree and the centered leaf exponents for one monomial. -/
def crossedLabelOK (m : ℕ) (n : Fin 5 → ℕ) : Bool :=
  ((List.ofFn n).sum == 3 * m + 3) &&
    crossedDistinctForms.all (fun f => decide (1 ≤ crossedCenteredForm m n f))

theorem crossedLabel_degree {m : ℕ} {n : Fin 5 → ℕ} (h : crossedLabelOK m n = true) :
    ∑ i, n i = 3 * m + 3 := by
  simp only [crossedLabelOK, Bool.and_eq_true, beq_iff_eq, List.sum_ofFn] at h
  exact h.1

theorem reGt_crossedLabel {m : ℕ} {n : Fin 5 → ℕ} (h : crossedLabelOK m n = true)
    {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 100) :
    sectorData.ReGt (lineNu (crossedLabel n)) (lineD (crossedShift m d)) 0 0 := by
  intro T ps hps k
  obtain ⟨f, hf, he⟩ := re_leafS_line hps k (crossedLabel n) (crossedShift m d)
  have hfd : f ∈ crossedDistinctForms := by
    simpa only [List.contains_eq_mem, decide_eq_true_eq] using
      List.all_eq_true.mp crossedForms_contained f hf
  have hf6 : |(f.2.2 : ℝ)| ≤ 6 := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp crossedForms_bound f hfd)
  have hf1 : (1 : ℝ) ≤ crossedCenteredForm m n f := by
    have hc := h
    simp only [crossedLabelOK, Bool.and_eq_true] at hc
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hc.2 f hfd)
  have hd' : |d.re - 4| ≤ 1 / 100 := by
    simpa only [sub_re, re_ofNat] using (abs_re_le_norm (d - 4)).trans hd
  have hp : |(f.2.2 : ℝ) * (d.re - 4)| ≤ 6 * (1 / 100 : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul hf6 hd' (abs_nonneg _) (by norm_num)
  rw [he 0, zero_re, mul_zero, add_zero]
  have e : baseRe f (crossedLabel n) (crossedShift m d) =
      (crossedCenteredForm m n f : ℝ) + (f.2.2 : ℝ) * (d.re - 4) / 2 := by
    simp only [baseRe, crossedCenteredForm, List.sum_ofFn, crossedShift, add_re, mul_re,
      re_ofNat, im_ofNat, natCast_re, natCast_im, zero_mul, sub_zero]
    push_cast
    ring
  rw [e]
  linarith [(abs_le.mp hp).1]

end QED.DimReg.CrossedBridge
