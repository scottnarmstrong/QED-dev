/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrLetters
import Mathlib.Tactic.FieldSimp

/-!
# The factors of the pole coefficients of the common table

The denominators of the coefficients `i1IdCoef` of the rows are products of linear functions of `u`
(`i1Id_den_forms`) that do not vanish outside the roots (`i1Id_den_ne`).
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The factors of the coefficients `i1IdCoef`, with the zeros visible. -/
theorem i1Id_den_forms (h D k u : ℝ) :
    u * D + u * k + h = h + u * (D + k) ∧
    u * h * D + u * h * k + u * D ^ 2 + u * D * k - h * k = u * ((h + D) * (D + k)) - h * k ∧
    u * D * k + u * k ^ 2 + h * D + 2 * h * k + D ^ 2 + 2 * D * k + k ^ 2 =
      u * (k * (D + k)) + ((h + D) * (D + k) + h * k + k * (D + k)) ∧
    u * h * k - h * D - h * k - D ^ 2 - D * k = u * (h * k) - (h + D) * (D + k) ∧
    u * D ^ 2 + u * D * k - h * k = u * (D * (D + k)) - h * k ∧
    u * h ^ 2 + 2 * u * h * D + 2 * u * h * k + u * D ^ 2 + u * D * k + h ^ 2 + h * D =
      u * lkQ h D k + h * (h + D) ∧
    u * k + h + D = u * k + (h + D) ∧
    u * h * D + u * h * k + u * D ^ 2 + u * D * k + h * D = u * ((h + D) * (D + k)) + h * D ∧
    u * h * D * k + u * h * k ^ 2 + u * D ^ 2 * k + u * D * k ^ 2 + h * D ^ 2 + 3 * h * D * k +
      h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 = u * (k * (D + k) * (h + D)) +
        (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) ∧
    u * h ^ 2 * D + 2 * u * h * D ^ 2 + 2 * u * h * D * k + u * D ^ 3 + u * D ^ 2 * k -
      2 * h ^ 2 * k - h * D * k = u * (D * lkQ h D k) - h * k * (2 * h + D) ∧
    u * h ^ 2 * k + 2 * u * h * D * k + 2 * u * h * k ^ 2 + u * D ^ 2 * k + u * D * k ^ 2 +
      h ^ 2 * D + 3 * h ^ 2 * k + 2 * h * D ^ 2 + 5 * h * D * k + 2 * h * k ^ 2 + D ^ 3 +
      2 * D ^ 2 * k + D * k ^ 2 = u * (k * lkQ h D k) + (h ^ 2 * D + 3 * h ^ 2 * k +
        2 * h * D ^ 2 + 5 * h * D * k + 2 * h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold lkQ) <;> ring

/-- A linear function of `u` that vanishes at the root of a kernel. -/
theorem i1Id_lin_ne (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ} (hj : j < 21) {M N : ℝ}
    (hM : M ≠ 0) (hK : i1IdKer h D k m j * M = N) : u * M + N ≠ 0 := by
  rw [← hK, ← add_mul]
  exact mul_ne_zero (i1Id_add_ne hu huL hj) hM

/-- **The factors do not vanish outside the roots.** -/
theorem i1Id_den_ne (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    u * ((h + D) * (D + k)) - h * k ≠ 0 ∧ u * (h * k) - (h + D) * (D + k) ≠ 0 ∧
    u * (D * (D + k)) - h * k ≠ 0 ∧ u * ((h + D) * (D + k)) + h * D ≠ 0 ∧
    u * (k * (D + k) * (h + D)) +
      (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) ≠ 0 ∧
    u * (D * lkQ h D k) - h * k * (2 * h + D) ≠ 0 ∧
    u * (k * lkQ h D k) + (h ^ 2 * D + 3 * h ^ 2 * k + 2 * h * D ^ 2 + 5 * h * D * k +
      2 * h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) ≠ 0 ∧
    u * (D * (h + D + k)) - h * k ≠ 0 ∧ u - 1 ≠ 0 ∧ h * (h + D) - u * (k * (D + k)) ≠ 0 := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + D + k := by linarith
  have e1 := (i1Id_forms h D k).1
  simp only [sub_eq_add_neg _ (h * k), sub_eq_add_neg _ ((h + D) * (D + k)),
    sub_eq_add_neg _ (h * k * (2 * h + D))]
  have L {j : ℕ} (hj : j < 21) {M N : ℝ} := i1Id_lin_ne hu huL hj (M := M) (N := N)
  refine ⟨L (j := 3) (by norm_num) (by positivity) ?_, L (j := 6) (by norm_num) (by positivity) ?_,
    L (j := 12) (by norm_num) (by positivity) ?_, L (j := 19) (by norm_num) (by positivity) ?_,
    L (j := 18) (by norm_num) (by positivity) ?_, L (j := 11) (by norm_num) (by positivity) ?_,
    L (j := 16) (by norm_num) (by positivity) ?_, L (j := 10) (by norm_num) (by positivity) ?_,
    ?_, fun e => ?_⟩
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer, e1]; field_simp
  · simp only [i1IdKer, e1]; field_simp
  · simp only [i1IdKer]; field_simp
  · simpa [i1IdKer, sub_eq_add_neg] using i1Id_add_ne hu huL (j := 13) (by norm_num)
  · refine L (j := 8) (by norm_num) (M := k * (D + k)) (N := -(h * (h + D))) (by positivity) ?_
      (by linarith)
    simp only [i1IdKer]; field_simp

/-- A sum in which every term has an atom of zeros vanishes. -/
theorem i1Id_value_zero {S : MwordSum} {s : ℝ} {Λ : ℕ → ℝ} {Y : List ℕ → ℝ} (h0 : Λ 0 = 0)
    (hS : (S.all fun p => p.1.tail.any fun a => !a.isEmpty && a.all fun i => Nat.beq i 0) = true) :
    S.value s Λ Y = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, ha, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 hS p hp)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    Nat.beq_eq] at h1
  have h2 : mwordInf (a.map Λ) = 0 := mwordInf_zeros (fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    rw [h1.2 i hi, h0]) (by simpa using h1.1)
  rw [keyValue, List.prod_eq_zero (List.mem_map.2 ⟨a, ha, h2⟩), mul_zero, mul_zero]

theorem i1Id_fib_zeros : ([[0], [0, 0], [0, 0, 0]].all fun w => (i1IdT.fib w.length w).all fun p =>
    p.1.tail.any fun a => !a.isEmpty && a.all fun i => Nat.beq i 0) = true := by decide +kernel

/-- **Words of zeros vanish.** The rows do not contain them. -/
theorem i1IdH_zero {L : List ℝ} {w : List ℕ} (hw : w ∈ [[0], [0, 0], [0, 0, 0]]) :
    i1IdH L h D k m u w = 0 :=
  i1Id_value_zero rfl (List.all_eq_true.1 i1Id_fib_zeros w hw)

/-- `lkQ` in the expanded form of the common table. -/
theorem i1Id_lkQ (h D k : ℝ) : h ^ 2 + 2 * h * D + 2 * h * k + D ^ 2 + D * k = lkQ h D k :=
  (i1Id_forms h D k).1

/-- Equality of two rational functions; the factors must be known to be nonzero. -/
macro "br_fin" : tactic =>
  `(tactic| ((try field_simp) <;> (try simp only [lkQ]) <;> (try ring)))

/-- `br_fin` after unfolding. -/
macro "br_eq" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ds,*, i1Id_lkQ] <;> br_fin))

/-- As `br_eq`, for the coefficients `i1IdCoef`. Give `i1Id_den_forms h D k u` in the list, with the
variables: the rules with free variables match each other. If the other side contains `h + (D + k)`,
give `← add_assoc h D k` as well. -/
macro "br_pole" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ds,*] <;> br_fin))

/-- The product of the residue with a quotient of differences. -/
theorem br_quot (a x y : ℝ) : a * (x / y) = a / y * x := by ring

/-- A conjunction of inequalities between a product of known factors and zero. -/
macro "br_ne" : tactic => `(tactic| (and_intros <;> first | assumption | positivity |
  (exact sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 (by assumption))))))

end QED.ThreeLoopE

end
