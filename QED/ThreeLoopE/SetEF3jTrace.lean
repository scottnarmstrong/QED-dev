/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3j
public import QED.ThreeLoopE.SetEF3jDefs
import Mathlib.Tactic.Ring

/-!
# The trace identity of f3j over the common denominator

At `d = 4` the sum over the five insertions of the projected trace is `1/48` of the lifted numerator
over `∏ Dᵢ ^ νᵢ`, with `ν = (1, 1, 1, 3, 3, 2)`. The numerator has the coefficients, signs and
powers of `QED.ThreeLoopE.SetEF3j.jLiftNum`. There is no scaleless remainder.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace

/-- The lifted numerator of f3j as a polynomial in the nine denominators. -/
@[expose] noncomputable def jNumD (d : ℂ) (D : Fin 9 → ℂ) : ℂ :=
  (SetECert.f3jTarget.map fun t => Poly.eval d t.2 * (jLiftSign t.1 : ℂ) *
    ∏ i, D i ^ jLiftPow t.1 i).sum

private theorem target_lift : ∀ t ∈ SetECert.f3jTarget, t.1.length = 9 ∧
    ∀ i : Fin 9, t.1.getD i 0 ≤ (![1, 1, 1, 3, 3, 2, 0, 0, 0] : Fin 9 → ℤ) i := by
  have h : (SetECert.f3jTarget.all fun t => decide (t.1.length = 9 ∧
      ∀ i : Fin 9, t.1.getD i 0 ≤ (![1, 1, 1, 3, 3, 2, 0, 0, 0] : Fin 9 → ℤ) i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem sign_eq (l : List ℤ) (hl : l.length = 9) :
    (∏ i : Fin 9, (-1 : ℂ) ^ (-(l.getD i.val 0))) = (jLiftSign l : ℂ) := by
  have h1 : ∑ i : Fin 9, l.getD i.val 0 = l.sum := by
    match l, hl with
    | [a, b, c, d, e, f, g, h, i], _ =>
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      rfl
  have h2 : (∏ i : Fin 9, (-1 : ℂ) ^ (-(l.getD i.val 0))) = (-1 : ℂ) ^ (-l.sum) := by
    rw [← h1, ← Finset.sum_neg_distrib]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_zero,
      zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := ℂ))), zpow_zero]
  rw [h2, jLiftSign]
  split_ifs with h
  · rw [Even.neg_one_zpow (Int.even_iff.2 (by omega))]; simp
  · rw [Odd.neg_one_zpow (Int.odd_iff.2 (by omega))]; simp

/-- One label over the common denominator. -/
private theorem label_lift (D : Fin 9 → ℂ) (hD : ∀ i, D i ≠ 0) (l : List ℤ) (hl : l.length = 9)
    (h : ∀ i : Fin 9, l.getD i 0 ≤ (![1, 1, 1, 3, 3, 2, 0, 0, 0] : Fin 9 → ℤ) i) :
    seTraceEvalKiraLabel D l = (jLiftSign l : ℂ) * (∏ i, D i ^ jLiftPow l i) /
      (D 0 * D 1 * D 2 * D 3 ^ 3 * D 4 ^ 3 * D 5 ^ 2) := by
  have h1 : D 0 * D 1 * D 2 * D 3 ^ 3 * D 4 ^ 3 * D 5 ^ 2 =
      ∏ i, D i ^ (![1, 1, 1, 3, 3, 2, 0, 0, 0] : Fin 9 → ℤ) i := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_eight]
    simp [Fin.last]
  rw [seTraceEvalKiraLabel_eq, sign_eq l hl, h1, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  unfold seTraceEvalLabel QED.ThreeLoopD.SetDTrace.sdTraceEvalLabel
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : ((jLiftPow l i : ℕ) : ℤ) =
      (![1, 1, 1, 3, 3, 2, 0, 0, 0] : Fin 9 → ℤ) i - l.getD i 0 :=
    Int.toNat_of_nonneg (sub_nonneg.2 (h i))
  rw [← zpow_natCast, h2, ← zpow_sub₀ (hD i)]
  congr 1
  ring

/-- **The trace identity of f3j at `d = 4`, over the common denominator.** -/
theorem f3j_trace_eq_jNumD (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 9 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 9 j k₁ k₂ k₃ / seCovDenominator 9 j k₁ k₂ k₃ =
      1 / 48 * (jNumD 4 (seTraceDen 9 k₁ k₂ k₃) /
        (seTraceDen 9 k₁ k₂ k₃ 0 * seTraceDen 9 k₁ k₂ k₃ 1 * seTraceDen 9 k₁ k₂ k₃ 2 *
          seTraceDen 9 k₁ k₂ k₃ 3 ^ 3 * seTraceDen 9 k₁ k₂ k₃ 4 ^ 3 *
          seTraceDen 9 k₁ k₂ k₃ 5 ^ 2)) := by
  rw [f3j_trace_identity k₁ k₂ k₃ hD]
  generalize seTraceDen 9 k₁ k₂ k₃ = D at hD
  have h0 : LinComb.eval (seTraceEvalKiraLabel D) 4 f3jScalelessRemainder = 0 := rfl
  have e : ∀ L : LinComb, LinComb.eval (seTraceEvalKiraLabel D) (4 : ℂ) L =
      (L.map fun t => Poly.eval (4 : ℂ) t.2 * seTraceEvalKiraLabel D t.1).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons t L ih => rw [LinComb.eval_cons, ih, List.map_cons, List.sum_cons]
  rw [h0, add_zero, e, jNumD]
  congr 1
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨h1, h2⟩ := target_lift t ht
  rw [label_lift D hD t.1 h1 h2]
  ring

end QED.ThreeLoopE.SetEF3j
