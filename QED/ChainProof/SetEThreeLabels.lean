/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeBridge
import QED.ChainProof.SetECtProjTwoPv

/-!
# The lifted numerator of f3c as a polynomial in the nine denominators

`numThree f sg kk` is the numerator of `densThree`, a polynomial in the denominators. For f3c, the
labels times `∏ Dᵢ ^ νᵢ` are this polynomial (`eval_labels_two`): no label has a power above `νᵢ`,
and `cLiftSign` is the sign between the two metric conventions, which the kernel checks on the list
of labels.
-/

@[expose] public section

open MvPolynomial
open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEF3c

namespace QED.ChainProof.SetEThree

/-- The numerator of the labels of `f`, lifted with the powers `kk` and the signs `sg`. -/
noncomputable def numThree (f : Fin 10) (sg : List ℤ → ℂ) (kk : List ℤ → Fin 9 → ℕ) :
    MvPolynomial (Fin 9) ℂ :=
  ((labelsThree f).map fun t => C (Poly.eval 4 t.2 * sg t.1) * ∏ i, X i ^ kk t.1 i).sum

theorem eval_numThree (f : Fin 10) (sg : List ℤ → ℂ) (kk : List ℤ → Fin 9 → ℕ) (D : Fin 9 → ℂ) :
    eval D (numThree f sg kk) = ((labelsThree f).map fun t =>
      Poly.eval 4 t.2 * sg t.1 * ∏ i, D i ^ kk t.1 i).sum := by
  rw [numThree, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => by simp)

/-- The powers `ν` of the nine denominators of f3c. -/
def nuC : Fin 9 → ℕ := ![1, 1, 1, 2, 2, 2, 2, 2, 0]

/-- The powers of a label are at most `ν`, and its sign is `cLiftSign`. -/
def labelOk (t : List ℤ × Poly) : Bool :=
  decide (∀ i : Fin 9, t.1.getD i.val 0 ≤ nuC i) &&
    decide (∏ i : Fin 9, (-1 : ℤ) ^ (t.1.getD i.val 0).natAbs = cLiftSign t.1)

theorem labelOk_two : (labelsThree 2).all labelOk = true := by decide +kernel

/-- One label. -/
theorem evalKira_mul {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) {t : List ℤ × Poly}
    (ht : labelOk t = true) : seTraceEvalKiraLabel D t.1 * ∏ i, D i ^ nuC i =
      (cLiftSign t.1 : ℂ) * ∏ i, D i ^ cLiftPow t.1 i := by
  simp only [labelOk, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hp : ∀ i, cLiftPow t.1 i = ((nuC i : ℤ) - t.1.getD i.val 0).toNat := fun i => by
    fin_cases i <;> rfl
  rw [← ht.2, Int.cast_prod, ← Finset.prod_mul_distrib]
  change (∏ i : Fin 9, (-D i) ^ (-(t.1.getD i.val 0))) * _ = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [SetECtProj.kira_factor (hD i) (ht.1 i), hp]; push_cast; rfl

/-- **The labels of f3c over the common denominator.** -/
theorem eval_labels_two {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) :
    LinComb.eval (seTraceEvalKiraLabel D) 4 (labelsThree 2) * ∏ i, D i ^ nuC i =
      eval D (numThree 2 (fun t => (cLiftSign t : ℂ)) cLiftPow) := by
  rw [eval_numThree]
  have h := List.all_eq_true.1 labelOk_two
  generalize labelsThree 2 = T at h
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [LinComb.eval_cons, List.map_cons, List.sum_cons, add_mul,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx), mul_assoc,
      evalKira_mul hD (h t List.mem_cons_self), mul_assoc]

end QED.ChainProof.SetEThree

end
