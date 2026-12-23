/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumAlg
public import QED.ThreeLoopE.SetETraceCheckWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The unit-insertion traces as sums over words

A line is a list of letters with signs: `(l, 0)` is a gamma matrix, and `(10 + q, s)` is the
propagator with momentum number `q`, where `s = 1` before the external vertex and `s = -1` after
it. The letters are those of `QED/ThreeLoopE/SetETraceCheckWord.lean`: `20` and `21` are photon
vertices, `23` is the external vertex, `24` is the index of the transfer derivative, and `9` is the
slash of the rest momentum.

`ctItems` lists the words of the soft Pauli trace of a line, multiplied by `96`, each with the
momentum number of the additional denominator of its transfer derivative.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace Check

/-! ### Lines in dual numbers -/

/-- The words of the transfer derivative of a line, with letter `x` for the derivative: sign,
momentum number of the additional denominator, and word. -/
@[expose] def ctDer (x : ℕ) : List (ℕ × ℤ) → List (ℤ × ℕ × List ℕ)
  | [] => []
  | (l, s) :: w => (if s = 0 then [] else [(s, l - 10, l :: x :: l :: w.map (·.1))]) ++
      (ctDer x w).map fun t => (t.1, t.2.1, l :: t.2.2)

/-- The inverse of the product of the denominators on a line. -/
@[expose] noncomputable def ctKap (D : ℕ → ℂ) : List (ℕ × ℤ) → ℂ
  | [] => 1
  | (l, s) :: w => (if s = 0 then 1 else (D (l - 10))⁻¹) * ctKap D w

/-- The dual number of a letter. -/
@[expose] noncomputable def ctLet (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (σ : ℕ → Fin 4) (l : ℕ × ℤ) :
    SeCtDual :=
  if l.2 = 0 then (matL v σ l.1, 0) else
    ((D (l.1 - 10))⁻¹ • matL v σ l.1,
      ((l.2 : ℂ) / 2 * (D (l.1 - 10))⁻¹ ^ 2) • (matL v σ l.1 * gamma (σ 24) * matL v σ l.1))

theorem ctLine_fst (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (σ : ℕ → Fin 4) : ∀ w : List (ℕ × ℤ),
    ((w.map (ctLet v D σ)).prod).fst = ctKap D w • prodL v σ (w.map (·.1))
  | [] => by simp [ctKap, prodL]
  | (l, s) :: w => by
    rw [List.map_cons, List.prod_cons, TrivSqZeroExt.fst_mul, ctLine_fst v D σ w]
    by_cases hs : s = 0
    · subst hs
      change matL v σ l * _ = _
      simp [ctKap, prodL_cons]
    · have : (ctLet v D σ (l, s)).fst = (D (l - 10))⁻¹ • matL v σ l := by simp [ctLet, hs]
      rw [this]
      simp only [ctKap, hs, ite_false, List.map_cons, prodL_cons, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [mul_comm (ctKap D w)]

private theorem ctPull (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (σ : ℕ → Fin 4) (l : ℕ)
    (T : List (ℤ × ℕ × List ℕ)) :
    (T.map fun t => ((t.1 : ℂ) / 2 * (D t.2.1)⁻¹) • (matL v σ l * prodL v σ t.2.2)).sum =
      matL v σ l * (T.map fun t => ((t.1 : ℂ) / 2 * (D t.2.1)⁻¹) • prodL v σ t.2.2).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.mul_smul]

theorem ctLine_snd (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (σ : ℕ → Fin 4) : ∀ w : List (ℕ × ℤ),
    ((w.map (ctLet v D σ)).prod).snd = ctKap D w • ((ctDer 24 w).map fun t =>
      ((t.1 : ℂ) / 2 * (D t.2.1)⁻¹) • prodL v σ t.2.2).sum
  | [] => by simp [ctDer]
  | (l, s) :: w => by
    have hsnd : ∀ x y : SeCtDual, (x * y).snd = x.fst * y.snd + x.snd * y.fst := fun _ _ => rfl
    rw [List.map_cons, List.prod_cons, hsnd, ctLine_snd v D σ w, ctLine_fst v D σ w]
    by_cases hs : s = 0
    · subst hs
      change matL v σ l * _ + (0 : SeSpinMatrix) * _ = _
      simp only [ctKap, ctDer, ite_true, List.nil_append, List.map_map, Function.comp_def,
        prodL_cons, ctPull, Matrix.zero_mul, smul_zero, add_zero, one_mul, Matrix.mul_smul]
    · have h1 : (ctLet v D σ (l, s)).fst = (D (l - 10))⁻¹ • matL v σ l := by simp [ctLet, hs]
      have h2 : (ctLet v D σ (l, s)).snd = ((s : ℂ) / 2 * (D (l - 10))⁻¹ ^ 2) •
          (matL v σ l * gamma (σ 24) * matL v σ l) := by simp [ctLet, hs]
      have h3 : matL v σ 24 = gamma (σ 24) := by simp [matL]
      rw [h1, h2]
      simp only [ctKap, ctDer, hs, ite_false, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
        prodL_cons, ctPull, h3, add_zero, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
        Matrix.mul_assoc]
      rw [add_comm]
      congr 1
      · congr 1; ring
      · congr 1; ring

/-! ### Index values -/

/-- The index values: photon indices `r`, external index `μ`, derivative index `ν`. -/
@[expose] def ctSig {L : ℕ} (r : Fin L → Fin 4) (μ ν : Fin 4) (l : ℕ) : Fin 4 :=
  if l = 24 then ν else if l = 23 then μ else
    if h : l - 20 < L ∧ 20 ≤ l then r ⟨l - 20, h.1⟩ else 0

/-- The photon letters `ph` stand for the sum over `Fin L → Fin 4`. -/
@[expose] def CtPh (L : ℕ) (ph : List ℕ) : Prop := ∀ F : (ℕ → Fin 4) → ℂ,
  sumI (23 :: ph) F (fun _ => 0) = ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
      ∑ μ, sdTraceMetricSign μ * F (ctSig r μ 0) ∧
  sumI (24 :: 23 :: ph) F (fun _ => 0) = ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
      ∑ μ, sdTraceMetricSign μ * ∑ ν, sdTraceMetricSign ν * F (ctSig r μ ν)

theorem ctPh_one : CtPh 1 [20] := by
  have h : ∀ x μ ν : Fin 4, Function.update (Function.update (Function.update
      (fun _ : ℕ => (0 : Fin 4)) 20 x) 23 μ) 24 ν = ctSig (fun _ : Fin 1 => x) μ ν := by
    intro x μ ν
    funext l
    simp only [Function.update_apply, ctSig]
    split_ifs <;> first | rfl | omega
  have h0 : ∀ x μ : Fin 4, Function.update (Function.update
      (fun _ : ℕ => (0 : Fin 4)) 20 x) 23 μ = ctSig (fun _ : Fin 1 => x) μ 0 := by
    intro x μ
    funext l
    simp only [Function.update_apply, ctSig]
    split_ifs <;> first | rfl | omega
  have hs : ∀ G : (Fin 1 → Fin 4) → ℂ, ∑ r, G r = ∑ x : Fin 4, G fun _ => x := fun G =>
    (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)).symm _ _ fun x => rfl).symm
  intro F
  constructor
  · simp only [sumI, h0, hs]; simp
  · simp only [sumI, h, hs]; simp

theorem ctPh_two : CtPh 2 [20, 21] := by
  have h : ∀ x y μ ν : Fin 4, Function.update (Function.update (Function.update (Function.update
      (fun _ : ℕ => (0 : Fin 4)) 21 y) 20 x) 23 μ) 24 ν = ctSig ![x, y] μ ν := by
    intro x y μ ν
    funext l
    simp only [Function.update_apply, ctSig]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    all_goals first | rfl | omega | (subst h3; rfl) | (subst h5; rfl)
  have h0 : ∀ x y μ : Fin 4, Function.update (Function.update (Function.update
      (fun _ : ℕ => (0 : Fin 4)) 21 y) 20 x) 23 μ = ctSig ![x, y] μ 0 := by
    intro x y μ
    rw [← h]
    exact (Function.update_eq_self_iff.2 (by simp)).symm
  have hs : ∀ G : (Fin 2 → Fin 4) → ℂ, ∑ r, G r = ∑ y : Fin 4, ∑ x : Fin 4, G ![x, y] := by
    intro G
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)).symm _ _ fun x => rfl).symm
  intro F
  constructor
  · simp only [sumI, h0, hs, Fin.prod_univ_two, Finset.mul_sum]
    simp [mul_assoc, mul_left_comm]
  · simp only [sumI, h, hs, Fin.prod_univ_two, Finset.mul_sum]
    simp [mul_assoc, mul_left_comm]

end QED.ThreeLoopE.SetETrace

end
