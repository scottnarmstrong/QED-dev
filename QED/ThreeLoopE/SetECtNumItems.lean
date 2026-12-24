/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The soft Pauli trace of a line as a list of contracted words

`ctItems ph w` lists the words of `96` times the soft Pauli trace of the line `w` (without the
denominators of `w`), with photon letters `ph`. The spatial sum over the transfer direction is
written as the full contraction over the letter `24` plus the term with the slash `9` of the rest
momentum in both places.

## Main statement

* `ctTrace_eq_items`.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace Check

/-- An item: additional denominators, contracted indices, coefficient and word. -/
abbrev CtItem := List ℕ × List ℕ × ℤ × List ℕ

/-- The items with the transfer derivative of the line, with letter `x` for its index. -/
@[expose] def ctItemsW (x : ℕ) (ms : List ℕ) (w : List (ℕ × ℤ)) : List CtItem :=
  (ctDer x w).flatMap fun t =>
    [([t.2.1], ms, -t.1, [19, 23, x, 19] ++ t.2.2), ([t.2.1], ms, t.1, [19, x, 23, 19] ++ t.2.2)]

/-- The items with the derivative of the spin sums, with letter `x` for its index. -/
@[expose] def ctItemsV (x : ℕ) (ms : List ℕ) (w : List ℕ) : List CtItem :=
  [([], ms, 1, [19, 23, x, x] ++ w), ([], ms, -1, [19, x, 23, x] ++ w),
    ([], ms, -1, [x, 23, x, 19] ++ w), ([], ms, 1, [x, x, 23, 19] ++ w)]

/-- The items of the soft Pauli trace. -/
@[expose] def ctItems (ph : List ℕ) (w : List (ℕ × ℤ)) : List CtItem :=
  ctItemsW 24 (24 :: 23 :: ph) w ++ ctItemsV 24 (24 :: 23 :: ph) (w.map (·.1)) ++
    (ctItemsW 9 (23 :: ph) w ++ ctItemsV 9 (23 :: ph) (w.map (·.1)) ++
      [([], 23 :: ph, 18, [19, 23, 19] ++ w.map (·.1))])

/-- The value of an item. -/
@[expose] noncomputable def ctVal (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (x : CtItem) : ℂ :=
  (x.1.map fun e => (D e)⁻¹).prod *
    (x.2.2.1 * sumI x.2.1 (fun σ => (prodL v σ x.2.2.2).trace) fun _ => 0)

variable (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ)

/-- The value of an item at given index values. -/
@[expose] noncomputable def ctPt (σ : ℕ → Fin 4) (x : CtItem) : ℂ :=
  (x.1.map fun e => (D e)⁻¹).prod * (x.2.2.1 * (prodL v σ x.2.2.2).trace)

theorem ctVal_sum (ms : List ℕ) : ∀ l : List CtItem, (∀ x ∈ l, x.2.1 = ms) →
    (l.map (ctVal v D)).sum = sumI ms (fun σ => (l.map (ctPt v D σ)).sum) fun _ => 0
  | [], _ => by
    have h := sumI_mul ms 0 (fun _ => 0) fun _ => 0
    simp only [zero_mul] at h
    simp [h]
  | x :: l, hx => by
    simp only [List.map_cons, List.sum_cons]
    rw [sumI_add, ← ctVal_sum ms l fun y hy => hx y (by simp [hy])]
    congr 1
    simp only [ctPt, sumI_mul]
    rw [ctVal, hx x (by simp)]

/-! ### The letter `9` -/

private theorem mat_rest (h9 : v 9 = sdUnitRestMomentum) (σ : ℕ → Fin 4) :
    matL v σ 9 = -gamma 0 := by
  have : matL v σ 9 = slashV (v 9) := by simp [matL]
  rw [this, h9]
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

private theorem mat_spin (h9 : v 9 = sdUnitRestMomentum) (σ : ℕ → Fin 4) :
    matL v σ 19 = sdRestSpinSum := by
  have : matL v σ 19 = 1 - slashV (v 9) := by simp [matL]
  rw [this, h9]
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric, sdRestSpinSum]

private theorem ctDer_nine (h9 : v 9 = sdUnitRestMomentum) (σ : ℕ → Fin 4) (hσ : σ 24 = 0)
    (F : ℤ → ℕ → SeSpinMatrix → ℂ) : ∀ w : List (ℕ × ℤ),
    (ctDer 9 w).map (fun t => F t.1 t.2.1 (prodL v σ t.2.2)) =
      (ctDer 24 w).map (fun t => F t.1 t.2.1 (-prodL v σ t.2.2))
  | [] => rfl
  | (l, s) :: w => by
    have ih := ctDer_nine h9 σ hσ (fun a b M => F a b (matL v σ l * M)) w
    have h24 : matL v σ 24 = gamma 0 := by simp [matL, hσ]
    simp only [ctDer, List.map_append, List.map_map, Function.comp_def, prodL_cons]
    rw [ih]
    simp only [Matrix.mul_neg]
    congr 1
    split_ifs
    · rfl
    · simp only [List.map_cons, List.map_nil, prodL_cons, mat_rest v h9, h24, Matrix.neg_mul,
        Matrix.mul_neg]

/-- With index value `0`, the letter `24` can be replaced by `9`. -/
private theorem ctItems_nine (h9 : v 9 = sdUnitRestMomentum) (σ : ℕ → Fin 4) (hσ : σ 24 = 0)
    (ms ms' : List ℕ) (w : List (ℕ × ℤ)) :
    ((ctItemsW 9 ms w ++ ctItemsV 9 ms (w.map (·.1))).map (ctPt v D σ)).sum =
      ((ctItemsW 24 ms' w ++ ctItemsV 24 ms' (w.map (·.1))).map (ctPt v D σ)).sum := by
  have h24 : matL v σ 24 = gamma 0 := by simp [matL, hσ]
  have e : ∀ (x : ℕ) (ms : List ℕ), ((ctItemsW x ms w).map (ctPt v D σ)).sum =
      ((ctDer x w).map fun t => (D t.2.1)⁻¹ * ((-t.1 : ℤ) *
        (prodL v σ [19, 23, x, 19] * prodL v σ t.2.2).trace) + (D t.2.1)⁻¹ * (t.1 *
        (prodL v σ [19, x, 23, 19] * prodL v σ t.2.2).trace)).sum := by
    intro x ms
    unfold ctItemsW
    induction ctDer x w with
    | nil => rfl
    | cons t T ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons, List.map_nil, List.sum_nil, ctPt, prodL_append, List.prod_cons,
        List.prod_nil, mul_one, add_zero]
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, e, e,
    ctDer_nine v h9 σ hσ (fun a b M => (D b)⁻¹ * ((-a : ℤ) *
        (prodL v σ [19, 23, 9, 19] * M).trace) + (D b)⁻¹ * (a *
        (prodL v σ [19, 9, 23, 19] * M).trace)) w]
  simp only [ctItemsV, List.map_cons, List.map_nil, ctPt, prodL_append, prodL_cons, prodL_nil,
    mat_rest v h9, h24, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-! ### The trace at fixed photon indices -/

/-- The items at one point, without the last one. -/
private noncomputable def ctF (w : List (ℕ × ℤ)) (σ : ℕ → Fin 4) : ℂ :=
  ((ctItemsW 24 [] w ++ ctItemsV 24 [] (w.map (·.1))).map (ctPt v D σ)).sum

private theorem ctPt_ms (σ : ℕ → Fin 4) (ms ms' : List ℕ) (w : List (ℕ × ℤ)) (x : ℕ) :
    ((ctItemsW x ms w ++ ctItemsV x ms (w.map (·.1))).map (ctPt v D σ)) =
      ((ctItemsW x ms' w ++ ctItemsV x ms' (w.map (·.1))).map (ctPt v D σ)) := by
  simp [ctItemsW, ctItemsV, List.map_flatMap, ctPt]

private theorem ctPauli_point (h9 : v 9 = sdUnitRestMomentum) (w : List (ℕ × ℤ))
    (hw : 24 ∉ w.map (·.1)) {L : ℕ} (r : Fin L → Fin 4) :
    96 * seCovPauliValue (fun μ => ((w.map (ctLet v D (ctSig r μ (Fin.succ 0)))).prod).fst)
        (fun a μ => ((w.map (ctLet v D (ctSig r μ a.succ))).prod).snd) =
      ctKap D w * ∑ μ, sdTraceMetricSign μ * ((∑ a : Fin 3, ctF v D w (ctSig r μ a.succ)) +
        18 * (prodL v (ctSig r μ 0) ([19, 23, 19] ++ w.map (·.1))).trace) := by
  have hup : ∀ μ ν : Fin 4, prodL v (ctSig r μ ν) (w.map (·.1)) =
      prodL v (ctSig r μ 0) (w.map (·.1)) := by
    intro μ ν
    have : ctSig r μ ν = Function.update (ctSig r μ 0) 24 ν := by
      funext l
      simp only [Function.update_apply, ctSig]
      split_ifs <;> rfl
    rw [this, prodL_update v _ ν hw]
  have hl : ∀ μ, gammaLower μ = sdTraceMetricSign μ • gamma μ := by
    intro μ
    rw [gammaLower_eq]
    fin_cases μ <;> simp [sdTraceMetricSign]
  have h23 : ∀ μ ν, matL v (ctSig r μ ν) 23 = gamma μ := fun μ ν => by simp [matL, ctSig]
  have h24 : ∀ μ ν, matL v (ctSig r μ ν) 24 = gamma ν := fun μ ν => by simp [matL, ctSig]
  have hW : ∀ (μ ν : Fin 4) (A : SeSpinMatrix) (B : SeSpinMatrix),
      ((ctDer 24 w).map fun t => (D t.2.1)⁻¹ * ((-t.1 : ℤ) *
        (A * prodL v (ctSig r μ ν) t.2.2).trace) + (D t.2.1)⁻¹ * (t.1 *
        (B * prodL v (ctSig r μ ν) t.2.2).trace)).sum =
      -2 * ((A - B) * ((ctDer 24 w).map fun t =>
        ((t.1 : ℂ) / 2 * (D t.2.1)⁻¹) • prodL v (ctSig r μ ν) t.2.2).sum).trace := by
    intro μ ν A B
    induction ctDer 24 w with
    | nil => simp
    | cons t T ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.trace_add,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, smul_eq_mul]
      push_cast
      ring
  have hF : ∀ (μ ν : Fin 4), ctF v D w (ctSig r μ ν) =
      -2 * ((sdRestSpinSum * (gamma μ * gamma ν - gamma ν * gamma μ) * sdRestSpinSum) *
        ((ctDer 24 w).map fun t =>
          ((t.1 : ℂ) / 2 * (D t.2.1)⁻¹) • prodL v (ctSig r μ ν) t.2.2).sum).trace +
      ((sdRestSpinSum * (gamma μ * gamma ν - gamma ν * gamma μ) * gamma ν -
        gamma ν * (gamma μ * gamma ν - gamma ν * gamma μ) * sdRestSpinSum) *
          prodL v (ctSig r μ 0) (w.map (·.1))).trace := by
    intro μ ν
    have e : ((ctItemsW 24 [] w).map (ctPt v D (ctSig r μ ν))).sum =
        ((ctDer 24 w).map fun t => (D t.2.1)⁻¹ * ((-t.1 : ℤ) *
          (prodL v (ctSig r μ ν) [19, 23, 24, 19] * prodL v (ctSig r μ ν) t.2.2).trace) +
          (D t.2.1)⁻¹ * (t.1 *
          (prodL v (ctSig r μ ν) [19, 24, 23, 19] * prodL v (ctSig r μ ν) t.2.2).trace)).sum := by
      unfold ctItemsW
      induction ctDer 24 w with
      | nil => rfl
      | cons t T ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil, ctPt, prodL_append, List.prod_cons,
          List.prod_nil, mul_one, add_zero]
    unfold ctF
    rw [List.map_append, List.sum_append, e, hW]
    simp only [ctItemsV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ctPt,
      prodL_append, prodL_cons, prodL_nil, hup, h23, h24, mat_spin v h9, Matrix.mul_one,
      List.prod_nil, one_mul, add_zero]
    congr 1
    · congr 3
      noncomm_ring
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
      push_cast
      ring
  simp only [ctLine_fst, ctLine_snd, hF, hup]
  unfold seCovPauliValue
  simp only [prodL_append, prodL_cons, prodL_nil, h23, mat_spin v h9, Matrix.mul_one, hl]
  generalize sdRestSpinSum = H
  simp only [Fin.sum_univ_three, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    ← smul_sub, smul_eq_mul, Matrix.trace_neg, neg_mul, mul_neg, Matrix.mul_assoc,
      Finset.sum_neg_distrib, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  simp only [Fin.sum_univ_four]
  ring

/-! ### The words of a skeleton -/

/-- The word of a skeleton: photon tags `ord`, external photon on segment `j`, momentum numbers
`num` of the segments, and `m i + 1` propagators in slot `i`. -/
@[expose] def ctWord {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n) (num : Fin n → ℕ)
    (m : Fin (n + 1) → ℕ) : List (ℕ × ℤ) :=
  let G : Fin (n + 2) → ℕ × ℤ := fun i =>
    (if i.val = j.val + 1 then 23 else 20 + (ord (j.succ.predAbove i)).val, 0)
  G (Fin.last _) :: (List.ofFn fun i : Fin (n + 1) => List.replicate (m i + 1)
    (10 + num (j.predAbove i), if i.val ≤ j.val then (1 : ℤ) else -1) ++
      [G i.castSucc]).reverse.flatten

variable {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n) (num : Fin n → ℕ)
  (m : Fin (n + 1) → ℕ)

private theorem ctWord_prod (hL : L ≤ 3) (hnum : ∀ i, num i < 10)
    (hD : ∀ i, D (num i) = dotV (v (num i)) (v (num i)) + 1) (r : Fin L → Fin 4) (μ : Fin 4)
    (a : Fin 3) :
    ((ctWord ord j num m).map (ctLet v D (ctSig r μ a.succ))).prod =
      seCtLine ord j 1 (fun i => seCtProp (seCtCoeff j i) (v (num (j.predAbove i))) a ^ (m i + 1))
        r μ := by
  have hG : ∀ i : Fin (n + 2), ctLet v D (ctSig r μ a.succ)
      (if i.val = j.val + 1 then 23 else 20 + (ord (j.succ.predAbove i)).val, 0) =
        TrivSqZeroExt.inl ((1 : Fin (n + 2) → ℂ) i • seCtVertex ord j r μ i) := by
    intro i
    have h1 : seCtVertex ord j r μ i = matL v (ctSig r μ a.succ)
        (if i.val = j.val + 1 then 23 else 20 + (ord (j.succ.predAbove i)).val) := by
      unfold seCtVertex
      split_ifs
      · simp [matL, ctSig]
      · have h := (ord (j.succ.predAbove i)).isLt
        simp only [matL, ctSig, show ¬ 20 + (ord (j.succ.predAbove i)).val < 10 by omega,
          show ¬ 20 + (ord (j.succ.predAbove i)).val < 20 by omega,
          show 20 + (ord (j.succ.predAbove i)).val ≠ 24 by omega,
          show 20 + (ord (j.succ.predAbove i)).val ≠ 23 by omega, ite_false]
        rw [dite_eq_left (by omega)]
        congr 2
        exact Fin.ext (by simp)
    rw [h1, Pi.one_apply, one_smul]
    simp only [ctLet]
    rfl
  have hP : ∀ i : Fin (n + 1), ctLet v D (ctSig r μ a.succ)
      (10 + num (j.predAbove i), if i.val ≤ j.val then (1 : ℤ) else -1) =
        seCtProp (seCtCoeff j i) (v (num (j.predAbove i))) a := by
    intro i
    have hs : (if i.val ≤ j.val then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> decide
    have h1 : matL v (ctSig r μ a.succ) (10 + num (j.predAbove i)) =
        sdUnitNumerator (v (num (j.predAbove i))) := by
      have := hnum (j.predAbove i)
      simp only [matL, sdUnitNumerator, show ¬ 10 + num (j.predAbove i) < 10 by omega,
        show 10 + num (j.predAbove i) < 20 by omega, ite_true, ite_false, Nat.add_sub_cancel_left]
    have h2 : ctSig r μ a.succ 24 = a.succ := rfl
    simp only [ctLet, hs, h1, h2, Nat.add_sub_cancel_left, hD]
    unfold seCtProp
    dsimp only
    refine TrivSqZeroExt.ext rfl ?_
    generalize sdUnitNumerator (v (num (j.predAbove i))) = N
    generalize (dotV (v (num (j.predAbove i))) (v (num (j.predAbove i))) + 1)⁻¹ = x
    change (((if i.val ≤ j.val then (1 : ℤ) else -1 : ℤ) : ℂ) / 2 * x ^ 2) •
      (N * gamma a.succ * N) = -(seCtCoeff j i • (x • N * gamma a.succ * x • N))
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul]
    congr 1
    unfold seCtCoeff
    split_ifs <;> push_cast <;> ring
  unfold ctWord seCtLine
  dsimp only
  rw [List.map_cons, List.prod_cons, hG, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_reverse, List.map_ofFn]
  congr 4
  funext i
  simp only [Function.comp_def, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hP]
  rw [hG]

private theorem ctWord_not_mem (hL : L ≤ 3) (hnum : ∀ i, num i < 10) :
    24 ∉ (ctWord ord j num m).map (·.1) := by
  have h1 : ∀ i : Fin (n + 2),
      24 ≠ if i.val = j.val + 1 then 23 else 20 + (ord (j.succ.predAbove i)).val := by
    intro i
    have h := (ord (j.succ.predAbove i)).isLt
    split_ifs <;> omega
  simp only [ctWord, List.map_cons, List.mem_cons, List.mem_map, List.mem_flatten,
    List.mem_reverse, List.mem_ofFn, not_or, not_exists, not_and]
  refine ⟨h1 _, ?_⟩
  rintro x ⟨l, ⟨i, rfl⟩, hx⟩ h
  rcases List.mem_append.1 hx with hx | hx
  · rw [List.eq_of_mem_replicate hx] at h
    have := hnum (j.predAbove i)
    simp only at h
    omega
  · rw [List.mem_singleton.1 hx] at h
    exact h1 _ h.symm

private theorem ctItems_ms (x : ℕ) (ms : List ℕ) (w : List (ℕ × ℤ)) :
    ∀ y ∈ ctItemsW x ms w ++ ctItemsV x ms (w.map (·.1)), y.2.1 = ms := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨t, -, hy⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> rfl
  · simp only [ctItemsV, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rfl

private theorem ctPauli_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (V : ι → Fin 4 → SeSpinMatrix) (W : ι → Fin 3 → Fin 4 → SeSpinMatrix) :
    seCovPauliValue (fun μ => ∑ r ∈ s, c r • V r μ) (fun a μ => ∑ r ∈ s, c r • W r a μ) =
      ∑ r ∈ s, c r * seCovPauliValue (V r) (W r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := seCovPauliValue_linear 0 0 0 0 0 0
    simp only [zero_smul, add_zero, zero_mul] at h
    simpa using h
  | insert r s hr ih =>
    have h := seCovPauliValue_linear (c r) 1 (V r) (fun μ => ∑ r ∈ s, c r • V r μ) (W r)
      fun a μ => ∑ r ∈ s, c r • W r a μ
    simp only [one_smul, one_mul, ih] at h
    simpa only [Finset.sum_insert hr] using h

/-- **The soft Pauli trace of a skeleton as a sum over words.** -/
theorem ctTrace_eq_items (h9 : v 9 = sdUnitRestMomentum) (hL : L ≤ 3) {ph : List ℕ}
    (hph : CtPh L ph) (hnum : ∀ i, num i < 10)
    (hD : ∀ i, D (num i) = dotV (v (num i)) (v (num i)) + 1) :
    96 * seCtTrace ord j 1
        (fun i a => seCtProp (seCtCoeff j i) (v (num (j.predAbove i))) a ^ (m i + 1)) =
      ctKap D (ctWord ord j num m) *
        ((ctItems ph (ctWord ord j num m)).map (ctVal v D)).sum := by
  have h24 := ctWord_not_mem ord j num m hL hnum
  have hp := ctWord_prod v D ord j num m hL hnum hD
  set w := ctWord ord j num m
  have hc : ∀ (a : Fin 3) (μ : Fin 4), seCtContract ord j 1
      (fun i => seCtProp (seCtCoeff j i) (v (num (j.predAbove i))) a ^ (m i + 1)) μ =
        ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
          (w.map (ctLet v D (ctSig r μ a.succ))).prod := by
    intro a μ
    simp only [hp]
    rfl
  have hfst : ∀ (f : (Fin L → Fin 4) → ℂ) (x : (Fin L → Fin 4) → SeCtDual),
      (∑ r, f r • x r).fst = ∑ r, f r • (x r).fst := fun f x =>
    (map_sum (TrivSqZeroExt.fstHom ℂ SeSpinMatrix SeSpinMatrix).toLinearMap _ _)
  have hsnd : ∀ (f : (Fin L → Fin 4) → ℂ) (x : (Fin L → Fin 4) → SeCtDual),
      (∑ r, f r • x r).snd = ∑ r, f r • (x r).snd := fun f x =>
    (map_sum (TrivSqZeroExt.sndHom SeSpinMatrix SeSpinMatrix).toAddMonoidHom _ _)
  have hL : 96 * seCtTrace ord j 1
        (fun i a => seCtProp (seCtCoeff j i) (v (num (j.predAbove i))) a ^ (m i + 1)) =
      ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) * (ctKap D w *
        ∑ μ, sdTraceMetricSign μ * ((∑ a : Fin 3, ctF v D w (ctSig r μ a.succ)) +
          18 * (prodL v (ctSig r μ 0) ([19, 23, 19] ++ w.map (·.1))).trace)) := by
    unfold seCtTrace
    simp only [hc, hfst, hsnd]
    rw [ctPauli_sum Finset.univ (fun r : Fin L → Fin 4 => ∏ c, sdTraceMetricSign (r c))
      (fun r μ => ((w.map (ctLet v D (ctSig r μ (Fin.succ 0)))).prod).fst)
      (fun r a μ => ((w.map (ctLet v D (ctSig r μ a.succ))).prod).snd), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, ctPauli_point v D h9 w h24]
  have h1 : ((ctItemsW 24 (24 :: 23 :: ph) w ++
      ctItemsV 24 (24 :: 23 :: ph) (w.map fun p : ℕ × ℤ => p.1)).map
      (ctVal v D)).sum = ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        ∑ μ, sdTraceMetricSign μ * ∑ ν, sdTraceMetricSign ν * ctF v D w (ctSig r μ ν) := by
    rw [ctVal_sum v D (24 :: 23 :: ph) _ (ctItems_ms 24 _ w), (hph _).2]
    simp only [ctF, ctPt_ms v D _ (24 :: 23 :: ph) [] w 24]
  have h2 : ((ctItemsW 9 (23 :: ph) w ++ ctItemsV 9 (23 :: ph) (w.map fun p : ℕ × ℤ => p.1) ++
      [([], 23 :: ph, 18, [19, 23, 19] ++ w.map fun p : ℕ × ℤ => p.1)]).map (ctVal v D)).sum =
      ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        ∑ μ, sdTraceMetricSign μ * (ctF v D w (ctSig r μ 0) +
          18 * (prodL v (ctSig r μ 0) ([19, 23, 19] ++ w.map fun p : ℕ × ℤ => p.1)).trace) := by
    rw [ctVal_sum v D (23 :: ph) _ fun x hx =>
      (List.mem_append.1 hx).elim (ctItems_ms 9 _ w x)
        fun h => by rw [List.mem_singleton.1 h], (hph _).1]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [List.map_append, List.sum_append, ctItems_nine v D h9 (ctSig r μ 0) rfl _ [] w]
    simp [ctF, ctPt]
  unfold ctItems
  rw [hL, List.map_append, List.sum_append, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm]
  congr 2
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fin.sum_univ_succ (fun ν => sdTraceMetricSign ν * ctF v D w (ctSig r μ ν))]
  have hs : ∀ a : Fin 3, sdTraceMetricSign a.succ = 1 := fun a => by
    simp [sdTraceMetricSign]
  have h0 : sdTraceMetricSign 0 = -1 := by simp [sdTraceMetricSign]
  simp only [hs, h0, one_mul]
  ring

end QED.ThreeLoopE.SetETrace

end
