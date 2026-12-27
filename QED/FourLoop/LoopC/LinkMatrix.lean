/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwoMatrix
public import QED.FourLoop.LoopC.LinkSplit
import QED.TotalProof.LblWordDirac

/-!
# Group IV(c): the products as matrices

`openVal` is the open line for given values of the indices. The sum `sumV` over the closed loop, a
list of open lines and the end of the line is the sum over the values of the indices of `loopVal`
times `openVal`:

* `sumV_inner`: for lines with an inner photon;
* `sumV_plain`: for lines without an inner photon.
-/

@[expose] public section

open Matrix
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl (gammaE restE numE slashE pauliE)

namespace QED.FourLoop.LoopC

/-- The values of the indices, with the inner photon as the last one. -/
def idxIn (a : Fin 3 → Fin 4) (u ρ ν : Fin 4) (q : ℕ) : Fin 4 := [a 0, a 1, a 2, u, ρ, ν].getD q 0

/-- The three photons between the line and the loop. -/
noncomputable def photV (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) : ℂ :=
  (lineVal M m 0)⁻¹ * (lineVal M m 1)⁻¹ * (lineVal M m 2)⁻¹

/-- **The open line** for the values `i` of the indices. -/
noncomputable def openVal (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (L : List Term) (i : ℕ → Fin 4) : ℂ :=
  (L.map fun b => b.coef * (wordMat 1 m i b.word * pauliE 1 (i 3) (i 4)).trace *
    (b.den.map fun n => (lineVal M m n)⁻¹).prod).sum

/-- The indices of a line with an inner photon. -/
def HasInner (b : Term) : Prop := ∀ q, countF q b.word = if q < 3 then 1 else if q = 5 then 2 else 0

/-- The indices of a line without an inner photon. -/
def HasPlain (b : Term) : Prop := ∀ q, countF q b.word = if q < 3 then 1 else 0

theorem gammaE_rule (μ ν : Fin 4) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ = if μ = ν then -2 else 0 := by
  rw [QED.TotalProof.Lbl.Word.gammaE_anticomm]
  split_ifs
  · rw [neg_smul, ofNat_smul_eq_nsmul]; simp
  · simp

/-! ### Values of the indices -/

/-- A function on six indices as a function of its values. -/
theorem sum_idxIn (g : (ℕ → Fin 4) → ℂ) :
    ∑ i : (Finset.range 5 ∪ {5} : Finset ℕ) → Fin 4,
      g (fun q => if h : q ∈ (Finset.range 5 ∪ {5} : Finset ℕ) then i ⟨q, h⟩ else 0) =
    ∑ a : Fin 3 → Fin 4, ∑ u, ∑ ρ, ∑ ν, g (idxIn a u ρ ν) := by
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun i _ => (fun j : Fin 3 => i ⟨j, by
      have := j.2; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]; omega⟩,
      i ⟨3, by decide⟩, i ⟨4, by decide⟩, i ⟨5, by decide⟩))
    (fun p _ q => idxIn p.1 p.2.1 p.2.2.1 p.2.2.2 q) (by simp) (by simp) ?_ ?_ ?_
  · intro i _
    funext ⟨q, hq⟩
    have : q < 6 := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hq; omega
    interval_cases q <;> rfl
  · rintro ⟨a, u, ρ, ν⟩ _
    refine Prod.ext (funext fun j => ?_) rfl
    fin_cases j <;> rfl
  · intro i _
    congr 1
    funext q
    by_cases hq : q < 6
    · interval_cases q <;> rfl
    · have h1 : q ∉ (Finset.range 5 ∪ {5} : Finset ℕ) := by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]; omega
      rw [dite_eq_right h1, idxIn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]
      rfl

/-- The same for five indices. -/
theorem sum_idxAt (g : (ℕ → Fin 4) → ℂ) :
    ∑ i : (Finset.range 5 ∪ ∅ : Finset ℕ) → Fin 4,
      g (fun q => if h : q ∈ (Finset.range 5 ∪ ∅ : Finset ℕ) then i ⟨q, h⟩ else 0) =
    ∑ a : Fin 3 → Fin 4, ∑ u, ∑ ρ, g (idxAt a u ρ) := by
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun i _ => (fun j : Fin 3 => i ⟨j, by
      have := j.2; simp only [Finset.mem_union, Finset.mem_range]; omega⟩,
      i ⟨3, by decide⟩, i ⟨4, by decide⟩))
    (fun p _ q => idxAt p.1 p.2.1 p.2.2 q) (by simp) (by simp) ?_ ?_ ?_
  · intro i _
    funext ⟨q, hq⟩
    have : q < 5 := by simpa using hq
    interval_cases q <;> rfl
  · rintro ⟨a, u, ρ⟩ _
    refine Prod.ext (funext fun j => ?_) rfl
    fin_cases j <;> rfl
  · intro i _
    congr 1
    funext q
    by_cases hq : q < 5
    · interval_cases q <;> rfl
    · have h1 : q ∉ (Finset.range 5 ∪ ∅ : Finset ℕ) := by simpa using hq
      rw [dite_eq_right h1, idxAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]
      rfl

/-! ### The end of the line -/

variable {M : ℂ} {m : Fin 5 → Fin 4 → ℂ}

theorem vecAt_ext (m : Fin 5 → Fin 4 → ℂ) : vecAt m ext = m 4 := by
  funext μ
  simp [vecAt, ext, Fin.sum_univ_five]

theorem wordMat_append (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (w w' : List (Factor Mom)) :
    wordMat M m i (w ++ w') = wordMat M m i w * wordMat M m i w' := by
  rw [wordMat, List.map_append, List.prod_append]; rfl

/-- The two words at the end of the line are the projector. -/
theorem sum_ends (h4 : m 4 = restE 1) (i : ℕ → Fin 4) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (ends.map fun e => (e.coef : ℂ) * (X * wordMat 1 m i e.word).trace).sum =
      (X * pauliE 1 (i 3) (i 4)).trace := by
  have h (p q : ℕ) : wordMat 1 m i [.prop ext, ix p, ix q, .prop ext] =
      numE 1 (restE 1) * (gammaE (i p) * gammaE (i q)) * numE 1 (restE 1) := by
    have e : factorMat gammaE 1 (vecAt m) i (.prop ext) = numE 1 (restE 1) := by
      simp only [factorMat, vecAt_ext, h4, numE, slashE, Complex.ofReal_one]
    simp only [wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, e, mul_one]
    simp only [ix, factorMat, letterMat, mul_assoc]
  simp only [ends, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, pauliE, mul_sub,
    sub_mul, trace_sub, Int.cast_one, Int.cast_neg, add_zero]
  ring

theorem countF_ends : ∀ e ∈ ends, ∀ q, countF q e.word = if q = 3 ∨ q = 4 then 1 else 0 := by
  intro e he q
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp only [ix, countF_site, countF_prop, countF_nil, one_idx]
    split_ifs <;> omega

/-- The loop does not contain the index of the inner photon. -/
theorem loopWord_inner : ∀ a ∈ loops lU, ∀ (b : Fin 3 → Fin 4) (u ρ ν : Fin 4),
    wordMat M m (idxIn b u ρ ν) a.word = wordMat M m (idxAt b u ρ) a.word := by
  intro a ha b u ρ ν
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> rfl

/-! ### The sums over the values of the indices -/

theorem sum_list_comm {ι α : Type*} [Fintype ι] (l : List α) (f : α → ι → ℂ) :
    (l.map fun a => ∑ i, f a i).sum = ∑ i, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- One loop and one line, for sums `S` over the values of the indices. -/
private theorem one_term (h4 : m 4 = restE 1) {ι : Type*} [Fintype ι] (I : ι → ℕ → Fin 4)
    {a b : Term} (h : ∀ e ∈ ends, twoWord 4 (fun v w => dotC (vecAt m v) (vecAt m w)) M 1 a.word
      (b.word ++ e.word) = ∑ i, (wordMat M m (I i) a.word).trace *
        (wordMat 1 m (I i) (b.word ++ e.word)).trace) :
    (ends.map fun e => fracV M m (a.word, ⟨a.coef * b.coef * e.coef, b.word ++ e.word,
      [0, 1, 2] ++ a.den ++ b.den⟩)).sum = photV M m * ∑ i,
        (a.coef * (wordMat M m (I i) a.word).trace * (a.den.map fun n => (lineVal M m n)⁻¹).prod) *
          (b.coef * (wordMat 1 m (I i) b.word * pauliE 1 (I i 3) (I i 4)).trace *
            (b.den.map fun n => (lineVal M m n)⁻¹).prod) := by
  have h1 : (ends.map fun e => fracV M m (a.word, ⟨a.coef * b.coef * e.coef, b.word ++ e.word,
      [0, 1, 2] ++ a.den ++ b.den⟩)).sum = (ends.map fun e => ∑ i, photV M m *
        ((a.coef * (wordMat M m (I i) a.word).trace *
          (a.den.map fun n => (lineVal M m n)⁻¹).prod) * (b.coef *
            (b.den.map fun n => (lineVal M m n)⁻¹).prod) *
              (e.coef * (wordMat 1 m (I i) b.word * wordMat 1 m (I i) e.word).trace))).sum := by
    refine congrArg _ (List.map_congr_left fun e he => ?_)
    rw [fracV, h e he, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wordMat_append, photV, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]
    push_cast
    ring
  rw [h1, sum_list_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.sum_map_mul_left, List.sum_map_mul_left, sum_ends h4]
  ring

/-- The sum over loops and lines. -/
private theorem sum_terms {ι : Type*} [Fintype ι] (I : ι → ℕ → Fin 4) (L : List Term) :
    ((loops lU).map fun a => (L.map fun b => photV M m * ∑ i,
      (a.coef * (wordMat M m (I i) a.word).trace * (a.den.map fun n => (lineVal M m n)⁻¹).prod) *
        (b.coef * (wordMat 1 m (I i) b.word * pauliE 1 (I i 3) (I i 4)).trace *
          (b.den.map fun n => (lineVal M m n)⁻¹).prod)).sum).sum =
      photV M m * ∑ i, loopVal M m (I i) * openVal M m L (I i) := by
  simp only [List.sum_map_mul_left, sum_list_comm, loopVal, openVal, List.sum_map_mul_right]

/-- **Lines with an inner photon.** -/
theorem sumV_inner (h4 : m 4 = restE 1) {L : List Term} (hL : ∀ b ∈ L, HasInner b) :
    sumV M m L = photV M m * ∑ a, ∑ u, ∑ ρ, loopVal M m (idxAt a u ρ) *
      ∑ ν, openVal M m L (idxIn a u ρ ν) := by
  let I (p : (Fin 3 → Fin 4) × Fin 4 × Fin 4 × Fin 4) := idxIn p.1 p.2.1 p.2.2.1 p.2.2.2
  have h1 : sumV M m L = photV M m * ∑ p, loopVal M m (I p) * openVal M m L (I p) := by
    rw [sumV_eq, ← sum_terms]
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    refine congrArg _ (List.map_congr_left fun b hb => ?_)
    refine one_term h4 I fun e he => ?_
    have h2 := sum_trace_mul_trace gammaE_rule (vecAt m) M 1 (l := a.word)
      (w := b.word ++ e.word) (Q := Finset.range 5) (P := {5})
      (fun q => by rw [countF_loops a ha]; simp only [Finset.mem_range])
      (fun q => by
        rw [countF_append, hL b hb, countF_ends e he]
        simp only [Finset.mem_range, Finset.mem_singleton]
        split_ifs <;> omega)
    refine h2.symm.trans ?_
    have h3 := sum_idxIn fun i => (wordMat M m i a.word).trace *
      (wordMat 1 m i (b.word ++ e.word)).trace
    refine h3.trans ?_
    simp only [I, Fintype.sum_prod_type]
  have h2 (a : Fin 3 → Fin 4) (u ρ ν : Fin 4) :
      loopVal M m (idxIn a u ρ ν) = loopVal M m (idxAt a u ρ) := by
    unfold loopVal
    exact congrArg _ (List.map_congr_left fun b hb => by rw [loopWord_inner b hb])
  rw [h1]
  simp only [I, Fintype.sum_prod_type, h2, Finset.mul_sum]

/-- **Lines without an inner photon.** -/
theorem sumV_plain (h4 : m 4 = restE 1) {L : List Term} (hL : ∀ b ∈ L, HasPlain b) :
    sumV M m L = photV M m * ∑ a, ∑ u, ∑ ρ, loopVal M m (idxAt a u ρ) *
      openVal M m L (idxAt a u ρ) := by
  let I (p : (Fin 3 → Fin 4) × Fin 4 × Fin 4) := idxAt p.1 p.2.1 p.2.2
  have h1 : sumV M m L = photV M m * ∑ p, loopVal M m (I p) * openVal M m L (I p) := by
    rw [sumV_eq, ← sum_terms]
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    refine congrArg _ (List.map_congr_left fun b hb => ?_)
    refine one_term h4 I fun e he => ?_
    have h2 := sum_trace_mul_trace gammaE_rule (vecAt m) M 1 (l := a.word)
      (w := b.word ++ e.word) (Q := Finset.range 5) (P := ∅)
      (fun q => by rw [countF_loops a ha]; simp only [Finset.mem_range])
      (fun q => by
        rw [countF_append, hL b hb, countF_ends e he]
        simp only [Finset.mem_range, Finset.notMem_empty, ite_false]
        split_ifs <;> omega)
    refine h2.symm.trans ?_
    have h3 := sum_idxAt fun i => (wordMat M m i a.word).trace *
      (wordMat 1 m i (b.word ++ e.word)).trace
    refine h3.trans ?_
    simp only [I, Fintype.sum_prod_type]
  rw [h1]
  simp only [I, Fintype.sum_prod_type]

end QED.FourLoop.LoopC

end
