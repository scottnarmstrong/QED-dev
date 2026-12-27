/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwo
public import QED.FourLoop.LoopC.LineIdentity
public import QED.FourLoop.LoopC.Link
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the products in four dimensions, before any integration

* `fracV`: a product of two traces divided by its lines, at five complex momenta;
* `sumV`: its sum over the closed loop, a list of open lines and the end of the line;
* `sumV_chords`: **the eight places of the inner photon are the products and the subtracted terms**,
  at each point where no line vanishes.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

/-- A product of two traces divided by its lines, at the momenta `m`. -/
noncomputable def fracV (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (τ : List (Factor Mom) × Term) : ℂ :=
  τ.2.coef * twoWord 4 (fun v w => dotC (vecAt m v) (vecAt m w)) M 1 τ.1 τ.2.word *
    (τ.2.den.map fun n => (lineVal M m n)⁻¹).prod

/-- The sum over the closed loop, the open lines `L` and the end of the line. -/
noncomputable def sumV (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (L : List Term) : ℂ :=
  ((full lU L).map (fracV M m)).sum

section Form

variable (M : ℂ) (m : Fin 5 → Fin 4 → ℂ)

theorem vecAt_add (v w : Mom) : vecAt m (v + w) = vecAt m v + vecAt m w := by
  funext μ
  simp only [vecAt, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem dotC_comm (v w : Fin 4 → ℂ) : dotC v w = dotC w v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem isForm_dotC : IsForm fun v w : Mom => dotC (vecAt m v) (vecAt m w) where
  symm _ _ := dotC_comm _ _
  add v w y := by
    simp only [vecAt_add, dotC, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem isLines_lineVal (h : ∀ n, lineVal M m n ≠ 0) :
    IsLines (fun v w : Mom => dotC (vecAt m v) (vecAt m w)) rU (lineVal M m) where
  four := rfl
  five := rfl
  six := rfl
  seven := rfl
  eight := rfl
  twelve := rfl
  ne := h

end Form

/-! ### Lists -/

theorem sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- The sum over the loops outside. -/
theorem sumV_eq (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (L : List Term) : sumV M m L =
    ((loops lU).map fun a => (L.map fun b => (ends.map fun e => fracV M m
      (a.word, ⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩)).sum
        ).sum).sum := by
  rw [sumV, full, sum_flatMap]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  rw [sum_flatMap]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  rw [List.map_map]
  rfl

/-- Each index of the photons, the external photon and the derivative occurs once in the loop. -/
theorem countF_loops : ∀ a ∈ loops lU, ∀ q, countF q a.word = if q < 5 then 1 else 0 := by
  intro a ha q
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals
    simp only [ix, countF_site, countF_prop, countF_nil, one_idx]
    split_ifs <;> omega

/-- One loop and its lines: a linear identity of the open lines carries over to the products. -/
theorem split_one {M : ℂ} {m : Fin 5 → Fin 4 → ℂ} (h : ∀ n, lineVal M m n ≠ 0)
    (hp : dotC (vecAt m ext) (vecAt m ext) = -1) {a : Term} (ha : a ∈ loops lU) :
    let T (L : List Term) := (L.map fun b => (ends.map fun e => fracV M m (a.word,
      ⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩)).sum).sum
    T (List.ofFn (chord rU)) = T (lineTerms rU) + T (counterTerms rU) := by
  intro T
  let B : Mom → Mom → ℂ := fun v w => dotC (vecAt m v) (vecAt m w)
  obtain ⟨K, hK, h2⟩ := twoWord_eq_sum (S := ⊤) (P := fun _ => True) (d := (4 : ℂ)) (B := B)
    ⟨trivial, fun _ _ _ _ => trivial⟩ (M := M) trivial 1 a.word
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩ fun q => by
      rw [countF_loops a ha]; split_ifs <;> omega
  -- the letters in the place of the outer indices
  have ho (t) (ht : t ∈ K) : Outer t.2 (t.2 4) (t.2 3) ∧ Outer t.2 (t.2 3) (t.2 4) := by
    obtain ⟨-, h3, -, h4⟩ := hK t ht
    have h5 : t.2 5 = .idx 5 := h3 5 (by rw [countF_loops a ha]; simp)
    have e1 (q : ℕ) := h4 [.idx 0, .idx 1, .idx 2, .idx 3, .idx 4] (fun q => by
      rw [countF_loops a ha]
      simp only [count_idx, count_nil]
      split_ifs <;> omega) q
    have e2 := h4 [.idx 0, .idx 1, .idx 2, .idx 3, .idx 4, .idx 5, .idx 5] (fun q => by
      rw [countF_loops a ha]
      simp only [count_idx, count_nil]
      split_ifs <;> omega) 5
    have c (q : ℕ) (z : Letter Mom) (l : List (Letter Mom)) :
        count q (z :: l) = one q z + count q l := by
      rcases z with v | r
      · simp [one]
      · simp [one, add_comm]
    simp only [List.map_cons, List.map_nil, Letter.sub, c, count_nil, h5, one_idx,
      ite_true] at e1 e2
    refine ⟨⟨h5, by omega, fun q => ?_⟩, ⟨h5, by omega, fun q => ?_⟩⟩ <;>
    · have := e1 q; omega
  have key (L : List Term) : T L = a.coef * ([0, 1, 2] ++ a.den |>.map fun n =>
      (lineVal M m n)⁻¹).prod * (K.map fun t => t.1 *
        ((L.map (termVal 4 B (lineVal M m) t.2 (t.2 4) (t.2 3))).sum -
          (L.map (termVal 4 B (lineVal M m) t.2 (t.2 3) (t.2 4))).sum)).sum := by
    have h5 (b : Term) : (ends.map fun e => fracV M m (a.word,
        ⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩)).sum =
        a.coef * ([0, 1, 2] ++ a.den |>.map fun n => (lineVal M m n)⁻¹).prod *
          (K.map fun t => t.1 * (termVal 4 B (lineVal M m) t.2 (t.2 4) (t.2 3) b -
            termVal 4 B (lineVal M m) t.2 (t.2 3) (t.2 4) b)).sum := by
      have h6 (e : Term) : fracV M m (a.word, ⟨a.coef * b.coef * e.coef, b.word ++ e.word,
          [0, 1, 2] ++ a.den ++ b.den⟩) = a.coef * ([0, 1, 2] ++ a.den |>.map fun n =>
            (lineVal M m n)⁻¹).prod * (K.map fun t => t.1 * (e.coef * (b.coef *
              wordTrace 4 B 1 ((b.word ++ e.word).map (Factor.sub t.2)) *
                (b.den.map fun n => (lineVal M m n)⁻¹).prod))).sum := by
        rw [fracV, h2 (b.word ++ e.word)]
        simp only [List.map_append (l₂ := b.den), List.prod_append]
        rw [mul_assoc, mul_assoc, ← List.sum_map_mul_right, ← List.sum_map_mul_left,
          ← List.sum_map_mul_left]
        refine congrArg _ (List.map_congr_left fun t _ => ?_)
        push_cast
        ring
      simp only [ends, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6, add_zero,
        ← mul_add, ← List.sum_map_add]
      refine congrArg _ (congrArg _ (List.map_congr_left fun t _ => ?_))
      simp only [termVal, List.map_append, tail, List.map_cons, List.map_nil, ix,
        Factor.sub, Letter.sub, Int.cast_one, Int.cast_neg]
      ring
    simp only [T, h5]
    rw [List.sum_map_mul_left]
    congr 1
    induction L with
    | nil => simp
    | cons b L ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
      exact congrArg _ (List.map_congr_left fun t _ => by ring)
  rw [key, key, key, ← mul_add, ← List.sum_map_add]
  refine congrArg _ (congrArg _ (List.map_congr_left fun t ht => ?_))
  obtain ⟨o1, o2⟩ := ho t ht
  rw [chords_split (isForm_dotC m) (isLines_lineVal M m h) o1 hp,
    chords_split (isForm_dotC m) (isLines_lineVal M m h) o2 hp]
  ring

/-- **The eight places of the inner photon** are the products and the subtracted terms. -/
theorem sumV_chords {M : ℂ} {m : Fin 5 → Fin 4 → ℂ} (h : ∀ n, lineVal M m n ≠ 0)
    (hp : dotC (vecAt m ext) (vecAt m ext) = -1) :
    sumV M m (List.ofFn (chord rU)) = sumV M m (lineTerms rU) + sumV M m (counterTerms rU) := by
  rw [sumV_eq, sumV_eq, sumV_eq, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun a ha => split_one h hp ha)

end QED.FourLoop.LoopC

end
