/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRowsPoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The sum of the four graphs

The reduced coefficients of the graphs, in both orders of the two photons, add up to the
coefficients of the complete density. The common denominator is cleared once and the integer
coefficients of the eleven functions are compared.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Rows

/-- The coefficient with the two variables exchanged. -/
def flip (q : Ratio) : Ratio :=
  ⟨q.top.map fun r => (r.1 * (-1) ^ q.pows 5, r.2.2, r.2.1), q.den,
    ![q.pows 1, q.pows 0, q.pows 3, q.pows 2, q.pows 4, q.pows 5, 0]⟩

theorem flip_eval {q : Ratio} (h : q.pows 6 = 0) (s t : ℝ) :
    (flip q).eval s t = q.eval t s := by
  have hs : ((flip q).top.map fun r => (r.1 : ℝ) * s ^ r.2.1 * t ^ r.2.2).sum =
      (-1) ^ q.pows 5 * (q.top.map fun r => (r.1 : ℝ) * t ^ r.2.1 * s ^ r.2.2).sum := by
    simp only [flip, List.map_map]
    induction q.top with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Function.comp]
      push_cast; ring
  have hp : (t - s) ^ q.pows 5 = (-1) ^ q.pows 5 * (s - t) ^ q.pows 5 := by
    rw [← mul_pow]; congr 1; ring
  have hu : ((-1 : ℝ) ^ q.pows 5) * (-1) ^ q.pows 5 = 1 := by
    rw [← mul_pow]; norm_num
  have h1 : ((-1 : ℝ) ^ q.pows 5) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Ratio.eval, hs, Ratio.eval, hp, h]
  generalize (q.top.map fun r => (r.1 : ℝ) * t ^ r.2.1 * s ^ r.2.2).sum = T
  rw [← mul_div_mul_left T _ h1]
  congr 1
  simp only [flip, Matrix.cons_val, pow_zero, mul_one]
  rw [show t + s + 4 = s + t + 4 by ring]
  linear_combination (-(q.den : ℝ) * (s ^ q.pows 1 * t ^ q.pows 0 * (s + 4) ^ q.pows 3 *
    (t + 4) ^ q.pows 2 * (s + t + 4) ^ q.pows 4 * (s - t) ^ q.pows 5)) * hu

/-- Combinations of the eleven functions. -/
abbrev Mix := List (Fin 11 × Poly₂)

/-- Twice an average in terms of the eleven functions. -/
def mix (i j k : ℤ) : Mix :=
  if (i, j, k) = (0, 0, 0) then [(0, [[2]])] else if (i, j, k) = (1, 0, 0) then [(2, [[2]])] else
  if (i, j, k) = (0, 1, 0) then [(3, [[2]])] else if (i, j, k) = (1, 1, 0) then [(4, [[2]])] else
  if (i, j, k) = (0, 0, 1) then [(6, [[2]])] else if (i, j, k) = (0, 0, 2) then [(7, [[2]])] else
  if (i, j, k) = (-1, 0, 1) then [(0, [[1]]), (1, [[0, -1], [1]]), (5, [[-1]])] else
  if (i, j, k) = (0, -1, 1) then [(0, [[1]]), (1, [[0, 1], [-1]]), (5, [[-1]])] else
  if (i, j, k) = (1, 0, 1) then [(8, [[2]])] else if (i, j, k) = (0, 1, 1) then [(9, [[2]])] else
  if (i, j, k) = (1, 1, 1) then [(10, [[2]])] else []

/-- Twice an average with the photons exchanged in terms of the eleven functions. -/
def mixSwap (i j k : ℤ) : Mix :=
  if (i, j, k) = (0, 0, 0) then [(0, [[2]])] else if (i, j, k) = (1, 0, 0) then [(3, [[2]])] else
  if (i, j, k) = (0, 1, 0) then [(2, [[2]])] else if (i, j, k) = (1, 1, 0) then [(4, [[2]])] else
  if (i, j, k) = (0, 0, 1) then [(6, [[2]])] else if (i, j, k) = (0, 0, 2) then [(7, [[2]])] else
  if (i, j, k) = (-1, 0, 1) then [(0, [[1]]), (1, [[0, 1], [-1]]), (5, [[-1]])] else
  if (i, j, k) = (0, -1, 1) then [(0, [[1]]), (1, [[0, -1], [1]]), (5, [[-1]])] else
  if (i, j, k) = (1, 0, 1) then [(9, [[2]])] else if (i, j, k) = (0, 1, 1) then [(8, [[2]])] else
  if (i, j, k) = (1, 1, 1) then [(10, [[2]])] else []

theorem total_ite {s t : ℝ} {w : Fin 11 → ℝ} {p : Prop} [Decidable p] {a b : Mix} {x y : ℝ}
    (ha : total s t w a = 2 * x) (hb : total s t w b = 2 * y) :
    total s t w (if p then a else b) = 2 * (if p then x else y) := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h, ha]
  · rw [ite_eq_right h, ite_eq_right h, hb]

/-- Add `c` times the terms of one graph over the common denominator. -/
def addGraph (n : ℕ) (m : Fin 7 → ℕ) (c : ℤ) : List ((ℤ × ℤ × ℤ) × Ratio) → Mix → Mix
  | [], a => a
  | r :: l, a => merge (mul₂ [[c]] (clear n m r.2)) (mix r.1.1 r.1.2.1 r.1.2.2)
      (addGraph n m c l a)

/-- Add `c` times the terms of one graph with the photons exchanged. -/
def addSwap (n : ℕ) (m : Fin 7 → ℕ) (c : ℤ) : List ((ℤ × ℤ × ℤ) × Ratio) → Mix → Mix
  | [], a => a
  | r :: l, a => merge (mul₂ [[c]] (clear n m (flip r.2))) (mixSwap r.1.1 r.1.2.1 r.1.2.2)
      (addSwap n m c l a)

/-- Add `c` times the coefficients of the listed functions. -/
def addZip (n : ℕ) (m : Fin 7 → ℕ) (c : ℤ) : List Ratio → List (Fin 11) → Mix → Mix
  | q :: l, k :: h, a => insert₁ k (mul₂ [[c]] (clear n m q)) (addZip n m c l h a)
  | _, _, a => a

theorem total_addGraph {s t : ℝ} (hr : Regular s t) (w : Fin 11 → ℝ) (V : ℤ → ℤ → ℤ → ℝ → ℝ → ℝ)
    (hV : ∀ i j k, total s t w (mix i j k) = 2 * V i j k s t) (n : ℕ) (m : Fin 7 → ℕ) (c : ℤ)
    (a : Mix) : ∀ L : List ((ℤ × ℤ × ℤ) × Ratio), (L.all fun r => fits n m r.2) = true →
    total s t w (addGraph n m c L a) =
      2 * n * base s t m * (c * reduced L V s t) + total s t w a
  | [], _ => by simp [addGraph, reduced]
  | r :: L, hL => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [addGraph, total_merge, val₂_mul, val₂_clear hr hL.1, hV,
      total_addGraph hr w V hV n m c a L hL.2]
    simp only [reduced, List.map_cons, List.sum_cons, val₂, val₁]; ring

theorem total_addSwap {s t : ℝ} (hr : Regular s t) (w : Fin 11 → ℝ) (U : ℤ → ℤ → ℤ → ℝ → ℝ → ℝ)
    (hU : ∀ i j k, total s t w (mixSwap i j k) = 2 * U i j k t s) (n : ℕ) (m : Fin 7 → ℕ) (c : ℤ)
    (a : Mix) : ∀ L : List ((ℤ × ℤ × ℤ) × Ratio),
    (L.all fun r => fits n m (flip r.2) && Nat.beq (r.2.pows 6) 0) = true →
    total s t w (addSwap n m c L a) =
      2 * n * base s t m * (c * reduced L U t s) + total s t w a
  | [], _ => by simp [addSwap, reduced]
  | r :: L, hL => by
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at hL
    rw [addSwap, total_merge, val₂_mul, val₂_clear hr hL.1.1,
      flip_eval (Nat.eq_of_beq_eq_true hL.1.2), hU, total_addSwap hr w U hU n m c a L hL.2]
    simp only [reduced, List.map_cons, List.sum_cons, val₂, val₁]; ring

theorem total_addZip {s t : ℝ} (hr : Regular s t) (w : Fin 11 → ℝ) (n : ℕ) (m : Fin 7 → ℕ)
    (c : ℤ) (a : Mix) : ∀ (L : List Ratio) (h : List (Fin 11)),
    (L.all fun q => fits n m q) = true → total s t w (addZip n m c L h a) =
      n * base s t m * (c * (List.zipWith (fun q v => q.eval s t * v) L (h.map w)).sum) +
        total s t w a
  | [], h, _ => by simp [addZip]
  | q :: L, [], _ => by simp [addZip]
  | q :: L, k :: h, hL => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [addZip, total_insert, val₂_mul, val₂_clear hr hL.1, total_addZip hr w n m c a L h hL.2]
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, val₂, val₁]; ring

/-- Powers in the common denominator of all graphs in both orders. -/
def common : Fin 7 → ℕ := ![1, 1, 2, 2, 1, 2, 0]

/-- The sum of all graphs minus the complete density, over the common denominator. -/
def balance : Mix :=
  addSwap 3 common 2 crossCoefs <| addGraph 3 common 2 cornerCoefs <|
    addSwap 3 common 2 cornerCoefs <| addGraph 3 common 1 ladderCoefs <|
      addSwap 3 common 1 ladderCoefs <| addGraph 3 common 2 selfCoefs <|
        addSwap 3 common 2 selfCoefs <|
          addZip 3 common (-2) totalCoefs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] []

theorem balance_vanish : vanish balance = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Rows

namespace QED.ChainPilot.Twin.Space

open Rows in
/-- The four graphs in both orders of the photons add up to the complete density. -/
theorem combine : Combine := by
  intro s t m f g W p₁ p₂ q₁ q₂ K hs ht hst hm v u V U
  have hr : Regular s t := ⟨hs.ne', ht.ne', by positivity, by positivity, by positivity,
    sub_ne_zero.mpr hst, by positivity⟩
  let w : Fin 11 → ℝ := ![1, 1 / m, f, g, f * g, W, p₁, p₂, q₁, q₂, K]
  have hV : ∀ i j k, total s t w (mix i j k) = 2 * V i j k s t := by
    intro i j k
    simp only [V, table, mix]
    repeat' refine total_ite ?_ ?_
    all_goals simp [total, val₂, val₁, w, v]
    all_goals ring
  have hU : ∀ i j k, total s t w (mixSwap i j k) = 2 * U i j k t s := by
    intro i j k
    simp only [U, table, mixSwap]
    repeat' refine total_ite ?_ ?_
    all_goals simp [total, val₂, val₁, w, u]
    all_goals ring
  have h := total_vanish s t w balance_vanish
  rw [balance, total_addSwap hr w U hU _ _ _ _ _ (by decide +kernel),
    total_addGraph hr w V hV _ _ _ _ _ (by decide +kernel),
    total_addSwap hr w U hU _ _ _ _ _ (by decide +kernel),
    total_addGraph hr w V hV _ _ _ _ _ (by decide +kernel),
    total_addSwap hr w U hU _ _ _ _ _ (by decide +kernel),
    total_addGraph hr w V hV _ _ _ _ _ (by decide +kernel),
    total_addSwap hr w U hU _ _ _ _ _ (by decide +kernel),
    total_addZip hr w _ _ _ _ _ _ (by decide +kernel)] at h
  have hw : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map w =
      [1, 1 / m, f, g, f * g, W, p₁, p₂, q₁, q₂, K] := rfl
  rw [hw] at h
  have hb : (6 : ℝ) * base s t common ≠ 0 := mul_ne_zero (by norm_num) (base_ne hr _)
  apply mul_left_cancel₀ hb
  simp only [total] at h
  push_cast at h
  linear_combination h

end QED.ChainPilot.Twin.Space
end
