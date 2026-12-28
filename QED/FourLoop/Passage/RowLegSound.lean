/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The test of one component

The program computes the value of a polynomial with integer coefficients at `2 ^ w`. If the test is
true, then all coefficients of the polynomial are small, and the first ones vanish.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)
open QED.Quadrature.Residual (test test_sound)

noncomputable section

/-! ### Lists -/

theorem at'_eq {α : Type} (d : α) : ∀ (l : List α) (j : ℕ), at' d l j = l.getD j d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => at'_eq d l j

theorem dropL_eq {α : Type} : ∀ (k : ℕ) (l : List α), dropL k l = l.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: l => dropL_eq k l

theorem getD_drop {α : Type} (d : α) (l : List α) (k j : ℕ) :
    (l.drop k).getD j d = l.getD (k + j) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem sum_sub {R α : Type} [CommRing R] (f g : α → R) : ∀ l : List α,
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, ← sum_sub f g l]; ring

/-- A sum over two lists as a sum over the second one, if the terms for the missing elements of the
first one vanish. -/
theorem sum_zip {R α : Type} [CommRing R] (g : α → R) (d : α) (hd : g d = 0) :
    ∀ (us : List α) (zs : List R), ((us.zip zs).map fun x => g x.1 * x.2).sum =
      ∑ c ∈ range zs.length, g (us.getD c d) * zs.getD c 0
  | [], zs => by simp [hd]
  | _ :: _, [] => by simp
  | u :: us, z :: zs => by
    rw [List.length_cons, sum_range_succ', List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_zip g d hd us zs, add_comm]
    simp

/-! ### Sums of products -/

/-- What a program with the four numbers `p`, `n`, `s`, `t` computes: `p - n` grows by `x`, and
`s - t` by `y`. -/
def Adds (f : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool) (x y : ℤ) : Prop :=
  ∀ p n s t c, f p n s t c = true → ∃ p' n' s' t', c p' n' s' t' = true ∧
    (p' : ℤ) - n' = p - n + x ∧ (s' : ℤ) - t' = s - t + y

theorem adds_conv : ∀ (us : List ℕ) (zs : List ℤ), Adds (conv us zs)
    ((us.zip zs).map fun x => (x.1 : ℤ) * x.2).sum ((us.zip zs).map fun x => x.2).sum
  | [], _ => fun p n s t _ h => ⟨p, n, s, t, h, by simp, by simp⟩
  | _ :: _, [] => fun p n s t _ h => ⟨p, n, s, t, h, by simp, by simp⟩
  | u :: us, .ofNat k :: zs => fun p n s t c h => by
    replace h : bindN (p + u * k) (fun p => bindN (s + k) fun s => conv us zs p n s t c) = true := h
    rw [bindN_eq, bindN_eq] at h
    obtain ⟨p', n', s', t', h1, h2, h3⟩ := adds_conv us zs _ _ _ _ c h
    refine ⟨p', n', s', t', h1, h2.trans ?_, h3.trans ?_⟩ <;>
    · simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast]
      push_cast; ring
  | u :: us, .negSucc k :: zs => fun p n s t c h => by
    replace h : bindN k.succ (fun k => bindN (n + u * k) fun n => bindN (t + k) fun t =>
      conv us zs p n s t c) = true := h
    rw [bindN_eq, bindN_eq, bindN_eq] at h
    obtain ⟨p', n', s', t', h1, h2, h3⟩ := adds_conv us zs _ _ _ _ c h
    refine ⟨p', n', s', t', h1, h2.trans ?_, h3.trans ?_⟩ <;>
    · simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Int.negSucc_eq]
      push_cast; ring

/-- The wide numbers for the power `t` of the logarithm and the order `n`, or `low`. -/
def num (low : ℕ) (u : List (List ℕ)) (t n : ℕ) : ℕ := (u.getD t []).getD n low

/-- The values from the wide numbers. -/
def valsOf (ms : List ℕ) (u : List (List ℕ)) : List (List ℕ × List ℕ) :=
  u.map fun us => (us, us.map fun x => slopeL x ms x)

theorem logOf_valsOf (ms : List ℕ) (u : List (List ℕ)) (t : ℕ) : logOf t (valsOf ms u) =
    (u.getD t [], (u.getD t []).map fun x => slopeL x ms x) := by
  rw [logOf, at'_eq, valsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases u[t]? <;> rfl

/-- The sum of the products for one function, minus the offsets. -/
theorem conv_sound (low : ℕ) (us : List ℕ) (b : ℕ) (zs : List ℤ) : ∃ x y, Adds
    (conv (dropL b us) zs) x y ∧ x - low * y =
      ∑ c ∈ range zs.length, ((us.getD (b + c) low : ℤ) - low) * zs.getD c 0 := by
  refine ⟨_, _, adds_conv _ _, ?_⟩
  have h := sum_zip (fun u : ℕ => (u : ℤ) - low) low (sub_self _) (us.drop b) zs
  simp only [getD_drop] at h
  rw [dropL_eq, ← h, ← List.sum_map_mul_left, sum_sub]
  congr 1
  exact List.map_congr_left fun x _ => by ring

theorem conv_sound_slope (low : ℕ) (ms : List ℕ) (us : List ℕ) (b : ℕ) (zs : List ℤ) :
    ∃ x y, Adds (conv (dropL b (us.map fun x => slopeL x ms x)) zs) x y ∧
      x - slopeL low ms low * y = ∑ c ∈ range zs.length,
        ((slopeL (us.getD (b + c) low) ms (us.getD (b + c) low) : ℤ) - slopeL low ms low) *
          zs.getD c 0 := by
  refine ⟨_, _, adds_conv _ _, ?_⟩
  have h := sum_zip (fun u : ℕ => (slopeL u ms u : ℤ) - slopeL low ms low) low (sub_self _)
    (us.drop b) zs
  simp only [getD_drop] at h
  rw [dropL_eq, ← h, ← List.map_drop, ← List.sum_map_mul_left, sum_sub]
  rw [List.zip_map_left, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => by simp only [Function.comp, Prod.map]; simp; ring

theorem Adds.add {f g : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool} {x y x' y' : ℤ}
    (hf : Adds f x y) (hg : Adds g x' y') :
    Adds (fun p n s t c => f p n s t fun p n s t => g p n s t c) (x + x') (y + y') := by
  intro p n s t c h
  obtain ⟨p₁, n₁, s₁, t₁, h1, h2, h3⟩ := hf _ _ _ _ _ h
  obtain ⟨p₂, n₂, s₂, t₂, h4, h5, h6⟩ := hg _ _ _ _ _ h1
  exact ⟨p₂, n₂, s₂, t₂, h4, by linear_combination h5 + h2, by linear_combination h6 + h3⟩

/-- The sum over the entries of a column. The entries are given with the wide numbers of their
functions. -/
theorem sumK_sound (low : ℕ) (ms : List ℕ) (b t : ℕ) :
    ∀ r : List (List (List ℕ) × List ℤ), ∃ x y,
      Adds (sumK b t (r.map fun e => (valsOf ms e.1, e.2))) x y ∧ x - low * y =
        (r.map fun e => ∑ c ∈ range e.2.length, ((num low e.1 t (b + c) : ℤ) - low) *
          e.2.getD c 0).sum
  | [] => ⟨0, 0, fun p n s t _ h => ⟨p, n, s, t, h, by simp, by simp⟩, by simp⟩
  | e :: r => by
    obtain ⟨x, y, h1, h2⟩ := conv_sound low (e.1.getD t []) b e.2
    obtain ⟨x', y', h3, h4⟩ := sumK_sound low ms b t r
    refine ⟨x + x', y + y', ?_, ?_⟩
    · have h5 := h1.add h3
      intro p n s t' c h
      refine h5 p n s t' c ?_
      have h6 : sumK b t ((e :: r).map fun e => (valsOf ms e.1, e.2)) p n s t' c =
        conv (dropL b (logOf t (valsOf ms e.1)).1) e.2 p n s t' (fun p n s t' =>
          sumK b t (r.map fun e => (valsOf ms e.1, e.2)) p n s t' c) := rfl
      rw [h6, logOf_valsOf] at h
      exact h
    · rw [List.map_cons, List.sum_cons, ← h4]
      simp only [num]
      rw [← h2]
      ring

/-! ### The component -/

/-- The value which the test of one component examines. -/
def compVal (low : ℕ) (ms : List ℕ) (B : ℤ) (hs gs ls : List ℤ) (u : List (List ℕ))
    (r : List (List (List ℕ) × List ℤ)) (t b : ℕ) : ℤ :=
  ∑ c ∈ range hs.length, ((slopeL (num low u t (b + c)) ms (num low u t (b + c)) : ℤ) -
      slopeL low ms low) * hs.getD c 0 +
    ∑ c ∈ range gs.length, ((num low u t (b + c) : ℤ) - low) * gs.getD c 0 +
    ∑ c ∈ range ls.length, ((num low u (t + 1) (b + c) : ℤ) - low) * ls.getD c 0 +
    B * (r.map fun e => ∑ c ∈ range e.2.length, ((num low e.1 t (b + c) : ℤ) - low) *
      e.2.getD c 0).sum

theorem comp_sound {P : Par} {ms : List ℕ} {hs gs ls : List ℤ} {u : List (List ℕ)}
    {r : List (List (List ℕ) × List ℤ)} {κ e t b : ℕ} (hl : P.lowS = slopeL P.low ms P.low)
    (h : comp P hs gs ls (valsOf ms u) (r.map fun e => (valsOf ms e.1, e.2)) κ e t b = true) :
    ∃ p n : ℕ, test P.w κ P.n e p n = true ∧
      (p : ℤ) - n = compVal P.low ms ((P.bp : ℤ) - P.bn) hs gs ls u r t b := by
  unfold comp at h
  simp only [logOf_valsOf] at h
  obtain ⟨x₁, y₁, a1, e1⟩ := conv_sound_slope P.low ms (u.getD t []) b hs
  obtain ⟨x₂, y₂, a2, e2⟩ := conv_sound P.low (u.getD t []) b gs
  obtain ⟨x₃, y₃, a3, e3⟩ := conv_sound P.low (u.getD (t + 1) []) b ls
  obtain ⟨x₄, y₄, a4, e4⟩ := sumK_sound P.low ms b t r
  obtain ⟨p₁, n₁, s₁, t₁, h, h11, h12⟩ := a1 _ _ _ _ _ h
  obtain ⟨p₂, n₂, s₂, t₂, h, h21, h22⟩ := (a2.add a3) _ _ _ _ _ h
  obtain ⟨p₃, n₃, s₃, t₃, h, h31, h32⟩ := a4 _ _ _ _ _ h
  simp only [bindN_eq] at h
  refine ⟨_, _, h, ?_⟩
  simp only [compVal, num]
  simp only [num] at e4
  rw [← e1, ← e2, ← e3, ← e4, hl]
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  simp only [Nat.cast_zero, sub_zero, zero_add] at h11 h12 h21 h22 h31 h32
  linear_combination h11 - (slopeL P.low ms P.low : ℤ) * h12 + h21 - (P.low : ℤ) * h22 +
    ((P.bp : ℤ) - P.bn) * (h31 - (P.low : ℤ) * h32)

end

end QED.FourLoop.Passage.Leg
