/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexPanelData
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for polynomials on `[0, 1]` by lists of integers

The interval is divided into `s` pieces. On the piece with the number `t` the polynomial is written
in the variable `y` with `x = (2 t + 1 + y) / (2 s)`, `|y| ≤ 1`, and bounded by its coefficients.
All functions are meant for `decide +kernel`. The file also has the value of a list at an integer,
and the bound for the coefficients of a product.
-/

@[expose] public section

open Polynomial Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.Quadrature.EndRow

/-! ### Lists as polynomials -/

/-- The polynomial of a list. -/
noncomputable def lpoly (l : List ℤ) : ℤ[X] := l.foldr (fun c P => C c + X * P) 0

/-- The value of a list at an integer. -/
def lval (x : ℤ) (l : List ℤ) : ℤ := List.rec 0 (fun c _ ih => Int.add c (Int.mul x ih)) l

/-- The sum of the absolute values. -/
def norm1 (l : List ℤ) : ℕ := List.rec 0 (fun c _ ih => Nat.add c.natAbs ih) l

theorem lpoly_cons (c : ℤ) (l : List ℤ) : lpoly (c :: l) = C c + X * lpoly l := rfl

theorem lval_eq (x : ℤ) : ∀ l, lval x l = (lpoly l).eval x
  | [] => by simp [lval, lpoly]
  | c :: l => by
    have h : lval x (c :: l) = c + x * lval x l := rfl
    rw [h, lval_eq x l, lpoly_cons]
    simp

theorem aeval_lpoly (x : ℝ) : ∀ l, aeval x (lpoly l) = ev l x
  | [] => by simp [lpoly, ev_nil]
  | c :: l => by
    rw [lpoly_cons, map_add, map_mul, aeval_lpoly x l, ev_cons]
    simp

theorem norm1_cons (c : ℤ) (l : List ℤ) : norm1 (c :: l) = c.natAbs + norm1 l := rfl

/-- The coefficients of a product. -/
theorem coeff_lpoly_mul_le {q : ℤ[X]} {m : ℤ} (hq : ∀ k, |q.coeff k| ≤ m) : ∀ (l : List ℤ) (k : ℕ),
    |(lpoly l * q).coeff k| ≤ norm1 l * m
  | [], k => by simp [lpoly, norm1]
  | c :: l, k => by
    have hm : 0 ≤ m := (abs_nonneg _).trans (hq 0)
    have h1 : |(X * (lpoly l * q)).coeff k| ≤ norm1 l * m := by
      rcases k with _ | k
      · simp only [mul_coeff_zero, coeff_X_zero, zero_mul, abs_zero]
        positivity
      · rw [coeff_X_mul]
        exact coeff_lpoly_mul_le hq l k
    rw [lpoly_cons, add_mul, mul_assoc, coeff_add, coeff_C_mul, norm1_cons]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    push_cast
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hq k) (abs_nonneg _)) h1

theorem abs_ev_le {y : ℝ} (hy : |y| ≤ 1) : ∀ l, |ev l y| ≤ norm1 l
  | [] => by simp [ev_nil, norm1]
  | c :: l => by
    rw [ev_cons, norm1_cons]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    push_cast
    exact add_le_add (Nat.cast_natAbs (α := ℝ) c ▸ (by simp))
        ((mul_le_of_le_one_left (abs_nonneg _) hy).trans (abs_ev_le hy l))

/-- A lower bound on `[-1, 1]`. -/
def low (l : List ℤ) : ℕ := List.rec 0 (fun c l _ => (Int.sub c (Int.ofNat (norm1 l))).toNat) l

theorem low_le {y : ℝ} (hy : |y| ≤ 1) (l : List ℤ) (h : 0 < low l) : (low l : ℝ) ≤ ev l y := by
  rcases l with _ | ⟨c, l⟩
  · exact absurd h (lt_irrefl 0)
  · have e : low (c :: l) = (c - (norm1 l : ℤ)).toNat := rfl
    rw [e] at h ⊢
    have h1 : (((c - (norm1 l : ℤ)).toNat : ℤ) : ℝ) = ((c - (norm1 l : ℤ) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [Int.cast_natCast] at h1
    rw [h1, ev_cons]
    push_cast
    have h2 := abs_ev_le hy l
    have h3 : |y * ev l y| ≤ norm1 l := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans h2
    linarith [(abs_le.1 h3).1]

/-! ### Sums and products of lists -/

/-- The sum. -/
def ladd (a b : List ℤ) : List ℤ := List.rec (fun b => b) (fun x a ih b =>
  List.rec (x :: a) (fun y b _ => Int.add x y :: ih b) b) a b

/-- The product with a number. -/
def lscale (c : ℤ) (l : List ℤ) : List ℤ := l.map (Int.mul c)

theorem ev_ladd (x : ℝ) : ∀ a b, ev (ladd a b) x = ev a x + ev b x
  | [], b => by simp [ladd, ev_nil]
  | c :: a, [] => by
    have : ladd (c :: a) [] = c :: a := rfl
    rw [this, ev_nil, add_zero]
  | c :: a, d :: b => by
    have : ladd (c :: a) (d :: b) = (c + d) :: ladd a b := rfl
    rw [this, ev_cons, ev_cons, ev_cons, ev_ladd x a b]
    push_cast
    ring

theorem ev_lscale (c : ℤ) (x : ℝ) : ∀ l, ev (lscale c l) x = c * ev l x
  | [] => by simp [lscale, ev_nil]
  | d :: l => by
    have : lscale c (d :: l) = (c * d) :: lscale c l := rfl
    rw [this, ev_cons, ev_cons, ev_lscale c x l]
    push_cast
    ring

/-- The product. -/
def lmul (a b : List ℤ) : List ℤ := List.rec [] (fun c _ ih => ladd (lscale c b) (0 :: ih)) a

theorem ev_lmul (x : ℝ) (b : List ℤ) : ∀ a, ev (lmul a b) x = ev a x * ev b x
  | [] => by simp [lmul, ev_nil]
  | c :: a => by
    have : lmul (c :: a) b = ladd (lscale c b) (0 :: lmul a b) := rfl
    rw [this, ev_ladd, ev_lscale, ev_cons, ev_lmul x b a, ev_cons]
    push_cast
    ring

/-- Two lists give the same polynomial. -/
def same (a b : List ℤ) : Bool := Nat.beq (norm1 (ladd a (lscale (-1) b))) 0

theorem ev_eq_of_same {a b : List ℤ} (h : same a b = true) {x : ℝ} (hx : |x| ≤ 1) :
    ev a x = ev b x := by
  have h1 := abs_ev_le hx (ladd a (lscale (-1) b))
  rw [Nat.eq_of_beq_eq_true h, ev_ladd, ev_lscale] at h1
  have h2 := abs_nonpos_iff.1 (h1.trans_eq Nat.cast_zero)
  push_cast at h2
  linarith

/-! ### The polynomial on a piece -/

/-- The coefficients in `y` of `m ^ d l((u + y) / m)`. -/
def homL (u : ℤ) (m : ℕ) (l : List ℤ) (d : ℕ) : List ℤ := List.rec (fun _ => []) (fun c _ ih d =>
  (fun r => ladd (ladd [Int.mul c (Int.ofNat (Nat.pow m d))] (lscale u r)) (0 :: r))
    (ih (Nat.sub d 1))) l d

theorem ev_homL {m : ℕ} (hm : 0 < m) (u : ℤ) (y : ℝ) : ∀ (l : List ℤ) (d : ℕ), l.length ≤ d + 1 →
    ev (homL u m l d) y = m ^ d * ev l ((u + y) / m)
  | [], _, _ => by simp [homL, ev_nil]
  | c :: l, d, h => by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have e : homL u m (c :: l) d = ladd (ladd [c * ((m ^ d : ℕ) : ℤ)]
      (lscale u (homL u m l (d - 1)))) (0 :: homL u m l (d - 1)) := rfl
    rw [e, ev_ladd, ev_ladd, ev_lscale, ev_cons, ev_cons, ev_nil, ev_cons]
    push_cast
    rcases d with _ | d
    · obtain rfl : l = [] := by simpa using h
      simp [homL, ev_nil]
    · rw [Nat.add_sub_cancel, ev_homL hm u y l d (by simpa using h)]
      field_simp
      ring

/-- Each point of `[0, 1]` lies in one of the pieces. -/
theorem exists_piece {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ t < s, ∃ y : ℝ, |y| ≤ 1 ∧ x = (((2 * t + 1 : ℕ) : ℤ) + y) / ((2 * s : ℕ) : ℝ) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have key (t : ℕ) (h1 : (t : ℝ) ≤ x * s) (h2 : x * s ≤ t + 1) :
      ∃ y : ℝ, |y| ≤ 1 ∧ x = (((2 * t + 1 : ℕ) : ℤ) + y) / ((2 * s : ℕ) : ℝ) := by
    refine ⟨2 * (x * s) - (2 * t + 1), abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    push_cast
    field_simp
    ring
  by_cases h : x = 1
  · refine ⟨s - 1, by omega, key _ ?_ ?_⟩ <;>
    · rw [h, one_mul, Nat.cast_sub hs]
      simp
  · have h1 : x < 1 := lt_of_le_of_ne hx1 h
    have h0 : 0 ≤ x * s := by positivity
    refine ⟨⌊x * s⌋₊, (Nat.floor_lt h0).2 (by nlinarith), key _ (Nat.floor_le h0)
      (Nat.lt_floor_add_one _).le⟩

/-- A test for all numbers below `n`. -/
def allB (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i ih => and (f i) ih) n

theorem allB_get {f : ℕ → Bool} : ∀ {n : ℕ}, allB n f = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (by omega)
  | n + 1, h, i, hi => by
    have h' : (f n && allB n f) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact allB_get h'.2 i h1
    · exact h'.1

/-- The polynomial is at least `v` on `[0, 1]`. -/
def lowTest (s v : ℕ) (l : List ℤ) : Bool := and (and (Nat.blt 0 s) (Nat.blt 0 v)) (allB s fun t =>
  Nat.ble (Nat.mul v (Nat.pow (Nat.mul 2 s) l.length))
    (low (homL (Int.ofNat (Nat.add (Nat.mul 2 t) 1)) (Nat.mul 2 s) l l.length)))

theorem le_of_lowTest {s v : ℕ} {l : List ℤ} (h : lowTest s v l = true) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : (v : ℝ) ≤ ev l x := by
  rw [lowTest, Bool.and_eq_true, Bool.and_eq_true] at h
  have hs : 0 < s := Nat.le_of_ble_eq_true h.1.1
  have hv : 0 < v := Nat.le_of_ble_eq_true h.1.2
  obtain ⟨t, ht, y, hy, e⟩ := exists_piece hs hx hx1
  have h1 : v * (2 * s) ^ l.length ≤ low (homL ((2 * t + 1 : ℕ) : ℤ) (2 * s) l l.length) :=
    Nat.le_of_ble_eq_true (allB_get h.2 t ht)
  have h2 := low_le hy _ (lt_of_lt_of_le (by positivity) h1)
  rw [ev_homL (by omega) _ _ _ _ (by omega), ← e] at h2
  have h3 : ((v * (2 * s) ^ l.length : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 h1).trans h2
  have h4 : (0 : ℝ) < ((2 * s : ℕ) : ℝ) ^ l.length := by
    have : 0 < 2 * s := by omega
    positivity
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm] at h3
  exact le_of_mul_le_mul_left h3 h4

end QED.Quadrature.EndRow
end
