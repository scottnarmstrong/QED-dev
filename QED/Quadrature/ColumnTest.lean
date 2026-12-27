/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ColumnDisc
public import QED.Quadrature.ColumnSystem
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer tests for a sum of columns on a chain of discs

The columns are polynomials with integer coefficients. A scale `2 ^ (-p)` of a column is a factor of
its unknown coefficient `x c`, so it does not occur here: the errors `E c` are natural numbers, in
units of the column.

* `NearCols.step`: over a path in one disc.
* `NearCols.join`: to the next disc, also with linear relations between the coefficients.
* `NearCols.row`: a linear condition at an end gives an equation for the coefficients.
* `SysD.le_bound`, `SysD.form`: the linear system for the coefficients.
-/

@[expose] public section

open Finset

namespace QED.Quadrature.ComplexPanel

/-! ### Sums and tests over a range -/

/-- The sum of `f i` over `i < n`. -/
def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i ih => Nat.add (f i) ih) n

theorem sumN_eq (f : ℕ → ℕ) : ∀ n, sumN n f = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, ← sumN_eq f n]
    exact Nat.add_comm (f n) (sumN n f)

/-- The test of `f i` for all `i < n`. -/
def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i ih => and (f i) ih) n

theorem allN_get {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) : ∀ i < n, f i = true := all_get h

/-- The product of two lists of integers. -/
def dotZ (y m : List ℤ) : ℤ := List.rec (fun _ => 0) (fun a _ ih m =>
  List.rec 0 (fun b m _ => Int.add (Int.mul a b) (ih m)) m) y m

/-- The product of the absolute values of a list of integers with a list of natural numbers. -/
def dotN (y : List ℤ) (m : List ℕ) : ℕ := List.rec (fun _ => 0) (fun a _ ih m =>
  List.rec 0 (fun b m _ => Nat.add (Nat.mul a.natAbs b) (ih m)) m) y m

theorem dotZ_eq : ∀ (y m : List ℤ) (K : ℕ), y.length ≤ K →
    dotZ y m = ∑ k ∈ range K, y.getD k 0 * m.getD k 0
  | [], m, K, _ => by simp [dotZ]
  | a :: y, [], K, _ => by simp [dotZ]
  | a :: y, b :: m, 0, h => absurd h (by simp)
  | a :: y, b :: m, K + 1, h => by
    have e : dotZ (a :: y) (b :: m) = a * b + dotZ y m := rfl
    rw [e, dotZ_eq y m K (by simpa using h), sum_range_succ']
    simp [add_comm]

theorem dotN_eq : ∀ (y : List ℤ) (m : List ℕ) (K : ℕ), y.length ≤ K →
    dotN y m = ∑ k ∈ range K, (y.getD k 0).natAbs * m.getD k 0
  | [], m, K, _ => by simp [dotN]
  | a :: y, [], K, _ => by simp [dotN]
  | a :: y, b :: m, 0, h => absurd h (by simp)
  | a :: y, b :: m, K + 1, h => by
    have e : dotN (a :: y) (b :: m) = a.natAbs * b + dotN y m := rfl
    rw [e, dotN_eq y m K (by simpa using h), sum_range_succ']
    simp [add_comm]

/-! ### The columns -/

/-- **A stored column**: polynomials with integer coefficients on the disc, and the numbers of their
tests. The residual of the row `i` is at most `dn` times the weight on the path. -/
structure Column where
  /-- The widths of the digits are at most `a`. -/
  a : ℕ
  /-- The polynomials. -/
  sol : List (Stair × Stair)
  /-- The width of the digits of the products. -/
  w : ℕ
  /-- The bound for the number of the coefficients of the polynomials. -/
  n : ℕ
  /-- The bound for the number of the coefficients of the residuals. -/
  k : ℕ
  /-- The bounds of the residuals of the equations, as powers of `2`. -/
  E : List ℕ
  /-- The bound of the residuals on the path. -/
  dn : ℕ

/-- The column zero. -/
def Column.zero : Column := ⟨0, [], 1, 0, 0, [], 0⟩

/-- The panel with the functions of a column. The disc and the weights are those of `B`. -/
def Panel.col (B : Panel) (c : Column) : Panel := { B with p := 0, a := c.a, sol := c.sol }

/-- **The tests of a column** on a path in the disc. -/
structure Column.Passed (B : Panel) (S : List RowD) (N : ℕ) (L : List Leg) (c : Column) : Prop where
  len : Nat.beq c.sol.length N = true
  sol : solTest c.a c.n c.sol = true
  rows : ∀ i < N, rowTest (B.col c) c.w c.n c.k (c.E.getD i 0)
    ⟨Int.add B.α.re (Int.mul B.η.re (Int.ofNat (Nat.pow 2 c.w))),
      Int.add B.α.im (Int.mul B.η.im (Int.ofNat (Nat.pow 2 c.w)))⟩ (c.sol.map (kval c.w))
    (kslope c.w (c.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true
  rest : ∀ l ∈ L, restTest (B.col c) S c.k c.dn 1 c.E l = true

/-- Each point of a segment is in one of the pieces. -/
theorem exists_piece {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ t < s, x ∈ Set.Icc (-1 + 2 * t / s : ℝ) (-1 + 2 * (t + 1 : ℕ) / s) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set y : ℝ := (x + 1) * s / 2 with hy
  have hy0 : 0 ≤ y := by
    rw [hy]; exact div_nonneg (mul_nonneg (by linarith) hsR.le) (by norm_num)
  have hyx : x = -1 + 2 * y / s := by rw [hy]; field_simp; ring
  have key (t : ℕ) (h1 : (t : ℝ) ≤ y) (h2 : y ≤ (t + 1 : ℕ)) :
      x ∈ Set.Icc (-1 + 2 * t / s : ℝ) (-1 + 2 * (t + 1 : ℕ) / s) := by
    rw [hyx]
    constructor <;> gcongr
  by_cases h : y < s
  · exact ⟨⌊y⌋₊, (Nat.floor_lt hy0).2 h, key _ (Nat.floor_le hy0) (by
      push_cast; exact (Nat.lt_floor_add_one y).le)⟩
  · have hys : y ≤ s := by
      rw [hy, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    refine ⟨s - 1, by omega, key _ ?_ ?_⟩
    · rw [Nat.cast_sub hs]; push_cast; linarith [not_lt.1 h]
    · rwa [Nat.sub_add_cancel hs]

/-- The test of the residuals of the first `N` rows on all pieces of a segment. -/
def restRows (P : Panel) (S : List RowD) (N k dn : ℕ) (E : List ℕ) (l : Leg) : Bool :=
  allN l.s fun t => allN N fun i => restRow P l t k dn 1 (S.getD i ⟨[], []⟩) (P.wt.getD i 0) (E.getD i 0)

/-- **The residuals of a column on a path** from the tests of its equations, which do not depend on the
weights or on the path. The path can also use only the first `N` of the functions. -/
theorem Column.solves_of_rows {B : Panel} {S : List RowD} {N dn : ℕ} {L : List Leg} {c : Column}
    (hs : solTest c.a c.n c.sol = true) (hN : N ≤ c.sol.length)
    (hrow : ∀ i < c.sol.length, rowTest (B.col c) c.w c.n c.k (c.E.getD i 0)
      ⟨Int.add B.α.re (Int.mul B.η.re (Int.ofNat (Nat.pow 2 c.w))),
        Int.add B.α.im (Int.mul B.η.im (Int.ofNat (Nat.pow 2 c.w)))⟩ (c.sol.map (kval c.w))
      (kslope c.w (c.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true)
    (hrest : ∀ l ∈ L, restRows (B.col c) S N c.k dn c.E l = true)
    (hm : 0 < B.m) (hL : ∀ l ∈ L, l.side = true) :
    Solves' B S N L (B.col c).fnC (B.col c).derC dn := by
  intro l hl x hx i hi hne
  have h1 := hL l hl
  simp only [Leg.side, Bool.and_eq_true] at h1
  obtain ⟨⟨hq, hs0⟩, -, hin⟩ := h1
  replace hq : 0 < l.q := Nat.le_of_ble_eq_true hq
  replace hs0 : 0 < l.s := Nat.le_of_ble_eq_true hs0
  obtain ⟨t, ht, hxt⟩ := exists_piece hs0 hx
  have h2 := allN_get (allN_get (hrest l hl) t ht) i hi
  have key := rest_le (P := B.col c) (S := S) (l := l) (w := c.w) (n := c.n) (k := c.k)
    (dn := dn) (dd := 1) (E := c.E) hs hm hq hs0 one_pos hin hrow (hi.trans_le hN) h2 hxt hx hne
  rwa [Nat.cast_one, div_one] at key

/-- **The residuals of a tested column.** -/
theorem Column.Passed.solves {B : Panel} {S : List RowD} {N : ℕ} {L : List Leg} {c : Column}
    (H : c.Passed B S N L) (hm : 0 < B.m) (hL : ∀ l ∈ L, l.side = true) :
    Solves' B S N L (B.col c).fnC (B.col c).derC c.dn := by
  have hlen : c.sol.length = N := Nat.eq_of_beq_eq_true H.len
  exact c.solves_of_rows H.sol hlen.ge (fun i hi => H.rows i (hlen ▸ hi))
    (fun l hl => by rw [← hlen]; exact H.rest l hl) hm hL

/-- All tests of a column in one number. The equations can also be tested in parts, with
`rowsTest_get`. -/
def Column.test (B : Panel) (S : List RowD) (N : ℕ) (L : List Leg) (c : Column) : Bool :=
  and (and (Nat.beq c.sol.length N) (solTest c.a c.n c.sol))
    (and (rowsTest (B.col c) S c.w c.n c.k c.E 0 N)
      (List.rec true (fun l _ ih => and (restTest (B.col c) S c.k c.dn 1 c.E l) ih) L))

theorem Column.passed {B : Panel} {S : List RowD} {N : ℕ} {L : List Leg} {c : Column}
    (h : c.test B S N L = true) : c.Passed B S N L := by
  simp only [Column.test, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨h1, h2, fun i hi => rowsTest_get (P := B.col c) h3 i (Nat.zero_le i) (by omega), ?_⟩
  have key : ∀ L : List Leg, (List.rec true (fun l _ ih =>
      and (restTest (B.col c) S c.k c.dn 1 c.E l) ih) L : Bool) = true →
        ∀ l ∈ L, restTest (B.col c) S c.k c.dn 1 c.E l = true := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih =>
      intro h l' hl'
      have h' : (restTest (B.col c) S c.k c.dn 1 c.E l && (List.rec true (fun l _ ih =>
        and (restTest (B.col c) S c.k c.dn 1 c.E l) ih) L : Bool)) = true := h
      rw [Bool.and_eq_true] at h'
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact h'.1
      · exact ih h'.2 l' hl'
  exact key L h4

/-- The point `c / q` of the disc. -/
noncomputable def pnt (c : P2 ℤ) (q : ℕ) : ℂ := (c.re + c.im * Complex.I) / q

/-- **The solution is a sum of stored columns** with the coefficients `x c`, up to the errors `E c`
times the weights. -/
def NearCols (B : Panel) (N : ℕ) (Cs : List Column) (Z : ℕ → ℂ → ℂ) (x : ℕ → ℝ) (z : ℂ)
    (E : List ℕ) : Prop :=
  AtCols B N Cs.length Z x (fun c => (B.col (Cs.getD c .zero)).fnC) z (fun c => E.getD c 0)

/-! ### The step over a path -/

/-- The exponential of `2 G / Y` is at most `fn / fd`. -/
def expTest (G Y fn fd : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow 2719 (Nat.mul 2 G)) (Nat.pow fd Y))
    (Nat.mul (Nat.pow fn Y) (Nat.pow 1000 (Nat.mul 2 G)))

theorem expTest_le {G Y fn fd : ℕ} (hY : 0 < Y) (hd : 0 < fd) (h : expTest G Y fn fd = true) :
    Real.exp (2 * G / Y) ≤ fn / fd := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hdR : (0 : ℝ) < fd := by exact_mod_cast hd
  have h1 : (2719 : ℝ) ^ (2 * G) * fd ^ Y ≤ fn ^ Y * 1000 ^ (2 * G) := by
    exact_mod_cast Nat.le_of_ble_eq_true h
  refine le_of_pow_le_pow_left₀ hY.ne' (by positivity) ?_
  calc Real.exp (2 * G / Y) ^ Y = Real.exp 1 ^ (2 * G) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; field_simp
    _ ≤ (2719 / 1000) ^ (2 * G) := pow_le_pow_left₀ (Real.exp_pos 1).le
        (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ (fn / fd) ^ Y := by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact h1

/-- **The tests of a path**, the same for all columns: from the point `c₀ / q₀` to the point
`c₁ / q₁`, with the growth at most `fn / fd`. -/
def pathTest (B : Panel) (L : List Leg) (c₀ c₁ : P2 ℤ) (q₀ q₁ Y fn fd : ℕ) : Bool :=
  and (and (and (Nat.ble 1 B.m) (Nat.ble 1 Y)) (and (Nat.ble 1 q₀) (Nat.ble 1 q₁)))
    (and (Nat.ble 1 fd) (and (chain c₁ q₁ L c₀ q₀) (expTest (growthSum L) Y fn fd)))

/-- The new errors: `fn / fd * (E + 2 len dn) ≤ E'` for each of the `C` columns. -/
def stepErrs (len fn fd C : ℕ) (dn E E' : List ℕ) : Bool :=
  allN C fun c => Nat.ble
    (Nat.mul fn (Nat.add (E.getD c 0) (Nat.mul (Nat.mul 2 len) (dn.getD c 0))))
    (Nat.mul fd (E'.getD c 0))

/-- **The step over a path in the disc for a sum of columns**, with the residuals as hypothesis. -/
theorem NearCols.step_of_solves {B : Panel} {S : List RowD} {N Y fn fd : ℕ} {L : List Leg}
    {c₀ c₁ : P2 ℤ} {q₀ q₁ : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ}
    (dn E' : List ℕ) (h : NearCols B N Cs Z x (pnt c₀ q₀) E) (hZ : SolvesOn B S N L Z)
    (hp : pathTest B L c₀ c₁ q₀ q₁ Y fn fd = true)
    (hL : ∀ l ∈ L, l.side = true ∧ growTest B S N Y l = true)
    (hr : ∀ c < Cs.length, Solves' B S N L (B.col (Cs.getD c .zero)).fnC
      (B.col (Cs.getD c .zero)).derC (dn.getD c 0 : ℕ))
    (hE : stepErrs L.length fn fd Cs.length dn E E' = true) :
    NearCols B N Cs Z x (pnt c₁ q₁) E' := by
  simp only [pathTest, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hm, hY⟩, hq₀, hq₁⟩, hd, hc, hf⟩ := hp
  replace hm : 0 < B.m := Nat.le_of_ble_eq_true hm
  replace hY : 0 < Y := Nat.le_of_ble_eq_true hY
  replace hd : 0 < fd := Nat.le_of_ble_eq_true hd
  have hdR : (0 : ℝ) < fd := by exact_mod_cast hd
  refine AtCols.path (S := S) (Y := Y) (L := L) (c₀ := c₀) (c₁ := c₁) (q₀ := q₀) (q₁ := q₁)
    (A' := fun c => (B.col (Cs.getD c .zero)).derC) (ρ := fun c => (dn.getD c 0 : ℕ))
    hm hY (Nat.le_of_ble_eq_true hq₀) (Nat.le_of_ble_eq_true hq₁) hL hc hZ
    (fun c _ i z => Panel.hasDerivAt_fnC _ i z) (fun c _ => Nat.cast_nonneg _)
    (fun c _ => Nat.cast_nonneg _) hr (fun c hc => ?_) h
  have h1 : (fn : ℝ) * (E.getD c 0 + 2 * L.length * dn.getD c 0) ≤ fd * E'.getD c 0 := by
    exact_mod_cast Nat.le_of_ble_eq_true (allN_get hE c hc)
  refine (mul_le_mul_of_nonneg_right (expTest_le hY hd hf) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hdR, mul_comm _ (fd : ℝ)]
  exact h1

/-- **The step over a path in the disc for a sum of columns.** -/
theorem NearCols.step {B : Panel} {S : List RowD} {N Y fn fd : ℕ} {L : List Leg} {c₀ c₁ : P2 ℤ}
    {q₀ q₁ : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {E : List ℕ} (E' : List ℕ)
    (h : NearCols B N Cs Z x (pnt c₀ q₀) E) (hZ : SolvesOn B S N L Z)
    (hp : pathTest B L c₀ c₁ q₀ q₁ Y fn fd = true)
    (hL : ∀ l ∈ L, l.side = true ∧ growTest B S N Y l = true)
    (hCs : ∀ c ∈ Cs, c.Passed B S N L)
    (hE : stepErrs L.length fn fd Cs.length (Cs.map Column.dn) E E' = true) :
    NearCols B N Cs Z x (pnt c₁ q₁) E' := by
  have hm : 0 < B.m := by
    simp only [pathTest, Bool.and_eq_true] at hp
    exact Nat.le_of_ble_eq_true hp.1.1.1
  refine h.step_of_solves (S := S) (Cs.map Column.dn) E' hZ hp hL (fun c hc => ?_) hE
  have e1 : Cs.getD c .zero = Cs[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  have e2 : (Cs.map Column.dn).getD c 0 = (Cs.getD c .zero).dn := by
    rw [e1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc]; rfl
  rw [e2]
  refine (hCs _ ?_).solves hm fun l hl => (hL l hl).1
  rw [e1]
  exact List.getElem_mem hc

/-! ### The step to the next disc -/

/-- The point `u` of the first disc is the point `u'` of the second one. -/
def meetAt (B B' : Panel) (u u' : ℤ) : Bool :=
  and (and (Nat.ble 1 B.m) (Nat.ble 1 B'.m)) (and
    (decide ((B.α.re + B.η.re * u) * B'.m = (B'.α.re + B'.η.re * u') * B.m))
    (decide ((B.α.im + B.η.im * u) * B'.m = (B'.α.im + B'.η.im * u') * B.m)))

theorem pnt_int (u : ℤ) : pnt ⟨u, 0⟩ 1 = u := by simp [pnt]

theorem meetAt_eq {B B' : Panel} {u u' : ℤ} (h : meetAt B B' u u' = true) :
    B.ptC (pnt ⟨u, 0⟩ 1) = B'.ptC (pnt ⟨u', 0⟩ 1) := by
  simp only [meetAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have m1 : (B.m : ℂ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true h1)
  have m2 : (B'.m : ℂ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true h2)
  have h3' : ((B.α.re : ℂ) + B.η.re * u) * B'.m = (B'.α.re + B'.η.re * u') * B.m := by
    exact_mod_cast h3
  have h4' : ((B.α.im : ℂ) + B.η.im * u) * B'.m = (B'.α.im + B'.η.im * u') * B.m := by
    exact_mod_cast h4
  rw [Panel.ptC, Panel.ptC, pnt_int, pnt_int, div_eq_div_iff m1 m2]
  linear_combination h3' + Complex.I * h4'

/-- The value of a column at an integer point, a pair of integers. -/
def Column.at (c : Column) (u : ℤ) (i : ℕ) : P2 ℤ :=
  ⟨stairVal u (c.sol.getD i ([], [])).1, stairVal u (c.sol.getD i ([], [])).2⟩

theorem Column.fnC_at (B : Panel) (c : Column) (u : ℤ) (i : ℕ) :
    (B.col c).fnC i (pnt ⟨u, 0⟩ 1) = (c.at u i).re + (c.at u i).im * Complex.I := by
  have h := fn_int (B.col c) i u
  rw [← Panel.fnC_ofReal] at h
  rw [pnt_int, ← Complex.ofReal_intCast, h]
  simp [Panel.col, P2.toC, Column.at]

/-- The numbers of the change of the columns at a join. The relation `k` is
`∑ c, x c * μ k c = 0` up to `∑ c, |x c| * η k c`; the vector `Q k / 2 ^ t` belongs to it, and `q k` is
its size in units of the new weights. `ε c` is the jump of the column `c`, and `X / Y` the largest
quotient of the weights. The lists `μ` and `η` have one entry for each column. -/
structure JoinD where
  /-- The number of the relations. -/
  K : ℕ
  /-- The coefficients of the relations, for each column. -/
  μ : List (List ℤ)
  /-- The errors of the relations, for each column. -/
  η : List (List ℕ)
  /-- The scale of the vectors. -/
  t : ℕ
  /-- The vectors of the relations. -/
  Q : List (List ℤ)
  /-- The sizes of the vectors. -/
  q : List ℕ
  /-- The jumps of the columns. -/
  ε : List ℕ
  /-- The numerator of the quotient of the weights. -/
  X : ℕ
  /-- The denominator of the quotient of the weights. -/
  Y : ℕ

namespace JoinD
variable (J : JoinD)

/-- The combination of the vectors that is taken from the function `i` of a column with the relation
coefficients `m`. -/
def shift (i : ℕ) (m : List ℤ) : ℤ := List.rec (fun _ => 0) (fun v _ ih m =>
  List.rec 0 (fun b m _ => Int.add (Int.mul b (v.getD i 0)) (ih m)) m) J.Q m

/-- The test of the change of the function `i` of one column. -/
def jumpTest (w' : List ℕ) (u u' : ℤ) (c c' : Column) (m : List ℤ) (e i : ℕ) : Bool :=
  let A := c.at u i
  let A' := c'.at u' i
  Nat.ble (Nat.add
    (Int.sub (Int.mul (Int.ofNat (Nat.pow 2 J.t)) (Int.sub A.re A'.re)) (J.shift i m)).natAbs
    (Nat.mul (Nat.pow 2 J.t) (Int.sub A.im A'.im).natAbs))
    (Nat.mul (Nat.pow 2 J.t) (Nat.mul (w'.getD i 0) e))

/-- The tests of the vectors and of the weights. -/
def sideTest (N : ℕ) (w w' : List ℕ) : Bool :=
  and (and (Nat.ble 1 J.Y) (Nat.ble J.Q.length J.K)) (and
    (allN J.K fun k => allN N fun i =>
      Nat.ble ((J.Q.getD k []).getD i 0).natAbs (Nat.mul (w'.getD i 0) (J.q.getD k 0)))
    (allN N fun i => Nat.ble (Nat.mul J.Y (w.getD i 0)) (Nat.mul J.X (w'.getD i 0))))

/-- The test of the new error of the column `c`. -/
def errTest (e e' c : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.pow 2 J.t) (Nat.mul J.X e)) (Nat.mul J.Y (Nat.add
    (sumN J.K fun k => Nat.mul (J.q.getD k 0) ((J.η.getD c []).getD k 0))
    (Nat.mul (Nat.pow 2 J.t) (J.ε.getD c 0)))))
    (Nat.mul (Nat.pow 2 J.t) (Nat.mul J.Y e'))

theorem shift_eq (i : ℕ) (m : List ℤ) (hK : J.Q.length ≤ J.K) :
    J.shift i m = ∑ k ∈ range J.K, m.getD k 0 * (J.Q.getD k []).getD i 0 := by
  have key : ∀ (Q : List (List ℤ)) (m : List ℤ) (K : ℕ), Q.length ≤ K →
      (List.rec (fun _ => 0) (fun v _ ih m => List.rec 0 (fun b m _ =>
        Int.add (Int.mul b (v.getD i 0)) (ih m)) m) Q m : ℤ) =
        ∑ k ∈ range K, m.getD k 0 * (Q.getD k []).getD i 0 := by
    intro Q
    induction Q with
    | nil => intro m K _; simp
    | cons v Q ih =>
      intro m K hK
      rcases m with _ | ⟨b, m⟩
      · simp
      rcases K with _ | K
      · simp at hK
      rw [sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih m K (by simpa using hK), add_comm]
      rfl
  exact key J.Q m J.K hK

end JoinD

/-- **The step to the next disc for a sum of columns.** -/
theorem NearCols.join {B B' : Panel} {N : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    {u : ℤ} {E : List ℕ} (h : NearCols B N Cs Z x (pnt ⟨u, 0⟩ 1) E) (Cs' : List Column) (u' : ℤ)
    (E' : List ℕ) (J : JoinD) (hm : meetAt B B' u u' = true)
    (hrel : ∀ k < J.K, |∑ c ∈ range Cs.length, x c * ((J.μ.getD c []).getD k 0 : ℤ)| ≤
      ∑ c ∈ range Cs.length, |x c| * ((J.η.getD c []).getD k 0 : ℕ))
    (hlen : Nat.beq Cs'.length Cs.length = true) (hside : J.sideTest N B.wt B'.wt = true)
    (hjump : ∀ c < Cs.length, allN N (J.jumpTest B'.wt u u' (Cs.getD c .zero) (Cs'.getD c .zero)
      (J.μ.getD c []) (J.ε.getD c 0)) = true)
    (herr : allN Cs.length (fun c => J.errTest (E.getD c 0) (E'.getD c 0) c) = true) :
    NearCols B' N Cs' Z x (pnt ⟨u', 0⟩ 1) E' := by
  simp only [JoinD.sideTest, Bool.and_eq_true] at hside
  obtain ⟨⟨hY, hK⟩, hQ, hw⟩ := hside
  replace hY : 0 < J.Y := Nat.le_of_ble_eq_true hY
  replace hK := Nat.le_of_ble_eq_true hK
  have hYR : (0 : ℝ) < J.Y := by exact_mod_cast hY
  have ht : (0 : ℝ) < 2 ^ J.t := by positivity
  rw [NearCols, Nat.eq_of_beq_eq_true hlen]
  refine AtCols.join (P := B) (A := fun c => (B.col (Cs.getD c .zero)).fnC)
    (E := fun c => (E.getD c 0 : ℕ)) (K := J.K) h (meetAt_eq hm)
    (μ := fun k c => ((J.μ.getD c []).getD k 0 : ℤ)) (η := fun k c => ((J.η.getD c []).getD k 0 : ℕ))
    hrel (Q := fun k i => (((J.Q.getD k []).getD i 0 : ℤ) : ℂ) / 2 ^ J.t)
    (q := fun k => (J.q.getD k 0 : ℕ) / 2 ^ J.t) (fun k hk i hi => ?_) (ε := fun c => (J.ε.getD c 0 : ℕ))
    (fun c hc i hi => ?_) (Λ := J.X / J.Y) (fun i hi => ?_) (fun c _ => Nat.cast_nonneg _)
    (fun c hc => ?_)
  · have h1 : (((J.Q.getD k []).getD i 0).natAbs : ℝ) ≤ B'.wt.getD i 0 * J.q.getD k 0 := by
      exact_mod_cast Nat.le_of_ble_eq_true (allN_get (allN_get hQ k hk) i hi)
    rw [norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_intCast, ← Int.cast_abs,
      ← Nat.cast_natAbs, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 ht.le
  · have h1 := Nat.le_of_ble_eq_true (allN_get (hjump c hc) i hi)
    rw [Column.fnC_at, Column.fnC_at]
    set A := (Cs.getD c .zero).at u i
    set A' := (Cs'.getD c .zero).at u' i
    rw [J.shift_eq i _ hK] at h1
    set s : ℤ := ∑ k ∈ range J.K, (J.μ.getD c []).getD k 0 * (J.Q.getD k []).getD i 0 with hs
    have e1 : ∑ k ∈ range J.K, ((((J.μ.getD c []).getD k 0 : ℤ) : ℝ) : ℂ) *
        ((((J.Q.getD k []).getD i 0 : ℤ) : ℂ) / 2 ^ J.t) = (s : ℂ) / 2 ^ J.t := by
      rw [hs, Int.cast_sum, sum_div]
      refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    have h2 : ((2 ^ J.t * (A.re - A'.re) - s).natAbs + 2 ^ J.t * (A.im - A'.im).natAbs : ℕ) ≤
        2 ^ J.t * (B'.wt.getD i 0 * J.ε.getD c 0) := by
      have e : ((2 ^ J.t : ℕ) : ℤ) = 2 ^ J.t := by push_cast; rfl
      rw [← e]; exact h1
    have h3 : |(((2 : ℤ) ^ J.t * (A.re - A'.re) - s : ℤ) : ℝ)| + 2 ^ J.t * |((A.im - A'.im : ℤ) : ℝ)| ≤
        2 ^ J.t * (B'.wt.getD i 0 * J.ε.getD c 0) := by
      rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
      exact_mod_cast h2
    have e2 : (A.re : ℂ) + A.im * Complex.I - (A'.re + A'.im * Complex.I + (s : ℂ) / 2 ^ J.t) =
        ((((2 : ℤ) ^ J.t * (A.re - A'.re) - s : ℤ) : ℝ) +
          ((2 ^ J.t * ((A.im - A'.im : ℤ) : ℝ) : ℝ)) * Complex.I) / 2 ^ J.t := by
      have : (2 : ℂ) ^ J.t ≠ 0 := pow_ne_zero _ two_ne_zero
      push_cast
      field_simp
      ring
    rw [e1, e2, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ ht]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    linarith
  · have h1 : (J.Y : ℝ) * B.wt.getD i 0 ≤ J.X * B'.wt.getD i 0 := by
      exact_mod_cast Nat.le_of_ble_eq_true (allN_get hw i hi)
    rw [div_mul_eq_mul_div, le_div_iff₀ hYR]
    linarith
  · have h1 := Nat.le_of_ble_eq_true (allN_get herr c hc)
    rw [sumN_eq] at h1
    have h2 : (2 : ℝ) ^ J.t * (J.X * E.getD c 0) + J.Y *
        (∑ k ∈ range J.K, (J.q.getD k 0 : ℝ) * (J.η.getD c []).getD k 0 + 2 ^ J.t * J.ε.getD c 0) ≤
          2 ^ J.t * (J.Y * E'.getD c 0) := by exact_mod_cast h1
    have e1 : ∑ k ∈ range J.K, (J.q.getD k 0 : ℝ) / 2 ^ J.t * (J.η.getD c []).getD k 0 =
        (∑ k ∈ range J.K, (J.q.getD k 0 : ℝ) * (J.η.getD c []).getD k 0) / 2 ^ J.t := by
      rw [sum_div]; exact sum_congr rfl fun k _ => by ring
    simp only [e1]
    set s : ℝ := ∑ k ∈ range J.K, (J.q.getD k 0 : ℝ) * (J.η.getD c []).getD k 0
    have h3 : 0 < 2 ^ J.t * (J.Y : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc 2 ^ J.t * (J.Y : ℝ) * (J.X / J.Y * E.getD c 0 + s / 2 ^ J.t + J.ε.getD c 0) =
        2 ^ J.t * (J.X * E.getD c 0) + J.Y * (s + 2 ^ J.t * J.ε.getD c 0) := by field_simp; ring
      _ ≤ _ := h2
      _ = _ := by ring

end QED.Quadrature.ComplexPanel
end
