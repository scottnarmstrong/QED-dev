/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualShift
public import QED.Quadrature.LinearSystem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Error propagation over a regular panel

For a linear system with coefficients given as lists of integers, `rateAll` bounds the weighted row
sums of the matrix on an interval that is cut into equal pieces, together with a lower bound of the
common denominator. With the test of the residual this gives `panel_forward`: an error `e` at the
left end point of a panel becomes at most `exp (Λ (b - a)) (e + d (b - a))` at the right end point.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset Set

noncomputable section

/-- The weighted sum of the norms of the shifted entries of one row, for the common length `n`. -/
def rowSum (n : ℕ) (A H : ℤ) (m : ℕ) (l : List (List ℤ)) (w : List ℕ) : ℕ :=
  List.rec (fun _ => 0) (fun p _ ih w => List.rec 0 (fun v w _ => Nat.add
    (Nat.mul (Nat.mul (Nat.pow m (Nat.sub n p.length)) (norm1 (shift A H m p))) v) (ih w)) w) l w

/-- The entries of the row are not longer than `n`. -/
def short (n : ℕ) (l : List (List ℤ)) : Bool :=
  List.rec true (fun p _ ih => and (Nat.ble p.length n) ih) l

/-- The bound of all rows: `y * rowSum ≤ x * w_i * s`. -/
def rowsBound (n : ℕ) (A H : ℤ) (m s x y : ℕ) (w : List ℕ) (G : List (List (List ℤ))) :
    List ℕ → Bool :=
  List.rec (fun _ => true) (fun l _ ih v => List.rec true (fun u v _ => and (and (short n l)
    (Nat.ble (Nat.mul y (rowSum n A H m l w)) (Nat.mul x (Nat.mul u s)))) (ih v)) v) G

/-- The difference of the first coefficient and the sum of the others. -/
def lead (l : List ℤ) : ℕ :=
  List.rec 0 (fun c l _ => Nat.sub c.natAbs (norm1 l)) l

/-- The test on one piece `t = (A + H X) / m`, `|X| ≤ 1`. -/
def rateOne (A H : ℤ) (m δ x y : ℕ) (w : List ℕ) (d : List ℤ) (G : List (List (List ℤ))) : Bool :=
  and (Nat.ble δ (lead (shift A H m d)))
    (rowsBound d.length A H m (lead (shift A H m d)) x y w G w)

/-- **The test of the row sums** on `[A / m, (A + 2 H s) / m]`, cut into `s` pieces. -/
def rateAll (A H : ℤ) (m δ x y : ℕ) (w : List ℕ) (d : List ℤ) (G : List (List (List ℤ))) (s : ℕ) :
    Bool :=
  Nat.rec true (fun k ih => and
    (rateOne (Int.add A (Int.mul H (Int.ofNat (Nat.add (Nat.mul 2 k) 1)))) H m δ x y w d G) ih) s

theorem rowSum_le {n : ℕ} {A H : ℤ} {m : ℕ} (hm : 0 < m) {X : ℝ} (hX : |X| ≤ 1) :
    ∀ {l : List (List ℤ)}, short n l = true → ∀ (w : List ℕ) (N : ℕ),
      ∑ j ∈ range N, m ^ n * |lval (l.getD j []) ((A + H * X) / m)| * (w.getD j 0 : ℝ) ≤
        m * rowSum n A H m l w
  | [], _, w, N => by simp [rowSum]
  | p :: l, h, [], N => by simp [rowSum]
  | p :: l, h, v :: w, 0 => by simp only [range_zero, sum_empty]; positivity
  | p :: l, h, v :: w, N + 1 => by
    have h' : (Nat.ble p.length n && short n l) = true := h
    rw [Bool.and_eq_true] at h'
    have h1 : p.length ≤ n := Nat.le_of_ble_eq_true h'.1
    have ih := rowSum_le (A := A) (H := H) hm hX h'.2 w N
    have hr : rowSum n A H m (p :: l) (v :: w) =
        m ^ (n - p.length) * norm1 (shift A H m p) * v + rowSum n A H m l w := rfl
    rw [sum_range_succ', hr]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    have h2 := congrArg abs (lval_shift (A := A) (H := H) hm X p)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [abs_mul, abs_mul, abs_of_pos hm', abs_of_pos (pow_pos hm' _)] at h2
    have h3 := abs_lval_le (shift A H m p) hX
    have h4 : (m : ℝ) ^ n * |lval p ((A + H * X) / m)| ≤
        m * (m ^ (n - p.length) * norm1 (shift A H m p)) := by
      calc _ = m ^ (n - p.length) * (m ^ p.length * |lval p ((A + H * X) / m)|) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
        _ = m ^ (n - p.length) * (m * |lval (shift A H m p) X|) := by rw [h2]
        _ ≤ m ^ (n - p.length) * (m * norm1 (shift A H m p)) := by gcongr
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) v)
    linarith

theorem rowsBound_get {n : ℕ} {A H : ℤ} {m s x y : ℕ} {w : List ℕ} : ∀ {G : List (List (List ℤ))}
    {v : List ℕ}, rowsBound n A H m s x y w G v = true → ∀ i < v.length,
      short n (G.getD i []) = true ∧
        y * rowSum n A H m (G.getD i []) w ≤ x * (v.getD i 0 * s)
  | [], v, _, i, _ => by simp [short, rowSum]
  | _ :: _, [], _, i, hi => absurd hi (by simp)
  | l :: G, u :: v, h, i, hi => by
    have h' : ((short n l && Nat.ble (y * rowSum n A H m l w) (x * (u * s))) &&
      rowsBound n A H m s x y w G v) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact ⟨h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · simpa using rowsBound_get h'.2 i (by simpa using hi)

theorem lead_le (l : List ℤ) {X : ℝ} (hX : |X| ≤ 1) : (lead l : ℝ) ≤ |lval l X| := by
  rcases l with _ | ⟨c, l⟩
  · simp [lead]
  · have h : lead (c :: l) = c.natAbs - norm1 l := rfl
    rw [h, lval_cons]
    rcases le_total c.natAbs (norm1 l) with h1 | h1
    · rw [Nat.sub_eq_zero_of_le h1]; simp
    · rw [Nat.cast_sub h1]
      have h2 := abs_lval_le l hX
      have h3 : |X * lval l X| ≤ norm1 l := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hX).trans h2
      have h4 := abs_sub_abs_le_abs_sub (c : ℝ) (-(X * lval l X))
      rw [abs_neg, sub_neg_eq_add] at h4
      have h5 : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by simp
      rw [h5]; linarith

theorem rateOne_sound {A H : ℤ} {m δ x y : ℕ} {w : List ℕ} {d : List ℤ}
    {G : List (List (List ℤ))} (hm : 0 < m) (hy : 0 < y) (hδ : 0 < δ)
    (h : rateOne A H m δ x y w d G = true) {X : ℝ} (hX : |X| ≤ 1) :
    m * δ ≤ m ^ d.length * |lval d ((A + H * X) / m)| ∧ ∀ i : Fin w.length,
      ∑ j : Fin w.length, |gmat d G ((A + H * X) / m) i j| * (w.getD j 0 : ℝ) ≤
        x / y * (w.getD i 0 : ℝ) := by
  have h' : (Nat.ble δ (lead (shift A H m d)) &&
    rowsBound d.length A H m (lead (shift A H m d)) x y w G w) = true := h
  rw [Bool.and_eq_true] at h'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  set t := (A + H * X) / m with ht
  have h1 : (δ : ℝ) ≤ lead (shift A H m d) := by exact_mod_cast Nat.le_of_ble_eq_true h'.1
  have h2 := congrArg abs (lval_shift (A := A) (H := H) hm X d)
  rw [abs_mul, abs_mul, abs_of_pos hm', abs_of_pos (pow_pos hm' _)] at h2
  have h3 : m * (lead (shift A H m d) : ℝ) ≤ m ^ d.length * |lval d t| := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left (lead_le _ hX) hm'.le
  have h4 := (mul_le_mul_of_nonneg_left h1 hm'.le).trans h3
  refine ⟨h4, fun i => ?_⟩
  have hd : 0 < |lval d t| := by
    have : (0 : ℝ) < m * δ := mul_pos hm' (by exact_mod_cast hδ)
    exact pos_of_mul_pos_right (this.trans_le h4) (by positivity)
  obtain ⟨h5, h6⟩ := rowsBound_get h'.2 i i.2
  have h7 := rowSum_le (A := A) (H := H) hm hX h5 w w.length
  rw [← ht, ← Fin.sum_univ_eq_sum_range
    (fun j => m ^ d.length * |lval ((G.getD i []).getD j []) t| * (w.getD j 0 : ℝ))] at h7
  have h8 : (y : ℝ) * rowSum d.length A H m (G.getD i []) w ≤
      x * (w.getD i 0 * lead (shift A H m d)) := by exact_mod_cast h6
  have e : ∑ j : Fin w.length, |gmat d G t i j| * (w.getD j 0 : ℝ) =
      (∑ j : Fin w.length, m ^ d.length * |lval ((G.getD i []).getD j []) t| * (w.getD j 0 : ℝ)) /
        (m ^ d.length * |lval d t|) := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [gmat, abs_div]
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have hw : (0 : ℝ) ≤ x / y * (w.getD i 0 : ℝ) := by positivity
  calc _ ≤ m * (rowSum d.length A H m (G.getD i []) w : ℝ) := h7
    _ = m * (y * rowSum d.length A H m (G.getD i []) w) / y := by field_simp
    _ ≤ m * (x * (w.getD i 0 * lead (shift A H m d))) / y := by gcongr
    _ = x / y * (w.getD i 0 : ℝ) * (m * lead (shift A H m d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hw

theorem rateAll_sound {A H : ℤ} {m δ x y : ℕ} {w : List ℕ} {d : List ℤ}
    {G : List (List (List ℤ))} (hm : 0 < m) (hy : 0 < y) (hδ : 0 < δ) (hH : 0 < H) : ∀ {s : ℕ},
    0 < s → rateAll A H m δ x y w d G s = true →
    ∀ t ∈ Icc ((A : ℝ) / m) ((A + 2 * H * s) / m), m * δ ≤ m ^ d.length * |lval d t| ∧
      ∀ i : Fin w.length, ∑ j : Fin w.length, |gmat d G t i j| * (w.getD j 0 : ℝ) ≤
        x / y * (w.getD i 0 : ℝ)
  | 0, hs, _, _, _ => absurd hs (lt_irrefl 0)
  | s + 1, _, h, t, ht => by
    have h' : (rateOne (A + H * ((2 * s + 1 : ℕ) : ℤ)) H m δ x y w d G &&
      rateAll A H m δ x y w d G s) = true := h
    rw [Bool.and_eq_true] at h'
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    have last (h0 : (A + 2 * H * s : ℝ) / m ≤ t) : m * δ ≤ m ^ d.length * |lval d t| ∧
        ∀ i : Fin w.length, ∑ j : Fin w.length, |gmat d G t i j| * (w.getD j 0 : ℝ) ≤
          x / y * (w.getD i 0 : ℝ) := by
      set X : ℝ := (m * t - (A + H * (2 * s + 1))) / H with hX
      have e : (((A + H * ((2 * s + 1 : ℕ) : ℤ) : ℤ) : ℝ) + H * X) / m = t := by
        rw [hX]; push_cast; field_simp; ring
      have h1 : A + 2 * H * s ≤ m * t := by rw [div_le_iff₀ hm'] at h0; linarith
      have h2 : m * t ≤ A + 2 * H * (s + 1) := by
        have := ht.2; rw [le_div_iff₀ hm'] at this; push_cast at this; linarith
      have hX1 : |X| ≤ 1 := by
        rw [hX, abs_div, abs_of_pos hH', div_le_one hH', abs_le]; constructor <;> linarith
      have := rateOne_sound hm hy hδ h'.1 hX1
      rw [e] at this
      exact this
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact last (by simpa using ht.1)
    · rcases le_total t ((A + 2 * H * s : ℝ) / m) with h0 | h0
      · exact rateAll_sound hm hy hδ hH hs h'.2 t ⟨ht.1, h0⟩
      · exact last h0

/-! ### The step over a panel -/

/-- Zeros at the end of the list of the denominator, which only fix the common length. -/
theorem gmat_append {N : ℕ} (d : List ℤ) (k : ℕ) (G : List (List (List ℤ))) (t : ℝ)
    (i j : Fin N) : gmat (d ++ List.replicate k 0) G t i j = gmat d G t i j := by
  have h0 : ∀ k : ℕ, lval (List.replicate k 0) t = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, lval_cons, ih]; simp
  have h : ∀ d : List ℤ, lval (d ++ List.replicate k 0) t = lval d t := by
    intro d
    induction d with
    | nil => rw [List.nil_append, h0, lval_nil]
    | cons c d ih => rw [List.cons_append, lval_cons, lval_cons, ih]
  rw [gmat, gmat, h]

/-- The bounds of the residuals against the weights: `2 ^ e_i * x ≤ w_i * y` and `0 < w_i`. -/
def errAll (x y : ℕ) (R : List Row) (w : List ℕ) : Bool :=
  List.rec (fun _ => true) (fun u _ ih R => List.rec false (fun r R _ => and (and (Nat.ble 1 u)
    (Nat.ble (Nat.mul (Nat.pow 2 r.e) x) (Nat.mul u y))) (ih R)) R) w R

theorem errAll_get {x y : ℕ} : ∀ {w : List ℕ} {R : List Row}, errAll x y R w = true →
    ∀ i < w.length, 0 < w.getD i 0 ∧ 2 ^ (eqn R i).e * x ≤ w.getD i 0 * y
  | [], _, _, _, hi => absurd hi (by simp)
  | _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)
  | u :: w, r :: R, h, i, hi => by
    have h' : ((Nat.ble 1 u && Nat.ble (2 ^ r.e * x) (u * y)) && errAll x y R w) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact ⟨Nat.le_of_ble_eq_true h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · simpa [eqn] using errAll_get h'.2 i (by simpa using hi)

/-- The inhomogeneous terms are absent. -/
def noInh (R : List Row) : Bool := List.rec true (fun r _ ih => and (Nat.beq r.f.len 0) ih) R

theorem noInh_get {a p : ℕ} (X : ℝ) : ∀ {R : List Row}, noInh R = true → ∀ i,
    val a p (eqn R i).f X = 0
  | [], _, i => by simp [eqn, val_nil]
  | r :: R, h, i => by
    have h' : (Nat.beq r.f.len 0 && noInh R) = true := h
    rw [Bool.and_eq_true] at h'
    rcases i with _ | i
    · have : r.f.len = 0 := Nat.eq_of_beq_eq_true h'.1
      simp [eqn, val, poly, this]
    · simpa [eqn] using noInh_get X h'.2 i

/-- **The step over a regular panel** `[A / m, (A + 2 H s) / m]`. The polynomials `P` are functions
of `X = (t - c) / r` with `c` the midpoint and `r = H s / m`. All hypotheses except the first and
the last one are finite tests. -/
theorem panel_forward {b a wd n p g δ x y dn dd s : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Row} {w : List ℕ} {d : List ℤ} {G : List (List (List ℤ))}
    {Y : ℝ → Fin w.length → ℝ} {e : ℝ}
    (hY : ∀ t ∈ Icc ((A : ℝ) / m) ((A + 2 * H * s) / m), HasDerivWithinAt Y
      (fun i => ∑ j, gmat d G t i j * Y t j) (Icc ((A : ℝ) / m) ((A + 2 * H * s) / m)) t)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R d G = true)
    (h3 : rateAll A H m δ x y w d G s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    (he : ∀ i, |Y (A / m) i - val a p (P.getD i nil) (-1)| ≤ (w.getD i 0 : ℝ) * e) (i) :
    |Y ((A + 2 * H * s) / m) i - val a p (P.getD i nil) 1| ≤
      (w.getD i 0 : ℝ) *
        (Real.exp (x / y * (2 * H * s / m)) * (e + dn / dd * (2 * H * s / m))) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hy⟩, hδ⟩, hs⟩, hg⟩, hdd⟩, hH⟩, hN⟩, hf⟩ := h0
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hy : 0 < y := Nat.le_of_ble_eq_true hy
  replace hδ : 0 < δ := Nat.le_of_ble_eq_true hδ
  replace hs : 0 < s := Nat.le_of_ble_eq_true hs
  replace hg : 0 < g := Nat.le_of_ble_eq_true hg
  replace hdd : 0 < dd := Nat.le_of_ble_eq_true hdd
  replace hN : P.length = w.length := Nat.eq_of_beq_eq_true hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hdd' : (0 : ℝ) < dd := by exact_mod_cast hdd
  have hHs : 0 < H * (s : ℕ) := mul_pos hH (by exact_mod_cast hs)
  set c : ℝ := ((A + H * (s : ℕ) : ℤ) : ℝ) / m with hc
  set r : ℝ := ((H * (s : ℕ) : ℤ) : ℝ) / m with hr
  have hr0 : 0 < r := by rw [hr]; push_cast; positivity
  have ea : c - r = A / m := by rw [hc, hr]; push_cast; ring
  have eb : c + r = (A + 2 * H * s) / m := by rw [hc, hr]; push_cast; ring
  have hab : (A : ℝ) / m ≤ (A + 2 * H * s) / m := by rw [← ea, ← eb]; linarith
  have eab : ((A : ℝ) + 2 * H * s) / m - A / m = 2 * H * s / m := by ring
  have key := rateAll_sound hm hy hδ hH hs h3
  have h := LinearSystem.regular_forward (X := Y) (P := fn a p P c r) (P' := fn' a p P c r)
    (M := gmat d G) (f := fun _ _ => 0) (w := fun i => (w.getD i 0 : ℝ)) (L := x / y)
    (d := dn / dd) (e := e) (a := A / m) (b := (A + 2 * H * s) / m)
    (fun i => by exact_mod_cast (errAll_get h4 i i.2).1)
    (fun t ht => by simpa only [add_zero] using hY t ht)
    (fun t _ => (hasDerivAt_fn a p P c r t).hasDerivWithinAt) ?_ (fun t ht => (key t ht).2) ?_
    _ ⟨hab, le_rfl⟩ i
  · rw [eab, ← eb, fn, add_sub_cancel_left, div_self hr0.ne', eb] at h
    exact h
  · intro t ht i
    have hx : |(t - c) / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0, abs_le]
      rw [← ea, ← eb] at ht
      constructor <;> linarith [ht.1, ht.2]
    have hD1 : m * (g * |val b 0 D ((t - c) / r)|) = m * (m ^ d.length * |lval d t|) := by
      have h' : (matchOne b g (m : ℤ) (A + H * (s : ℕ)) (H * (s : ℕ)) m D d &&
        matchRows b g d.length (A + H * (s : ℕ)) (H * (s : ℕ)) m R G) = true := h2
      rw [Bool.and_eq_true] at h'
      have h5 := matchOne_sound hm h'.1 ((t - c) / r)
      have ht' : (((A + H * (s : ℕ) : ℤ) : ℝ) + ((H * (s : ℕ) : ℤ) : ℝ) * ((t - c) / r)) / m =
          t := by
        have : ((H * (s : ℕ) : ℤ) : ℝ) = r * m := by rw [hr]; field_simp
        rw [this, add_div, ← hc]; field_simp; ring
      rw [ht', Int.cast_natCast] at h5
      have h6 := congrArg abs h5
      rwa [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hm', abs_of_pos hg',
        abs_of_pos (pow_pos hm' _)] at h6
    have hD2 : m * δ / g ≤ |val b 0 D ((t - c) / r)| := by
      rw [div_le_iff₀ hg', mul_comm (|_|), mul_left_cancel₀ hm'.ne' hD1]; exact (key t ht).1
    have hD3 : 0 < |val b 0 D ((t - c) / r)| := lt_of_lt_of_le (by positivity) hD2
    have h7 := residual_le (p := p) hN h1 i hr0 hx (abs_pos.mp hD3)
    have e1 : inh b a p D R c r t i = 0 := by
      rw [inh, noInh_get _ hf, zero_div]
    have e2 (j : Fin w.length) : mat b D R c r t i j = gmat d G t i j := mat_eq hm hg hHs h2 t i j
    simp only [e1, e2] at h7
    refine h7.trans ?_
    have h8 : ((2 : ℝ) ^ (eqn R i).e * (n * (g * dd))) ≤
        (w.getD i 0 : ℝ) * (dn * (2 ^ p * (H * s * δ))) := by
      have h9 := (errAll_get h4 i i.2).2
      have h10 : ((H.toNat : ℕ) : ℝ) = H := by exact_mod_cast Int.toNat_of_nonneg hH.le
      rw [← h10]
      exact_mod_cast h9
    rw [pow_zero, mul_one, div_le_iff₀ (mul_pos hr0 hD3)]
    calc (n : ℝ) * 2 ^ (eqn R i).e / 2 ^ p
        = (2 ^ (eqn R i).e * (n * (g * dd))) / (2 ^ p * (g * dd)) := by field_simp
      _ ≤ ((w.getD i 0 : ℝ) * (dn * (2 ^ p * (H * s * δ)))) / (2 ^ p * (g * dd)) := by gcongr
      _ = (w.getD i 0 : ℝ) * (dn / dd) * (r * (m * δ / g)) := by
          rw [hr]; push_cast; field_simp
      _ ≤ _ := by gcongr
  · intro i
    have h9 := he i
    have : fn (N := w.length) a p P c r (A / m) i = val a p (P.getD i nil) (-1) := by
      rw [← ea, fn, show c - r - c = -r by ring, neg_div, div_self hr0.ne']
    rwa [this]

end
end QED.Quadrature.Residual
end
