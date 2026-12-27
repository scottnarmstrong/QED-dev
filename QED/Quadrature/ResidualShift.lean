/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualPanel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# One linear system with polynomial coefficients on several panels

The coefficients of a linear system `y' = G y`, `G i j = N i j / D`, are given once, as lists of
integers (the coefficients of polynomials in the variable `t`, the constant term first). On the
panel `t = (A + H X) / m` with integers `A`, `H`, `m` the packed polynomials of
`QED.Quadrature.Residual` have to be multiples of the shifted lists. `matchAll` tests this, and
`rateAll` bounds the weighted row sums of `|G i j|` on the panel. Both are meant for
`decide +kernel`.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset

noncomputable section

/-- The value of the polynomial with the coefficients `l`. -/
def lval (l : List ℤ) (t : ℝ) : ℝ := l.foldr (fun c s => c + t * s) 0

@[simp] theorem lval_nil (t : ℝ) : lval [] t = 0 := rfl
@[simp] theorem lval_cons (c : ℤ) (l : List ℤ) (t : ℝ) : lval (c :: l) t = c + t * lval l t := rfl

/-- The coefficients of `c + (A + H X) p`, for the coefficients `l` of `p` and a carry. -/
def step (A H : ℤ) (l : List ℤ) : ℤ → List ℤ :=
  List.rec (fun c => [c]) (fun a _ ih c => Int.add c (Int.mul A a) :: ih (Int.mul H a)) l

theorem lval_step (A H : ℤ) (X : ℝ) : ∀ (l : List ℤ) (c : ℤ),
    lval (step A H l c) X = c + (A + H * X) * lval l X
  | [], c => by simp [step]
  | a :: l, c => by
    have h : step A H (a :: l) c = (c + A * a) :: step A H l (H * a) := rfl
    rw [h, lval_cons, lval_step A H X l, lval_cons]
    push_cast; ring

/-- The coefficients in `X` of `m ^ (n - 1)` times the polynomial at `(A + H X) / m`, where `n` is
the length of the list. -/
def shift (A H : ℤ) (m : ℕ) (l : List ℤ) : List ℤ :=
  List.rec [] (fun c l ih => step A H ih (Int.mul c (Int.ofNat (Nat.pow m l.length)))) l

theorem lval_shift {A H : ℤ} {m : ℕ} (hm : 0 < m) (X : ℝ) : ∀ l : List ℤ,
    m * lval (shift A H m l) X = m ^ l.length * lval l ((A + H * X) / m)
  | [] => by simp [shift]
  | c :: l => by
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have h : shift A H m (c :: l) = step A H (shift A H m l) (c * (m ^ l.length : ℕ)) := rfl
    have ih := lval_shift (A := A) (H := H) hm X l
    rw [h, lval_step, lval_cons, List.length_cons, pow_succ]
    push_cast
    have e : (A + H * X) = m * ((A + H * X) / m) := by field_simp
    linear_combination (A + H * X) * ih + m ^ l.length * lval l ((A + H * X) / m) * e

/-- The sum of the absolute values of the coefficients. -/
def norm1 (l : List ℤ) : ℕ := List.rec 0 (fun c _ ih => Nat.add c.natAbs ih) l

theorem abs_lval_le (l : List ℤ) {X : ℝ} (hX : |X| ≤ 1) : |lval l X| ≤ norm1 l := by
  induction l with
  | nil => simp [norm1]
  | cons c l ih =>
    have h : norm1 (c :: l) = c.natAbs + norm1 l := rfl
    rw [lval_cons, h]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (by simp)) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hX).trans ih

/-! ### Packed polynomials that are shifts -/

/-- The coefficients of a packed polynomial from the index `k` on. -/
def coefs (b X : ℕ) (n : ℕ) : ℕ → List ℤ :=
  Nat.rec (fun _ => []) (fun _ ih k => Int.subNatNat (digit b X k) (half b) :: ih (Nat.add k 1)) n

theorem lval_coefs (b : ℕ) (c : Code) (X : ℝ) : ∀ n k : ℕ,
    X ^ k * lval (coefs b c.code n k) X = ∑ i ∈ range n, (coef b c (k + i) : ℝ) * X ^ (k + i)
  | 0, k => by simp [coefs]
  | n + 1, k => by
    have h : coefs b c.code (n + 1) k =
        Int.subNatNat (digit b c.code k) (half b) :: coefs b c.code n (k + 1) := rfl
    have ih := lval_coefs b c X n (k + 1)
    rw [h, lval_cons, sum_range_succ', mul_add, ← mul_assoc, ← pow_succ, ih, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) ?_
    · rw [show k + 1 + i = k + (i + 1) by ring]
    · rw [Int.subNatNat_eq_coe, add_zero, mul_comm]; rfl

theorem val_eq_lval (b : ℕ) (c : Code) (X : ℝ) : val b 0 c X = lval (coefs b c.code c.len 0) X := by
  have h := lval_coefs b c X c.len 0
  rw [pow_zero, one_mul] at h
  simp [h, val, poly]

/-- The list `l'` is `u` times the list `l`, up to the factor `g`. -/
def prop (g : ℕ) (u : ℤ) (l' l : List ℤ) : Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun a _ ih l => List.rec false (fun c l _ =>
      and (Int.beq' (Int.mul (Int.ofNat g) a) (Int.mul u c)) (ih l)) l) l' l

theorem prop_sound {g : ℕ} {u : ℤ} (X : ℝ) : ∀ {l' l : List ℤ}, prop g u l' l = true →
    g * lval l' X = u * lval l X
  | [], [], _ => by simp
  | [], _ :: _, h => absurd (show false = true from h) (by simp)
  | _ :: _, [], h => absurd (show false = true from h) (by simp)
  | a :: l', c :: l, h => by
    have h' : (Int.beq' (g * a) (u * c) && prop g u l' l) = true := h
    rw [Bool.and_eq_true] at h'
    have h1 : (g : ℤ) * a = u * c := by simpa using h'.1
    have h1' : (g : ℝ) * a = u * c := by exact_mod_cast h1
    have h2 := prop_sound X h'.2
    rw [lval_cons, lval_cons]
    linear_combination h1' + X * h2

/-- The packed polynomial `c` is `u / g` times the shifted list. -/
def matchOne (b g : ℕ) (u A H : ℤ) (m : ℕ) (c : Code) (l : List ℤ) : Bool :=
  prop g u (coefs b c.code c.len 0) (shift A H m l)

theorem matchOne_sound {b g : ℕ} {u A H : ℤ} {m : ℕ} (hm : 0 < m) {c : Code} {l : List ℤ}
    (h : matchOne b g u A H m c l = true) (X : ℝ) :
    m * (g * val b 0 c X) = u * (m ^ l.length * lval l ((A + H * X) / m)) := by
  rw [val_eq_lval, prop_sound X h, ← lval_shift hm]; ring

/-- The tests of the entries of one row, for the common length `n`. -/
def matchRow (b g n : ℕ) (A H : ℤ) (m : ℕ) (c : List Code) (l : List (List ℤ)) : Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun c _ ih l => List.rec false (fun p l _ => and (and (Nat.ble p.length n)
      (matchOne b g (Int.mul H (Int.ofNat (Nat.pow m (Nat.sub n p.length)))) A H m c p))
      (ih l)) l) c l

/-- The tests of all rows. -/
def matchRows (b g n : ℕ) (A H : ℤ) (m : ℕ) (R : List Row) (G : List (List (List ℤ))) : Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun r _ ih G => List.rec false (fun l G _ => and (matchRow b g n A H m r.terms l) (ih G)) G)
    R G

/-- **The packed system on the panel is the given system.** -/
def matchAll (b g : ℕ) (A H : ℤ) (m : ℕ) (D : Code) (R : List Row) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and (matchOne b g (Int.ofNat m) A H m D d) (matchRows b g d.length A H m R G)

theorem matchRow_get {b g n : ℕ} {A H : ℤ} {m : ℕ} (hm : 0 < m) : ∀ {c : List Code}
    {l : List (List ℤ)}, matchRow b g n A H m c l = true → ∀ (j : ℕ) (X : ℝ),
      m * (g * val b 0 (c.getD j nil) X) = H * (m ^ n * lval (l.getD j []) ((A + H * X) / m))
  | [], [], _, j, X => by simp [val_nil]
  | [], _ :: _, h, _, _ => absurd (show false = true from h) (by simp)
  | _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)
  | c :: cs, l :: ls, h, j, X => by
    have h' : ((Nat.ble l.length n && matchOne b g (H * (m ^ (n - l.length) : ℕ)) A H m c l) &&
      matchRow b g n A H m cs ls) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases j with _ | j
    · have h1 := matchOne_sound hm h'.1.2 X
      have h2 : l.length ≤ n := Nat.le_of_ble_eq_true h'.1.1
      simp only [List.getD_cons_zero]
      rw [h1, ← Nat.sub_add_cancel h2, pow_add, Nat.add_sub_cancel]
      push_cast; ring
    · simpa only [List.getD_cons_succ] using matchRow_get hm h'.2 j X

theorem matchRows_get {b g n : ℕ} {A H : ℤ} {m : ℕ} (hm : 0 < m) : ∀ {R : List Row}
    {G : List (List (List ℤ))}, matchRows b g n A H m R G = true → ∀ (i j : ℕ) (X : ℝ),
      m * (g * val b 0 ((eqn R i).terms.getD j nil) X) =
        H * (m ^ n * lval ((G.getD i []).getD j []) ((A + H * X) / m))
  | [], [], _, i, j, X => by simp [val_nil, eqn]
  | [], _ :: _, h, _, _, _ => absurd (show false = true from h) (by simp)
  | _ :: _, [], h, _, _, _ => absurd (show false = true from h) (by simp)
  | r :: R, l :: G, h, i, j, X => by
    have h' : (matchRow b g n A H m r.terms l && matchRows b g n A H m R G) = true := h
    rw [Bool.and_eq_true] at h'
    rcases i with _ | i
    · simpa [eqn] using matchRow_get hm h'.1 j X
    · simpa [eqn] using matchRows_get hm h'.2 i j X

/-- The matrix `G i j = N i j / D` of the given system. -/
def gmat {N : ℕ} (d : List ℤ) (G : List (List (List ℤ))) (t : ℝ) (i j : Fin N) : ℝ :=
  lval ((G.getD i []).getD j []) t / lval d t

theorem mat_eq {N b g : ℕ} {A H : ℤ} {m : ℕ} {D : Code} {R : List Row} {d : List ℤ}
    {G : List (List (List ℤ))} (hm : 0 < m) (hg : 0 < g) (hH : 0 < H)
    (h : matchAll b g A H m D R d G = true) (t : ℝ) (i j : Fin N) :
    mat b D R (A / m) (H / m) t i j = gmat d G t i j := by
  have h' : (matchOne b g (m : ℤ) A H m D d && matchRows b g d.length A H m R G) = true := h
  rw [Bool.and_eq_true] at h'
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hg' : (g : ℝ) ≠ 0 := by positivity
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  set X : ℝ := (t - A / m) / (H / m) with hX
  have ht : (A + H * X) / m = t := by rw [hX]; field_simp; ring
  have h1 := matchOne_sound hm h'.1 X
  have h2 := matchRows_get hm h'.2 i j X
  rw [ht] at h1 h2
  rw [Int.cast_natCast] at h1
  have e1 : val b 0 D X = m ^ d.length * lval d t / g := by
    rw [eq_div_iff hg']; refine mul_left_cancel₀ hm' ?_; linear_combination h1
  have e2 : val b 0 ((eqn R i).terms.getD j nil) X =
      H * (m ^ d.length * lval ((G.getD i []).getD j []) t) / (m * g) := by
    rw [eq_div_iff (mul_ne_zero hm' hg')]; linear_combination h2
  rw [mat, gmat, ← hX, e1, e2]
  by_cases hd : lval d t = 0
  · simp [hd]
  · field_simp

end
end QED.Quadrature.Residual
end
