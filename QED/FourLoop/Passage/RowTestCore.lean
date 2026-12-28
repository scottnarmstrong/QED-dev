/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.PackedGrowth
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Many linear identities as the digits of a few integers

The relations between the derivatives of a solution of a linear system at a point `a / b` are used
with multipliers, for `C` identities at the same time. For each function `j` the coefficients of its
derivatives in all identities are the digits of one integer in a large base `B` (`cell`). The digit
with the number `c + C * (L - n)` belongs to the identity `c` and to the order `n`. Digits with the
numbers from `C * (L + 1)` on have no meaning, so the integer is needed only modulo a power of `B`.
In this form the expansion of a polynomial at the point is its value at `a + B ^ C`.

The integer is computed by a program which needs only a sum, a product, the integers and the powers
of the base (`Ops`). The same program is run in

* the integers, with the powers of `B` (`zOps`): this gives the number;
* the natural numbers, with absolute values and `1` for the powers (`nOps`): this gives a bound of
  the digits;
* the polynomials (`pOps`): this is used only in the proof, and the coefficients are the digits.

`coeff_cell`: if the number is a multiple of the power of `B` and the bound is smaller than `B`, the
digits are zero.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Packed

open Polynomial QED.Quadrature.ComplexPanel

noncomputable section

/-- The operations of the program. The value of `bind x f` is `f x`, with `x` computed first. -/
structure Ops (α : Type) where
  /-- the sum -/
  add : α → α → α
  /-- the product -/
  mul : α → α → α
  /-- the integers -/
  int : ℤ → α
  /-- the powers of the base -/
  mon : ℕ → α
  /-- the value of a function at an element that is computed first -/
  bind : {β : Type} → α → (α → β) → β

/-- The integers with the base `B`. -/
def zOps (B : ℕ) : Ops ℤ where
  add := Int.add
  mul := Int.mul
  int c := c
  mon n := Int.ofNat (Nat.pow B n)
  bind := bindZ

/-- The bounds. -/
def nOps : Ops ℕ where
  add := Nat.add
  mul := Nat.mul
  int := Int.natAbs
  mon _ := 1
  bind := bindN

/-- The polynomials. -/
def pOps : Ops ℤ[X] where
  add := (· + ·)
  mul := (· * ·)
  int := C
  mon n := X ^ n
  bind x f := f x

/-! ### The program -/

variable {α β γ : Type} (o : Ops α)

/-- The element with the number `n` of a list, or `d`. -/
def at' (d : γ) (l : List γ) : ℕ → γ :=
  List.rec (fun _ => d) (fun a _ ih n => Nat.rec a (fun p _ => ih p) n) l

/-- The value of `f` at a list whose elements are computed first. -/
def withList (l : List α) : (List α → β) → β :=
  List.rec (motive := fun _ => (List α → β) → β) (fun f => f [])
    (fun x _ ih f => o.bind x fun x => ih fun l => f (x :: l)) l

/-- The value at `t / b` of the polynomial `l`, times the power of `b` below the length. -/
def horn (t : α) (b : ℕ) (l : List ℤ) : α := List.rec (o.int 0) (fun c l ih =>
  o.add (o.int (Int.mul c (Int.ofNat (Nat.pow b l.length)))) (o.mul t ih)) l

/-- The derivative of `horn` in `t`. -/
def hornD (t : α) (b : ℕ) (l : List ℤ) : α :=
  List.rec (o.int 0) (fun _ l ih => o.add (horn o t b l) (o.mul t ih)) l

/-- One use of a relation: in the identity `c`, with the order `k` and the factor `v`. -/
structure Use where
  /-- the number of the identity -/
  c : ℕ
  /-- the order -/
  k : ℕ
  /-- the factor -/
  v : ℤ

/-- The factor of a relation for all its uses. -/
def useP (C L : ℕ) (l : List Use) : α := List.rec (o.int 0) (fun u _ ih =>
  o.add (o.mul (o.mon (Nat.add u.c (Nat.mul C (Nat.sub L u.k)))) (o.int u.v)) ih) l

/-- The same factor for the derivative of the product of a solution. -/
def useD (C L : ℕ) (l : List Use) : α := List.rec (o.int 0) (fun u _ ih =>
  o.add (o.mul (o.mon (Nat.add u.c (Nat.mul C (Nat.sub L (Nat.succ u.k)))))
    (o.int (Int.mul u.v (Int.ofNat (Nat.succ u.k))))) ih) l

/-- The value of `f` at a table that is computed first. -/
def withTab {δ : Type} (g : δ → α) (t : List (List δ)) : (List (List α) → β) → β :=
  List.rec (motive := fun _ => (List (List α) → β) → β) (fun f => f [])
    (fun l _ ih f => withList o (l.map g) fun l => ih fun t => f (l :: t)) t

/-- The value of `f` at a list of tables that are computed first. -/
def withTabs {δ : Type} (g : δ → α) (t : List (List (List δ))) : (List (List (List α)) → β) → β :=
  List.rec (motive := fun _ => (List (List (List α)) → β) → β) (fun f => f [])
    (fun l _ ih f => withTab o g l fun l => ih fun t => f (l :: t)) t

/-- The element with the number `i` of a table with rows of `K` elements. -/
def look (d : γ) (K : ℕ) (t : List (List γ)) (i : ℕ) : γ :=
  at' d (at' [] t (Nat.div i K)) (Nat.mod i K)

/-- The factors in the program: the point and the tables. There is one table for each order `n` in
the parameter of the system. -/
structure Env (α : Type) where
  /-- the variable in the polynomials of the rows, a power of the base -/
  y : α
  /-- the same plus the numerator of the point -/
  t : α
  /-- the factors of the equations -/
  P : List (List (List α))
  /-- the factors of the derivatives -/
  P' : List (List (List α))
  /-- the factors of the further rows -/
  H : List α

/-- A polynomial at the point, times `b ^ (D + 1)`. -/
def poly' (b D : ℕ) (t : α) (l : List ℤ) : α :=
  o.mul (o.int (Int.ofNat (Nat.pow b (Nat.sub (Nat.add D 1) l.length)))) (horn o t b l)

/-- The derivative of this polynomial. -/
def polyD (b D : ℕ) (t : α) (l : List ℤ) : α :=
  o.mul (o.int (Int.ofNat (Nat.pow b (Nat.sub (Nat.add D 1) l.length)))) (hornD o t b l)

/-- The sum of the values of `f` at the elements of two lists. -/
def zipS {δ ε : Type} (f : δ → ε → α) (l : List δ) : List ε → α := List.rec (fun _ => o.int 0)
  (fun x _ ih l' => List.rec (o.int 0) (fun y l' _ => o.add (f x y) (ih l')) l') l

/-- The entries of a column times the factors of their equations. -/
def entS (b D K : ℕ) (t : α) (P : List (List (List α))) (l : List (ℕ × List (List ℤ))) : α :=
  List.rec (o.int 0) (fun e _ ih => o.add
    (zipS o (fun p T => o.mul (poly' o b D t p) (look (o.int 0) K T e.1)) e.2 P) ih) l

/-- **The number of the function `j`.** The leading coefficient of the equation `j` is `e`, and
`ent` are the entries of the column `j`, for all orders in the parameter. The function is that of
the order `n`, and `q` are its entries in the further rows. -/
def cell (b D K : ℕ) (V : Env α) (e : List (List ℤ)) (ent : List (ℕ × List (List ℤ))) (n : ℕ)
    (q : List (List ℤ)) (j : ℕ) : α :=
  o.add (zipS o (fun l h => o.mul (horn o V.y 1 l) h) q V.H) (o.add
    (o.mul (o.int (Int.ofNat b)) (o.add
      (zipS o (fun p T => o.mul (poly' o b D V.t p) (look (o.int 0) K T j)) e (V.P'.drop n))
      (o.mul (o.int (-1))
        (zipS o (fun p T => o.mul (polyD o b D V.t p) (look (o.int 0) K T j)) e (V.P.drop n)))))
    (o.mul (o.int (-1)) (entS o b D K V.t (V.P.drop n) ent)))

/-- The factors, as they are defined. -/
def envOf (a : ℤ) (C L : ℕ) (ms : List (List (List (List Use))))
    (us : List (List Use)) : Env α where
  y := o.mon C
  t := o.add (o.int a) (o.mon C)
  P := ms.map (List.map (List.map (useP o C L)))
  P' := ms.map (List.map (List.map (useD o C L)))
  H := us.map (useP o C L)

/-- The value of `f` at the factors, which are computed first. The factors of the derivatives are
not computed here, since each function needs only its own. -/
def withEnv (a : ℤ) (C L : ℕ) (ms : List (List (List (List Use)))) (us : List (List Use))
    (f : Env α → β) : β :=
  o.bind (o.mon C) fun y => o.bind (o.add (o.int a) (o.mon C)) fun t =>
    withTabs o (useP o C L) ms fun P => withList o (us.map (useP o C L)) fun H =>
      f ⟨y, t, P, ms.map (List.map (List.map (useD o C L))), H⟩

section Steps

variable {o} (hb : ∀ {γ : Type} (x : α) (f : α → γ), o.bind x f = f x)

theorem at'_eq (d : γ) : ∀ (l : List γ) (n : ℕ), at' d l n = l.getD n d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => at'_eq d l n

theorem at'_map (f : γ → β) (d : γ) (l : List γ) (n : ℕ) :
    at' (f d) (l.map f) n = f (at' d l n) := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => cases n with
    | zero => rfl
    | succ n => exact ih n

theorem look_map (f : γ → β) (d : γ) (K : ℕ) (t : List (List γ)) (i : ℕ) :
    look (f d) K (t.map (List.map f)) i = f (look d K t i) := by
  have h : at' [] (t.map (List.map f)) (Nat.div i K) = (at' [] t (Nat.div i K)).map f :=
    at'_map (List.map f) [] t _
  rw [look, h, at'_map f]; rfl

include hb

theorem withList_eq : ∀ (l : List α) (f : List α → β), withList o l f = f l
  | [], _ => rfl
  | x :: l, f => (hb x _).trans (withList_eq l fun l => f (x :: l))

theorem withTab_eq {δ : Type} (g : δ → α) : ∀ (t : List (List δ)) (f : List (List α) → β),
    withTab o g t f = f (t.map (List.map g))
  | [], _ => rfl
  | l :: t, f => (withList_eq hb _ _).trans (withTab_eq g t fun t => f (l.map g :: t))

theorem withTabs_eq {δ : Type} (g : δ → α) : ∀ (t : List (List (List δ)))
    (f : List (List (List α)) → β), withTabs o g t f = f (t.map (List.map (List.map g)))
  | [], _ => rfl
  | l :: t, f => (withTab_eq hb _ _ _).trans
      (withTabs_eq g t fun t => f (l.map (List.map g) :: t))

theorem withEnv_eq (a : ℤ) (C L : ℕ) (ms : List (List (List (List Use)))) (us : List (List Use))
    (f : Env α → β) : withEnv o a C L ms us f = f (envOf o a C L ms us) :=
  (hb _ _).trans ((hb _ _).trans ((withTabs_eq hb _ _ _).trans (withList_eq hb _ _)))

end Steps

/-! ### Two runs of the program -/

/-- The operations respect the relation `r`. -/
structure Rel {α β : Type} (o : Ops α) (o' : Ops β) (r : α → β → Prop) : Prop where
  add : ∀ {x x' y y'}, r x x' → r y y' → r (o.add x y) (o'.add x' y')
  mul : ∀ {x x' y y'}, r x x' → r y y' → r (o.mul x y) (o'.mul x' y')
  int : ∀ c, r (o.int c) (o'.int c)
  mon : ∀ n, r (o.mon n) (o'.mon n)
  bind : ∀ {γ : Type} (x : α) (f : α → γ), o.bind x f = f x
  bind' : ∀ {γ : Type} (x : β) (f : β → γ), o'.bind x f = f x

section Rel

variable {o} {o' : Ops β} {r : α → β → Prop} (h : Rel o o' r)

theorem forall_at' {x : γ} {δ : Type} {y : δ} {r : γ → δ → Prop} (hd : r x y) {l : List γ}
    {l' : List δ} (hl : List.Forall₂ r l l') : ∀ n, r (at' x l n) (at' y l' n) := by
  induction hl with
  | nil => exact fun _ => hd
  | cons h1 _ ih => rintro (_ | n); exacts [h1, ih n]

include h

theorem Rel.horn {t : α} {t' : β} (ht : r t t') (b : ℕ) (l : List ℤ) :
    r (horn o t b l) (horn o' t' b l) := by
  induction l with
  | nil => exact h.int 0
  | cons c l ih => exact h.add (h.int _) (h.mul ht ih)

theorem Rel.hornD {t : α} {t' : β} (ht : r t t') (b : ℕ) (l : List ℤ) :
    r (hornD o t b l) (hornD o' t' b l) := by
  induction l with
  | nil => exact h.int 0
  | cons c l ih => exact h.add (h.horn ht b l) (h.mul ht ih)

theorem Rel.poly' (b D : ℕ) {t : α} {t' : β} (ht : r t t') (l : List ℤ) :
    r (poly' o b D t l) (poly' o' b D t' l) := h.mul (h.int _) (h.horn ht b l)

theorem Rel.polyD (b D : ℕ) {t : α} {t' : β} (ht : r t t') (l : List ℤ) :
    r (polyD o b D t l) (polyD o' b D t' l) := h.mul (h.int _) (h.hornD ht b l)

theorem Rel.useP (C L : ℕ) (l : List Use) : r (useP o C L l) (useP o' C L l) := by
  induction l with
  | nil => exact h.int 0
  | cons u l ih => exact h.add (h.mul (h.mon _) (h.int _)) ih

theorem Rel.useD (C L : ℕ) (l : List Use) : r (useD o C L l) (useD o' C L l) := by
  induction l with
  | nil => exact h.int 0
  | cons u l ih => exact h.add (h.mul (h.mon _) (h.int _)) ih

theorem Rel.zipS {δ ε ε' : Type} {f : δ → ε → α} {f' : δ → ε' → β} {R : ε → ε' → Prop}
    (hf : ∀ x y y', R y y' → r (f x y) (f' x y')) (l : List δ) {l₁ : List ε} {l₂ : List ε'}
    (hl : List.Forall₂ R l₁ l₂) : r (zipS o f l l₁) (zipS o' f' l l₂) := by
  induction l generalizing l₁ l₂ with
  | nil => exact h.int 0
  | cons x l ih => cases hl with
    | nil => exact h.int 0
    | cons h1 h2 => exact h.add (hf _ _ _ h1) (ih h2)

theorem Rel.cell {a : ℤ} {b D K C L : ℕ} {ms : List (List (List (List Use)))}
    {us : List (List Use)} (e : List (List ℤ)) (ent : List (ℕ × List (List ℤ))) (n : ℕ)
    (q : List (List ℤ)) (j : ℕ) : r (cell o b D K (envOf o a C L ms us) e ent n q j)
      (cell o' b D K (envOf o' a C L ms us) e ent n q j) := by
  have hy := h.mon C
  have ht := h.add (h.int a) hy
  let R (T : List (List α)) (T' : List (List β)) : Prop :=
    ∀ i, r (look (o.int 0) K T i) (look (o'.int 0) K T' i)
  have hmap {g : List Use → α} {g' : List Use → β} (hg : ∀ l, r (g l) (g' l)) (h1 : g [] = o.int 0)
      (h2 : g' [] = o'.int 0) : List.Forall₂ R ((ms.map (List.map (List.map g))).drop n)
        ((ms.map (List.map (List.map g'))).drop n) := by
    rw [← List.map_drop, ← List.map_drop]
    induction ms.drop n with
    | nil => exact .nil
    | cons T l ih =>
      refine .cons (fun i => ?_) ih
      rw [← h1, ← h2, look_map, look_map]
      exact hg _
  have hP := hmap (h.useP C L) rfl rfl
  have hP' := hmap (h.useD C L) rfl rfl
  refine h.add (h.zipS (R := r) (fun l _ _ h1 => h.mul (h.horn hy 1 l) h1) q ?_) (h.add
    (h.mul (h.int _) (h.add
      (h.zipS (R := R) (fun p _ _ h1 => h.mul (h.poly' b D ht p) (h1 j)) e hP')
      (h.mul (h.int _)
        (h.zipS (R := R) (fun p _ _ h1 => h.mul (h.polyD b D ht p) (h1 j)) e hP))))
    (h.mul (h.int _) ?_))
  · change List.Forall₂ r (us.map _) (us.map _)
    induction us with
    | nil => exact .nil
    | cons u us ih => exact .cons (h.useP C L u) ih
  · induction ent with
    | nil => exact h.int 0
    | cons x l ih =>
      exact h.add
        (h.zipS (R := R) (fun p _ _ h1 => h.mul (h.poly' b D ht p) (h1 x.1)) x.2 hP) ih

end Rel

/-! ### The number and the polynomial -/

theorem rel_eval (B : ℕ) : Rel pOps (zOps B) fun P v => P.eval (B : ℤ) = v where
  add := fun h1 h2 => by subst h1 h2; exact eval_add
  mul := fun h1 h2 => by subst h1 h2; exact eval_mul
  int := fun _ => eval_C
  mon := fun n => by
    change (X ^ n : ℤ[X]).eval (B : ℤ) = ((B ^ n : ℕ) : ℤ)
    rw [eval_pow, eval_X, Nat.cast_pow]
  bind := fun _ _ => rfl
  bind' := bindZ_eq

/-- The coefficients are bounded by those of a polynomial with the value `b` at `1`. -/
theorem rel_bound : Rel pOps nOps fun P b => ∃ Q : ℕ[X], Q.eval 1 = b ∧
    ∀ n, |P.coeff n| ≤ (Q.coeff n : ℤ) where
  add := by
    rintro P _ P' _ ⟨Q, rfl, h1⟩ ⟨Q', rfl, h2⟩
    refine ⟨Q + Q', eval_add, fun n => ?_⟩
    change |(P + P').coeff n| ≤ _
    rw [coeff_add, coeff_add, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h1 n) (h2 n))
  mul := by
    rintro P _ P' _ ⟨Q, rfl, h1⟩ ⟨Q', rfl, h2⟩
    refine ⟨Q * Q', eval_mul, fun n => ?_⟩
    change |(P * P').coeff n| ≤ _
    rw [coeff_mul, coeff_mul, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) ((abs_nonneg _).trans (h1 _))
  int := fun c => ⟨C c.natAbs, eval_C, fun n => by
    change |(C c).coeff n| ≤ _
    rw [coeff_C, coeff_C]
    split_ifs <;> simp⟩
  mon := fun k => ⟨X ^ k, by rw [eval_pow, eval_X, one_pow]; rfl, fun n => by
    change |(X ^ k : ℤ[X]).coeff n| ≤ _
    rw [coeff_X_pow, coeff_X_pow]
    split_ifs <;> simp⟩
  bind := fun _ _ => rfl
  bind' := bindN_eq

/-- The low digits of a multiple of a power of `B` are zero, if all digits are smaller than `B`. -/
theorem coeff_eq_zero_of_dvd {B : ℕ} : ∀ (n : ℕ) (P : ℤ[X]), (∀ k, |P.coeff k| < (B : ℤ)) →
    (B : ℤ) ^ n ∣ P.eval (B : ℤ) → ∀ k < n, P.coeff k = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ k hk => absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    intro P hP h0 k hk
    have h1 := divX_mul_X_add P
    have hB : (0 : ℤ) < B := (abs_nonneg _).trans_lt (hP 0)
    have h2 : P.coeff 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (hP 0)
      have h3 : (B : ℤ) ∣ P.eval (B : ℤ) := (Dvd.intro_left _ (pow_succ _ n).symm).trans h0
      rw [← h1, eval_add, eval_mul, eval_X, eval_C] at h3
      exact (dvd_add_right (Dvd.intro_left _ rfl)).1 h3
    cases k with
    | zero => exact h2
    | succ k =>
      rw [← coeff_divX]
      refine ih P.divX (fun k => by rw [coeff_divX]; exact hP _) ?_ k (by omega)
      rw [← h1, h2, C_0, add_zero, eval_mul, eval_X, pow_succ] at h0
      exact (mul_dvd_mul_iff_right hB.ne').1 h0

/-- **The digits vanish.** -/
theorem coeff_cell {a : ℤ} {b B D K C L N : ℕ} {ms : List (List (List (List Use)))}
    {us : List (List Use)} {e : List (List ℤ)} {ent : List (ℕ × List (List ℤ))} {n : ℕ}
    {q : List (List ℤ)} {j : ℕ}
    (h0 : Int.natAbs (cell (zOps B) b D K (envOf (zOps B) a C L ms us) e ent n q j) % B ^ N = 0)
    (h1 : cell nOps b D K (envOf nOps a C L ms us) e ent n q j < B) :
    ∀ k < N, (cell pOps b D K (envOf pOps a C L ms us) e ent n q j).coeff k = 0 := by
  obtain ⟨Q, h2, h3⟩ := rel_bound.cell (a := a) (b := b) (D := D) (K := K) (C := C) (L := L)
    (ms := ms) (us := us) e ent n q j
  have h4 (k : ℕ) : Q.coeff k ≤ Q.eval 1 := by
    rw [eval_eq_sum, Polynomial.sum]
    by_cases h5 : k ∈ Q.support
    · simpa using Finset.single_le_sum (f := fun k => Q.coeff k * 1 ^ k)
        (fun _ _ => Nat.zero_le _) h5
    · rw [notMem_support_iff.1 h5]; exact Nat.zero_le _
  refine coeff_eq_zero_of_dvd (B := B) N _ (fun k => (h3 k).trans_lt ?_) ?_
  · exact_mod_cast (h4 k).trans_lt (h2.trans_lt h1)
  · rw [(rel_eval B).cell e ent n q j]
    have h5 := Int.natCast_dvd.2 (Nat.dvd_of_mod_eq_zero h0)
    rwa [Nat.cast_pow] at h5

end

end QED.FourLoop.Passage.Packed
