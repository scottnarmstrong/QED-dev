/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedSigned

/-!
# Groups of relations with one denominator

A relation is a list of columns with packed coefficients. The relations of a group are tested
together: each open column of the group has its expression with the common denominator of the
group, and its value, one number, is computed only once.

* `Reader`: how a packed coefficient is read; `boxReader`: the coefficients of the certificates;
* `GroupData`: the expressions, with their denominators;
* `Group`: the common denominator, its quotients, and the places of the columns;
* `GroupData.sumOk`, `GroupData.sumOk_sound`: **the test of a relation with its expressions**;
* `GroupData.solves`, `GroupData.reduces`: a relation that is solved, and the row of a form;
* `GroupData.range_solves`: the relations of a group, which are entries of a table.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.Algebra.RowCert (Box T64)
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

/-! ### Packed coefficients -/

/-- **A rule that reads packed coefficients**: the polynomial of a number, and a test. If a number
`g` passes the test, then the value at `2 ^ B` is `num g - mid`, and there are at most `len`
coefficients with the sum `bd`. -/
structure Reader (B : ℕ) where
  pol : ℕ → List ℤ
  num : ℕ → ℕ
  mid : ℕ
  ok : ℕ → Bool
  len : ℕ
  bd : ℕ
  val_eq : ∀ g, ok g = true → evZ ((2 ^ B : ℕ) : ℤ) (pol g) = (num g : ℤ) - mid
  length_le : ∀ g, (pol g).length ≤ len
  abs_le : ∀ g, ok g = true → absSum (pol g) ≤ bd

/-- The value of the polynomial at `2 ^ B`. -/
def Reader.val {B : ℕ} (R : Reader B) (g : ℕ) : ℤ := (R.num g : ℤ) - R.mid

theorem Reader.val_spec {B : ℕ} (R : Reader B) (g : ℕ) (h : R.ok g = true) :
    evZ ((2 ^ B : ℕ) : ℤ) (R.pol g) = R.val g := R.val_eq g h

/-- The value of `f` at `x`, where the number `x` is evaluated first. The kernel then finds the
value again when another term gives the same number. -/
def withNat {α : Type} (f : ℕ → α) (x : ℕ) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) x

theorem withNat_eq {α : Type} (f : ℕ → α) (x : ℕ) : withNat f x = f x := by cases x <;> rfl

/-- The number with the first `n` digits of `a`, moved from the width `W` to the width `B`. -/
def widen (W B n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ ih a =>
    Nat.add (Nat.mod a (Nat.pow 2 W)) (Nat.shiftLeft (ih (Nat.shiftRight a W)) B)) n

theorem widen_eq (W B : ℕ) : ∀ n a, widen W B n a = ∑ i ∈ range n, slot W a i * (2 ^ B) ^ i
  | 0, _ => rfl
  | n + 1, a => by
    have h1 (i : ℕ) : slot W (a >>> W) i = slot W a (i + 1) := by
      rw [slot, slot, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, mul_add,
        mul_one, add_comm W]
    change a % 2 ^ W + (widen W B n (a >>> W)) <<< B = _
    rw [widen_eq W B n, Nat.shiftLeft_eq, sum_range_succ', sum_mul, add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (by simp [slot])
    rw [h1, pow_succ, mul_assoc]

/-- The digits of the coefficient of the order `t` in `d - 4`. -/
def ordDigs (P : Box) (t g : ℕ) : ℕ :=
  Nat.mod (Nat.div (Nat.div g T64) (Nat.pow 2 (Nat.mul (Nat.mul P.W P.S) t)))
    (Nat.pow 2 (Nat.mul P.W P.D))

/-- The digits of a packed polynomial, when `2 ^ c` is the middle of the digits in place of
`2 ^ (H - 1)`. -/
def lowDigs (P : Box) (t c g : ℕ) : ℕ :=
  Nat.sub (ordDigs P t g)
    (Nat.mul (Nat.sub (Nat.pow 2 (Nat.pred P.H)) (Nat.pow 2 c)) (onesN P.W P.D))

/-- The test that all coefficients of a packed polynomial are at most `2 ^ c`. -/
def lowOk (P : Box) (t c g : ℕ) : Bool :=
  and (inMask (digMask P.W (Nat.succ c) P.D) (lowDigs P t c g))
    (Nat.beq (Nat.add (lowDigs P t c g)
      (Nat.mul (Nat.sub (Nat.pow 2 (Nat.pred P.H)) (Nat.pow 2 c)) (onesN P.W P.D)))
        (ordDigs P t g))

/-- The test of the sizes of a box, for the order `t`. -/
def boxOk (P : Box) (t c : ℕ) : Bool :=
  and (Nat.ble (Nat.succ (Nat.succ c)) P.H) (and (Nat.ble P.H P.W) (Nat.ble (Nat.succ t) P.E))

theorem coefL_eq {P : Box} {t c g : ℕ} (hP : boxOk P t c = true) (h : lowOk P t c g = true) :
    coefL P g t = (List.range P.D).map (fun i => (slot P.W (lowDigs P t c g) i : ℤ) - 2 ^ c) ∧
      ∀ i, slot P.W (lowDigs P t c g) i < 2 ^ (c + 1) := by
  simp only [boxOk, Bool.and_eq_true] at hP
  obtain ⟨h1, h2, h3⟩ := hP
  have h1 : c + 2 ≤ P.H := Nat.le_of_ble_eq_true h1
  have h2 : P.H ≤ P.W := Nat.le_of_ble_eq_true h2
  have h3 : t < P.E := Nat.le_of_ble_eq_true h3
  obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h
  have h5 : lowDigs P t c g + (2 ^ (P.H - 1) - 2 ^ c) * onesN P.W P.D =
      g / T64 / 2 ^ (P.W * P.S * t) % 2 ^ (P.W * P.D) := Nat.eq_of_beq_eq_true h5
  obtain ⟨h6, h7⟩ := digsOk_spec (by omega : c + 1 ≤ P.W) h4
  refine ⟨?_, h6⟩
  set a := lowDigs P t c g
  have h8 : 2 ^ (c + 1) ≤ 2 ^ (P.H - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have h9 : 2 ^ P.H = 2 * 2 ^ (P.H - 1) := by rw [← pow_succ']; congr 1; omega
  have h10 : 2 ^ P.H ≤ 2 ^ P.W := Nat.pow_le_pow_right two_pos h2
  have h11 : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ' 2 c
  have h12 : g / T64 / 2 ^ (P.W * P.S * t) % 2 ^ (P.W * P.D) =
      ∑ k ∈ range P.D, (slot P.W a k + (2 ^ (P.H - 1) - 2 ^ c)) * (2 ^ P.W) ^ k := by
    rw [← h5, SolvedData.onesN_eq, mul_sum]
    conv_lhs => rw [← h7]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h13 := (slot_of_sum P.D (fun k _ => by have := h6 k; omega) h12).2
  rw [coefL, blt_true h3]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < P.D := List.mem_range.1 hi
  have h14 := h13 i hi
  have h15 : slot P.W (g / T64 / 2 ^ (P.W * P.S * t) % 2 ^ (P.W * P.D)) i =
      slot P.W (g / T64 / 2 ^ (P.W * P.S * t)) i := by
    have h16 : P.W * P.D = P.W * i + (P.W * (P.D - i)) := by
      rw [← mul_add]; congr 1; omega
    have h17 : P.W ≤ P.W * (P.D - i) := Nat.le_mul_of_pos_right _ (by omega)
    rw [slot, slot, h16, pow_add, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h17)
  rw [h15] at h14
  have h16 : g / T64 / 2 ^ (P.W * i + P.W * P.S * t) % 2 ^ P.H =
      slot P.W a i + (2 ^ (P.H - 1) - 2 ^ c) := by
    rw [add_comm, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h2)]
    change slot P.W (g / T64 / 2 ^ (P.W * P.S * t)) i % 2 ^ P.H = _
    rw [h14]
    exact Nat.mod_eq_of_lt (by have := h6 i; omega)
  rw [Box.digit, h16, Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The packed coefficients of the certificates**, of the order `t` in `d - 4`, when all of
them are at most `2 ^ c`. -/
def boxReader (P : Box) (B t c : ℕ) (hP : boxOk P t c = true) : Reader B where
  pol g := coefL P g t
  num g := withNat (widen P.W B P.D) (lowDigs P t c g)
  mid := Nat.mul (Nat.pow 2 c) (onesN B P.D)
  ok := lowOk P t c
  len := P.D
  bd := Nat.mul P.D (Nat.pow 2 c)
  val_eq g hg := by
    rw [(coefL_eq hP hg).1, evZ_map_range, withNat_eq]
    change _ = ((widen P.W B P.D (lowDigs P t c g) : ℕ) : ℤ) - ((2 ^ c * onesN B P.D : ℕ) : ℤ)
    rw [widen_eq, SolvedData.onesN_eq]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  length_le g := by
    rw [coefL]
    cases Nat.blt t P.E <;> simp
  abs_le g hg := by
    obtain ⟨h1, h2⟩ := coefL_eq hP hg
    rw [h1]
    refine (absSum_range_le _ (fun _ => 2 ^ c) _ fun a => ?_).trans (by simp)
    have h3 := h2 a
    have h4 : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ' 2 c
    have h5 : ((2 ^ c : ℕ) : ℤ) = 2 ^ c := by push_cast; rfl
    omega

/-! ### The data -/

/-- **The expressions of a solution.** The columns below `N` are those of the expressions, and the
open column with the number `j < m` is `N + j`. Its denominator has the `e j` digits of the pair
`den j`, and the polynomials of its expression `ent j` have `d j` digits with the sum `s j`. All
digits are below `2 ^ h`, and `k` is a bound for their number. -/
structure GroupData where
  N : ℕ
  m : ℕ
  B : ℕ
  h : ℕ
  k : ℕ
  e : ℕ → ℕ
  den : ℕ → ℕ × ℕ
  d : ℕ → ℕ
  s : ℕ → ℕ
  ent : ℕ → SExp

/-- **A group of relations**: the common denominator `lam` with `l` digits, the quotients `cof`
with `dc` digits, the number `cl j` of the quotient of the open column `j`, the places `κ` of the
columns and the columns `ι` of the places. All products have at most `D` coefficients, those with
the expressions at most `D'`, and `A` is a bound for the sums of the coefficients. There are `n`
places, and the number `M` has the digits 1 in the places of their columns. -/
structure Group where
  lam : ℕ × ℕ
  l : ℕ
  cof : ℕ → ℕ × ℕ
  dc : ℕ → ℕ
  cl : ℕ → ℕ
  κ : ℕ → ℕ
  ι : ℕ → ℕ
  D : ℕ
  D' : ℕ
  A : ℕ
  n : ℕ
  M : ℕ

namespace GroupData

/-- The value of a pair. -/
def pval (p : ℕ × ℕ) : ℤ := Int.sub (Int.ofNat p.1) (Int.ofNat p.2)

/-- The sum of the digits of a pair. -/
def psum (B : ℕ) (p : ℕ × ℕ) : ℕ := Nat.add (digSum B p.1) (digSum B p.2)

/-- The test that a pair has `n ≤ k` digits below `2 ^ h`. -/
def pok (S : GroupData) (n : ℕ) (p : ℕ × ℕ) : Bool :=
  and (Nat.ble n S.k) (and (inMask (digMask S.B S.h n) p.1) (inMask (digMask S.B S.h n) p.2))

/-- The polynomial of a pair. -/
def ppol (S : GroupData) (n : ℕ) (p : ℕ × ℕ) : List ℤ := digZ S.B n p.1 p.2

/-- The denominator of the open column `j`. -/
def q (S : GroupData) (j : ℕ) : List ℤ := S.ppol (S.e j) (S.den j)

/-- The expression of the open column `j`. -/
def n (S : GroupData) (j : ℕ) : Form := (S.ent j).form S.B S.h (S.d j)

/-- The test of the expression `j`. -/
def entryOk (S : GroupData) (j : ℕ) : Bool :=
  and (and (S.pok (S.e j) (S.den j)) (!Int.beq' (pval (S.den j)) 0))
    (and (Nat.ble (S.d j) S.k) (and ((S.ent j).ok S.N S.B S.h (S.d j) j)
      (Nat.ble ((S.ent j).sum S.B S.h (S.d j) j) (S.s j))))

/-- The test of the common denominator and of the places of a group. -/
def lamOk (S : GroupData) (G : Group) : Bool :=
  and (and (S.pok G.l G.lam) (!Int.beq' (pval G.lam) 0))
    (and (Nat.ble (Nat.succ G.l) G.D') (and (Nat.ble (psum S.B G.lam) G.A)
      (places G.κ G.ι G.n G.M)))

/-- The test of the open column `j` in a group: the quotient times its denominator is the common
one. -/
def pairOk (S : GroupData) (G : Group) (j : ℕ) : Bool :=
  and (Nat.ble (Nat.succ j) S.m) (and (S.pok (G.dc (G.cl j)) (G.cof (G.cl j)))
    (and (Int.beq' (Int.mul (pval (G.cof (G.cl j))) (pval (S.den j))) (pval G.lam))
      (and (Nat.ble (Nat.succ (Nat.add (Nat.mul (psum S.B (G.cof (G.cl j))) (psum S.B (S.den j)))
          (psum S.B G.lam))) (Nat.pow 2 S.B))
        (and ((S.ent j).chk G.M) (and (Nat.ble (Nat.add (G.dc (G.cl j)) (S.d j)) G.D')
          (Nat.ble (Nat.mul (psum S.B (G.cof (G.cl j))) (S.s j)) G.A))))))

/-- The test of a column in a group. -/
def colOk (S : GroupData) (G : Group) (c : ℕ) : Bool :=
  bif Nat.ble S.N c then S.pairOk G (Nat.sub c S.N) else Nat.beq (G.ι (G.κ c)) c

/-- The value of a column in a group, with the common denominator. -/
def colVal (S : GroupData) (G : Group) (c : ℕ) : ℤ :=
  bif Nat.ble S.N c then Int.mul (pval (G.cof (G.cl (Nat.sub c S.N))))
      ((S.ent (Nat.sub c S.N)).val (Nat.mul S.B G.D) G.κ)
    else Int.mul (pval G.lam) (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul S.B G.D) (G.κ c))))

/-- The positive part of the value of a column. -/
def colP (S : GroupData) (G : Group) (c : ℕ) : ℕ :=
  bif Nat.ble S.N c then Nat.add
      (Nat.mul (G.cof (G.cl (Nat.sub c S.N))).1
        ((S.ent (Nat.sub c S.N)).p.val (Nat.mul S.B G.D) G.κ))
      (Nat.mul (G.cof (G.cl (Nat.sub c S.N))).2
        ((S.ent (Nat.sub c S.N)).n.val (Nat.mul S.B G.D) G.κ))
    else Nat.mul G.lam.1 (Nat.pow 2 (Nat.mul (Nat.mul S.B G.D) (G.κ c)))

/-- The negative part of the value of a column. -/
def colN (S : GroupData) (G : Group) (c : ℕ) : ℕ :=
  bif Nat.ble S.N c then Nat.add
      (Nat.mul (G.cof (G.cl (Nat.sub c S.N))).1
        ((S.ent (Nat.sub c S.N)).n.val (Nat.mul S.B G.D) G.κ))
      (Nat.mul (G.cof (G.cl (Nat.sub c S.N))).2
        ((S.ent (Nat.sub c S.N)).p.val (Nat.mul S.B G.D) G.κ))
    else Nat.mul G.lam.2 (Nat.pow 2 (Nat.mul (Nat.mul S.B G.D) (G.κ c)))

theorem colVal_eq (S : GroupData) (G : Group) (c : ℕ) :
    S.colVal G c = (S.colP G c : ℤ) - S.colN G c := by
  rw [colVal, colP, colN]
  cases Nat.ble S.N c
  · change ((G.lam.1 : ℤ) - G.lam.2) * ((2 ^ _ : ℕ) : ℤ) =
      ((G.lam.1 * 2 ^ _ : ℕ) : ℤ) - ((G.lam.2 * 2 ^ _ : ℕ) : ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, sub_mul]
  · change ((_ : ℕ) - (_ : ℕ) : ℤ) * ((_ : ℕ) - (_ : ℕ) : ℤ) =
      ((_ * _ + _ * _ : ℕ) : ℤ) - ((_ * _ + _ * _ : ℕ) : ℤ)
    push_cast
    ring

/-- The test `p` of the numbers and `f` of the columns of a list. As in the two sums below, the
number of a column is evaluated first, so that the kernel finds its value again in the next
relation. -/
def colsOk (p f : ℕ → Bool) (γ : ℕ → ℕ) (v : List (ℕ × ℕ)) : Bool :=
  List.rec true (fun b _ ih => withNat (fun g => and (p g)
    (withNat (fun c => and (f c) ih) (γ b.1))) b.2) v

theorem colsOk_eq (p f : ℕ → Bool) (γ : ℕ → ℕ) : ∀ v : List (ℕ × ℕ),
    colsOk p f γ v = v.all fun b => and (p b.2) (f (γ b.1))
  | [] => rfl
  | b :: v => by
    rw [List.all_cons, ← colsOk_eq p f γ v, Bool.and_assoc]
    change withNat (fun g => and (p g)
      (withNat (fun c => and (f c) (colsOk p f γ v)) (γ b.1))) b.2 = _
    rw [withNat_eq, withNat_eq]

/-- A number that is larger than the values of all columns in a group. -/
def offset (S : GroupData) (G : Group) : ℕ := Nat.pow 2 (Nat.mul (Nat.mul S.B G.D) G.n)

/-- The value of a column plus the number `offset`. -/
def colV (S : GroupData) (G : Group) (c : ℕ) : ℕ :=
  Nat.sub (Nat.add (S.offset G) (S.colP G c)) (S.colN G c)

/-- The test that `offset` is large enough for the column `c`. -/
def offOk (S : GroupData) (G : Group) (c : ℕ) : Bool :=
  Nat.ble (S.colN G c) (Nat.add (S.offset G) (S.colP G c))

/-- The sum of `(a - m) f` over the columns with `m ≤ a`, where `a` is the number of the
coefficient and `f` the value of the column. -/
def dotP (a : ℕ → ℕ) (m : ℕ) (f γ : ℕ → ℕ) (v : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun b _ ih => withNat (fun g => bif Nat.ble m (a g) then withNat (fun c =>
    Nat.add (Nat.mul (Nat.sub (a g) m) (f c)) ih) (γ b.1) else ih) b.2) v

/-- The sum of `(m - a) f` over the other columns. -/
def dotN (a : ℕ → ℕ) (m : ℕ) (f γ : ℕ → ℕ) (v : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun b _ ih => withNat (fun g => bif Nat.ble m (a g) then ih else withNat (fun c =>
    Nat.add (Nat.mul (Nat.sub m (a g)) (f c)) ih) (γ b.1)) b.2) v

theorem dot_sub (a : ℕ → ℕ) (m : ℕ) (f γ : ℕ → ℕ) (b : ℕ × ℕ) (v : List (ℕ × ℕ)) :
    (dotP a m f γ (b :: v) : ℤ) - dotN a m f γ (b :: v) =
      ((a b.2 : ℤ) - m) * f (γ b.1) + ((dotP a m f γ v : ℤ) - dotN a m f γ v) := by
  change ((withNat (fun g => bif Nat.ble m (a g) then withNat (fun c =>
      Nat.add (Nat.mul (Nat.sub (a g) m) (f c)) (dotP a m f γ v)) (γ b.1) else
        dotP a m f γ v) b.2 : ℕ) : ℤ) -
    (withNat (fun g => bif Nat.ble m (a g) then dotN a m f γ v else withNat (fun c =>
      Nat.add (Nat.mul (Nat.sub m (a g)) (f c)) (dotN a m f γ v)) (γ b.1)) b.2 : ℕ) = _
  rw [withNat_eq, withNat_eq, withNat_eq, withNat_eq]
  cases h : Nat.ble m (a b.2) with
  | false =>
    have h1 : a b.2 ≤ m := by
      by_contra h2
      rw [Nat.ble_eq_true_of_le (by omega)] at h
      exact Bool.noConfusion h
    change (dotP a m f γ v : ℤ) - (((m - a b.2) * f (γ b.1) + dotN a m f γ v : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub h1]
    ring
  | true =>
    have h1 : m ≤ a b.2 := Nat.le_of_ble_eq_true h
    change (((a b.2 - m) * f (γ b.1) + dotP a m f γ v : ℕ) : ℤ) - (dotN a m f γ v : ℤ) = _
    push_cast [Nat.cast_sub h1]
    ring

variable {S : GroupData} {G : Group} {R : Reader S.B} {γ : ℕ → ℕ} {v : List (ℕ × ℕ)}

/-- The value of a list of columns, as a difference of two natural numbers. -/
def sumVal (S : GroupData) (G : Group) (R : Reader S.B) (γ : ℕ → ℕ) (v : List (ℕ × ℕ)) : ℤ :=
  Int.sub
    (Int.ofNat (Nat.add (dotP R.num R.mid (S.colV G) γ v)
      (Nat.mul (S.offset G) (dotN R.num R.mid (fun _ => 1) γ v))))
    (Int.ofNat (Nat.add (dotN R.num R.mid (S.colV G) γ v)
      (Nat.mul (S.offset G) (dotP R.num R.mid (fun _ => 1) γ v))))

theorem colV_eq {c : ℕ} (h : S.offOk G c = true) :
    (S.colV G c : ℤ) - S.offset G = S.colVal G c := by
  have h1 : S.colN G c ≤ S.offset G + S.colP G c := Nat.le_of_ble_eq_true h
  have h2 : S.colV G c = S.offset G + S.colP G c - S.colN G c := rfl
  rw [colVal_eq, h2, Nat.cast_sub h1]
  push_cast
  ring

theorem sumVal_eq : ∀ v : List (ℕ × ℕ), (∀ b ∈ v, S.offOk G (γ b.1) = true) →
    S.sumVal G R γ v =
      List.rec 0 (fun b _ ih => Int.add (Int.mul (R.val b.2) (S.colVal G (γ b.1))) ih) v
  | [], _ => by
    change ((0 + S.offset G * 0 : ℕ) : ℤ) - ((0 + S.offset G * 0 : ℕ) : ℤ) = 0
    simp
  | b :: v, h => by
    have h1 := sumVal_eq v fun b' hb => h b' (List.mem_cons_of_mem _ hb)
    have h2 := dot_sub R.num R.mid (S.colV G) γ b v
    have h3 := dot_sub R.num R.mid (fun _ => 1) γ b v
    change _ = R.val b.2 * S.colVal G (γ b.1) + _
    rw [← h1, ← colV_eq (h b List.mem_cons_self), Reader.val]
    have h4 (w : List (ℕ × ℕ)) : S.sumVal G R γ w =
        ((dotP R.num R.mid (S.colV G) γ w : ℤ) - dotN R.num R.mid (S.colV G) γ w) -
          S.offset G * ((dotP R.num R.mid (fun _ => 1) γ w : ℤ) -
            dotN R.num R.mid (fun _ => 1) γ w) := by
      change ((_ + _ * _ : ℕ) : ℤ) - ((_ + _ * _ : ℕ) : ℤ) = _
      push_cast
      ring
    rw [h4, h4, h2, h3]
    push_cast
    ring

/-- The form of a list of columns with packed coefficients; `γ` gives the numbers of the
columns. -/
def rform (R : Reader S.B) (γ : ℕ → ℕ) (v : List (ℕ × ℕ)) : Form :=
  v.map fun b => (γ b.1, R.pol b.2)

/-- **The test that the common denominator times a form plus the combination `o` is zero.** -/
def sumOk (S : GroupData) (G : Group) (R : Reader S.B) (γ : ℕ → ℕ) (v : List (ℕ × ℕ)) (o : Cmb) :
    Bool :=
  and (colsOk R.ok (fun c => and (S.colOk G c) (S.offOk G c)) γ v)
    (and (and (Nat.ble (Nat.add R.len G.D') G.D) (and (Cmb.back G.κ G.ι o) (Cmb.fits G.D o)))
      (and (Nat.ble (Nat.succ (Nat.add (Cmb.abs o) (Nat.mul v.length (Nat.mul R.bd G.A))))
          (Nat.pow 2 S.B))
        (Int.beq' (Int.add (Cmb.ev (Nat.pow 2 S.B) (Nat.mul S.B G.D) G.κ o)
          (S.sumVal G R γ v)) 0)))

/-- One term of a relation, with the common denominator. -/
def term (S : GroupData) (G : Group) (R : Reader S.B) (c g : ℕ) : List ℤ × Form :=
  bif Nat.ble S.N c then (mulL (R.pol g) (S.ppol (G.dc (G.cl (c - S.N))) (G.cof (G.cl (c - S.N)))),
      S.n (c - S.N))
    else (mulL (R.pol g) (S.ppol G.l G.lam), [(c, [1])])

/-- The solution which the data describe, for the relations `f` and the blocks `b`. -/
def solution (S : GroupData) (f : ℕ → Form) (B : ℕ) (b : ℕ → ℕ) : Solution where
  m := S.m
  o j := S.N + j
  pos c := bif Nat.ble S.N c then Nat.sub c S.N else S.m
  q := S.q
  n := S.n
  f := f
  B := B
  b := b

variable {n : ℕ} {p : ℕ × ℕ}

theorem pok_spec (hs : sumFits S.B S.h S.k = true) (h : S.pok n p = true) :
    evZ ((2 ^ S.B : ℕ) : ℤ) (S.ppol n p) = pval p ∧ absSum (S.ppol n p) ≤ psum S.B p := by
  simp only [pok, Bool.and_eq_true] at h
  have h1 : n ≤ S.k := Nat.le_of_ble_eq_true h.1
  have h2 := sumFits_mono hs h1
  exact ⟨evZ_digZ h2 h.2.1 h.2.2, absSum_digZ h2 h.2.1 h.2.2⟩
where
  /-- Fewer digits have a smaller sum. -/
  sumFits_mono {B h k n : ℕ} (hs : sumFits B h k = true) (hn : n ≤ k) :
      sumFits B h n = true := by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hs
    have h2 : k * 2 ^ h < 2 ^ B - 1 := Nat.blt_eq.mp h2
    exact (Bool.and_eq_true _ _).mpr
      ⟨h1, Nat.blt_eq.mpr ((Nat.mul_le_mul_right _ hn).trans_lt h2)⟩

theorem zeroL_ne {X : ℤ} {l : List ℤ} (h : evZ X l ≠ 0) : zeroL l = false := by
  rw [Bool.eq_false_iff]
  intro h0
  refine h ?_
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h0
    rw [evZ_cons, (Int.beq'_eq _ _).mp h1, zero_add]
    by_cases h3 : evZ X l = 0
    · rw [h3, mul_zero]
    · rw [ih h3 h2, mul_zero]

theorem den_ne (hs : sumFits S.B S.h S.k = true) {j : ℕ} (h : S.entryOk j = true) :
    zeroL (S.q j) = false := by
  simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine zeroL_ne (X := ((2 ^ S.B : ℕ) : ℤ)) fun h0 => ?_
  rw [q, (pok_spec hs h.1.1).1] at h0
  exact Bool.false_ne_true (h.1.2.symm.trans ((Int.beq'_eq _ _).mpr h0))

theorem lam_ne (hs : sumFits S.B S.h S.k = true) (h : S.lamOk G = true) :
    zeroL (S.ppol G.l G.lam) = false := by
  simp only [lamOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine zeroL_ne (X := ((2 ^ S.B : ℕ) : ℤ)) fun h0 => ?_
  rw [(pok_spec hs h.1.1).1] at h0
  exact Bool.false_ne_true (h.1.2.symm.trans ((Int.beq'_eq _ _).mpr h0))

/-- The quotient times the denominator is the common denominator. -/
theorem cof_mul (hs : sumFits S.B S.h S.k = true) (hl : S.lamOk G = true) {j : ℕ}
    (hj : S.entryOk j = true) (h : S.pairOk G j = true) (x : ℝ) :
    evp (S.ppol (G.dc (G.cl j)) (G.cof (G.cl j))) x * evp (S.q j) x =
      evp (S.ppol G.l G.lam) x := by
  simp only [entryOk, lamOk, pairOk, Bool.and_eq_true] at hj hl h
  obtain ⟨-, h1, h2, h3, -⟩ := h
  obtain ⟨h4, h5⟩ := pok_spec hs h1
  obtain ⟨h6, h7⟩ := pok_spec hs hj.1.1
  obtain ⟨h8, h9⟩ := pok_spec hs hl.1.1
  have h2 := (Int.beq'_eq _ _).mp h2
  have h3 : psum S.B (G.cof (G.cl j)) * psum S.B (S.den j) + psum S.B G.lam < 2 ^ S.B :=
    Nat.le_of_ble_eq_true h3
  have h10 : zeroL (addL (mulL (S.ppol (G.dc (G.cl j)) (G.cof (G.cl j))) (S.q j))
      (scaleL (-1) (S.ppol G.l G.lam))) = true := by
    refine zeroL_of_evZ (X := 2 ^ S.B) ?_ ?_
    · refine (absSum_addL_le _ _).trans_lt (lt_of_le_of_lt ?_ h3)
      rw [absSum_neg]
      exact Nat.add_le_add ((absSum_mulL_le _ _).trans (Nat.mul_le_mul h5 h7)) h9
    · rw [evZ_addL, evZ_neg, (isEval_evZ _).mul, h4, h8, q, h6]
      change Int.mul _ _ + _ = 0
      rw [h2, add_neg_cancel]
  have h11 := evp_of_zeroL h10 x
  rw [evp_addL, evp_mulL, evp_scaleL] at h11
  push_cast at h11
  linarith

/-- All that a term of a relation satisfies. -/
theorem term_spec (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hl : S.lamOk G = true) (hD : R.len + G.D' ≤ G.D) {c g : ℕ} (hg : R.ok g = true)
    (hc : S.colOk G c = true) :
    (∀ u ∈ (S.term G R c g).2, G.ι (G.κ u.1) = u.1) ∧
    ((S.term G R c g).1.length ≤ G.D ∧
      ∀ u ∈ (S.term G R c g).2, (S.term G R c g).1.length + u.2.length ≤ G.D) ∧
    absSum (S.term G R c g).1 * (S.term G R c g).2.abs ≤ R.bd * G.A ∧
    evZ ((2 ^ S.B : ℕ) : ℤ) (S.term G R c g).1 * (S.term G R c g).2.sum
        (evZ ((2 ^ S.B : ℕ) : ℤ)) (fun j => ((2 : ℤ) ^ (S.B * G.D)) ^ G.κ j) =
      R.val g * S.colVal G c ∧
    ∀ (f : ℕ → Form) (B : ℕ) (b : ℕ → ℕ) (x : ℝ) (V : ℕ → ℝ), (S.solution f B b).At x V →
      evp (S.term G R c g).1 x * (S.term G R c g).2.sum (fun l => evp l x) V =
        evp (S.ppol G.l G.lam) x * (evp (R.pol g) x * V c) := by
  have hr := R.length_le g
  have ha := R.abs_le g hg
  have hl' := hl
  simp only [lamOk, Bool.and_eq_true] at hl'
  obtain ⟨⟨l1, -⟩, l2, l3, l6⟩ := hl'
  obtain ⟨l6, l7⟩ := places_spec l6
  have l2 : G.l + 1 ≤ G.D' := Nat.le_of_ble_eq_true l2
  have l3 : psum S.B G.lam ≤ G.A := Nat.le_of_ble_eq_true l3
  obtain ⟨l4, l5⟩ := pok_spec hs l1
  cases hN : Nat.ble S.N c with
  | false =>
    rw [colOk, hN] at hc
    have hc : G.ι (G.κ c) = c := Nat.eq_of_beq_eq_true hc
    simp only [term, hN, Bool.cond_false]
    have h1 := length_mulL_le (R.pol g) (S.ppol G.l G.lam)
    have h2 : (S.ppol G.l G.lam).length = G.l := length_digZ _ _
    refine ⟨?_, ⟨by omega, ?_⟩, ?_, ?_, ?_⟩
    · intro u hu
      rw [List.mem_singleton.1 hu]
      exact hc
    · intro u hu
      rw [List.mem_singleton.1 hu]
      change _ + 1 ≤ _
      omega
    · change _ * 1 ≤ _
      rw [mul_one]
      exact (absSum_mulL_le _ _).trans (Nat.mul_le_mul ha (l5.trans l3))
    · rw [(isEval_evZ _).mul, R.val_spec g hg, l4, colVal, hN]
      simp only [Form.sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change _ = R.val g * (pval G.lam * ((2 ^ (S.B * G.D * G.κ c) : ℕ) : ℤ))
      rw [show evZ ((2 ^ S.B : ℕ) : ℤ) [1] = 1 by simp [evZ], pow_mul]
      push_cast
      ring
    · intro f B b x V _
      simp only [Form.sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        evp_mulL, evp_cons, evp_nil]
      push_cast
      ring
  | true =>
    rw [colOk, hN] at hc
    have hc : S.pairOk G (c - S.N) = true := hc
    simp only [term, hN, Bool.cond_true]
    set j := c - S.N with hj
    have hc' := hc
    simp only [pairOk, Bool.and_eq_true] at hc'
    obtain ⟨p1, p2, -, -, p3, p4, p5⟩ := hc'
    have p1 : j < S.m := Nat.le_of_ble_eq_true p1
    have p4 : G.dc (G.cl j) + S.d j ≤ G.D' := Nat.le_of_ble_eq_true p4
    have p5 : psum S.B (G.cof (G.cl j)) * S.s j ≤ G.A := Nat.le_of_ble_eq_true p5
    have he := h j p1
    have he' := he
    simp only [entryOk, Bool.and_eq_true] at he'
    obtain ⟨-, e1, e2, e3⟩ := he'
    have e1 := pok_spec.sumFits_mono hs (Nat.le_of_ble_eq_true e1)
    have e3 : (S.ent j).sum S.B S.h (S.d j) j ≤ S.s j := Nat.le_of_ble_eq_true e3
    obtain ⟨p6, p7⟩ := pok_spec hs p2
    have h1 := length_mulL_le (R.pol g) (S.ppol (G.dc (G.cl j)) (G.cof (G.cl j)))
    have h2 : (S.ppol (G.dc (G.cl j)) (G.cof (G.cl j))).length = G.dc (G.cl j) :=
      length_digZ _ _
    refine ⟨fun u hu => l6 _ (SExp.bit_of_chk e2 p3 u hu), ⟨by omega, ?_⟩, ?_, ?_, ?_⟩
    · intro u hu
      rw [SExp.length_form _ u hu]
      omega
    · refine (Nat.mul_le_mul ((absSum_mulL_le _ _).trans (Nat.mul_le_mul ha p7))
        ((SExp.abs_form e1 e2).trans e3)).trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ p5
    · rw [(isEval_evZ _).mul, R.val_spec g hg, p6, colVal, hN, n, ← SExp.val_eq e1 l7 e2 p3]
      exact mul_assoc _ _ _
    · intro f B b x V hV
      have h3 := (hV j p1).2
      have h4 := cof_mul hs hl he hc x
      change evp (S.q j) x * V (S.N + j) = (S.n j).sum _ V at h3
      rw [hj, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true hN), ← hj] at h3
      rw [← h3, evp_mulL, ← h4]
      ring
/-- **A relation that passes the test**, for all values with the expressions of the solution. -/
theorem sumOk_sound (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hl : S.lamOk G = true) {o : Cmb} (ht : S.sumOk G R γ v o = true) {f : ℕ → Form} {B : ℕ}
    {b : ℕ → ℕ} {x : ℝ} {V : ℕ → ℝ} (hV : (S.solution f B b).At x V) :
    evp (S.ppol G.l G.lam) x * (rform R γ v).sum (fun l => evp l x) V +
      o.sum (fun l => evp l x) V = 0 := by
  simp only [sumOk, colsOk_eq, Bool.and_eq_true] at ht
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩ := ht
  have h2 : R.len + G.D' ≤ G.D := Nat.le_of_ble_eq_true h2
  have h5 : o.abs + v.length * (R.bd * G.A) < 2 ^ S.B := Nat.le_of_ble_eq_true h5
  have key (b) (hb : b ∈ v) := by
    have h7 := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 h1 b hb)
    exact term_spec hs h hl h2 h7.1 ((Bool.and_eq_true _ _).mp h7.2).1
  rw [sumVal_eq v fun b hb => ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 h1 b hb)).2).2] at h6
  set c : Cmb := v.map fun b => S.term G R (γ b.1) b.2 with hc
  have h7 : ∀ w : List (ℕ × ℕ), (∀ b ∈ w, b ∈ v) →
      Cmb.abs (w.map fun b => S.term G R (γ b.1) b.2) ≤ w.length * (R.bd * G.A) := by
    intro w
    induction w with
    | nil => exact fun _ => Nat.zero_le _
    | cons b w ih =>
      intro hw
      have h8 := ih fun b' hb' => hw b' (List.mem_cons_of_mem _ hb')
      rw [List.length_cons, add_mul, one_mul, add_comm]
      exact Nat.add_le_add (key b (hw b List.mem_cons_self)).2.2.1 h8
  have h7 : c.abs ≤ v.length * (R.bd * G.A) := h7 v fun _ hb => hb
  have h8 : (o ++ c).abs < 2 ^ S.B := by
    have h9 (a a' : Cmb) : Cmb.abs (a ++ a') = a.abs + a'.abs := by
      induction a with
      | nil => exact (Nat.zero_add _).symm
      | cons q a ih =>
        change _ + Cmb.abs (a ++ a') = _ + Cmb.abs a + _
        rw [ih, add_assoc]
    rw [h9]
    omega
  have h9 : (o ++ c).fits G.D = true := by
    rw [Cmb.fits, List.all_append, Bool.and_eq_true]
    refine ⟨h4, List.all_eq_true.2 fun q hq => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h10, h11⟩ := (key b hb).2.1
    exact (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le h10,
      List.all_eq_true.2 fun u hu => Nat.ble_eq_true_of_le (h11 u hu)⟩
  have h10 (q) (hq : q ∈ o ++ c) (u) (hu : u ∈ q.2) : G.ι (G.κ u.1) = u.1 := by
    rcases List.mem_append.1 hq with hq | hq
    · exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h3 q hq) u hu)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      exact (key b hb).1 u hu
  have h11 : ∀ w : List (ℕ × ℕ), (∀ b ∈ w, b ∈ v) →
      Cmb.sum (evZ ((2 ^ S.B : ℕ) : ℤ)) (fun j => ((2 : ℤ) ^ (S.B * G.D)) ^ G.κ j)
        (w.map fun b => S.term G R (γ b.1) b.2) =
      List.rec 0 (fun b _ ih => Int.add (Int.mul (R.val b.2) (S.colVal G (γ b.1))) ih) w := by
    intro w
    induction w with
    | nil => exact fun _ => rfl
    | cons b w ih =>
      intro hw
      have h8 := ih fun b' hb' => hw b' (List.mem_cons_of_mem _ hb')
      rw [Cmb.sum] at h8
      rw [Cmb.sum, List.map_cons, List.map_cons, List.sum_cons]
      exact congrArg₂ (· + ·) (key b (hw b List.mem_cons_self)).2.2.2.1 h8
  have h12 := Cmb.sum_eq_zero_at h10 h9 h8 (by
    rw [Cmb.sum_append, hc, h11 v fun _ hb => hb, ← Cmb.ev_eq]
    exact (Int.beq'_eq _ _).mp h6) x V
  rw [Cmb.sum_append, add_comm] at h12
  rw [← h12]
  congr 1
  rw [hc, Cmb.sum, List.map_map, rform, Form.sum, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun b hb =>
    ((key b hb).2.2.2.2 f B _ x V hV).symm)

/-- **A relation that passes the test is solved** by the expressions. -/
theorem solves (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hl : S.lamOk G = true) (ht : S.sumOk G R γ v [] = true) (f : ℕ → Form) (B : ℕ)
    (b : ℕ → ℕ) : (S.solution f B b).Solves (rform R γ v) := by
  obtain ⟨Z, hZ⟩ := SolvedData.finite_zeros (lam_ne hs hl)
  refine ⟨Z, fun x hx V hV => ?_⟩
  have h1 := sumOk_sound hs h hl ht hV
  rw [show Cmb.sum (fun l => evp l x) V [] = 0 from rfl, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (hZ x hx)

/-- **A form that passes the test reduces to the row `r`**: the common denominator times the form
is `g` times the row. -/
theorem reduces (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hl : S.lamOk G = true) {g : List ℤ} {r : Form}
    (ht : S.sumOk G R γ v [(scaleL (-1) g, r)] = true) (f : ℕ → Form) (B : ℕ) (b : ℕ → ℕ) :
    (S.solution f B b).Reduces (S.ppol G.l G.lam) g (rform R γ v) r := by
  refine ⟨∅, fun x _ V hV => ?_⟩
  have h1 := sumOk_sound hs h hl ht hV
  simp only [Cmb.sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evp_scaleL] at h1
  push_cast at h1
  linarith

/-! ### Relations in a table -/

/-- A relation: the box of its coefficients, the order in `d - 4`, and the columns with the packed
coefficients. -/
structure PackedRel where
  P : Box
  t : ℕ
  v : List (ℕ × ℕ)

/-- The form of a relation; `γ` gives the numbers of the columns. -/
def PackedRel.form (γ : ℕ → ℕ) (r : PackedRel) : Form :=
  r.v.map fun b => (γ b.1, coefL r.P b.2 r.t)

/-- The test of a relation whose coefficients are at most `2 ^ c`. -/
def relOk (S : GroupData) (G : Group) (γ : ℕ → ℕ) (c : ℕ) (r : PackedRel) : Bool :=
  if h : boxOk r.P r.t c = true then S.sumOk G (boxReader r.P S.B r.t c h) γ r.v [] else false

/-- The test of the numbers from `a` on, below `a + n`. -/
def rangeAll (p : ℕ → Bool) (a n : ℕ) : Bool :=
  Nat.rec true (fun k ih => and (p (Nat.add a k)) ih) n

theorem rangeAll_spec {p : ℕ → Bool} {a : ℕ} : ∀ {n : ℕ}, rangeAll p a n = true →
    Range (fun i => p i = true) a (a + n)
  | 0, _ => fun i h1 h2 => absurd h2 (not_lt.2 h1)
  | n + 1, h => fun i h1 h2 => by
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < (a + n).succ from h2) with h5 | rfl
    · exact rangeAll_spec h4 i h1 h5
    · exact h3

/-- **The relations of a group are solved** by the expressions. -/
theorem range_solves (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hl : S.lamOk G = true) {rel : ℕ → PackedRel} {a k c : ℕ}
    (ht : rangeAll (fun i => S.relOk G γ c (rel i)) a k = true) (f : ℕ → Form) (B : ℕ)
    (b : ℕ → ℕ) :
    Range (fun i => (S.solution f B b).Solves ((rel i).form γ)) a (a + k) := by
  intro i h1 h2
  have h3 := rangeAll_spec ht i h1 h2
  dsimp only [relOk] at h3
  split_ifs at h3 with h4
  exact solves hs h hl h3 f B b

end GroupData

end

end QED.FourLoop.LoopB.Passage
