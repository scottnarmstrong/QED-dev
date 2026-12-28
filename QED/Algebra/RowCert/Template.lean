/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Num
public import QED.Algebra.CompactCert.Label
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificates by rows: the terms of a relation from its seed

The kernel generates the terms of a relation from the digits of the seed `κ`. For this the
relation is written as a list of `Tm`, with integers as coefficients, and `Tpl.body` are its terms
for given digits. The words of the coefficients are computed as natural numbers.

* `tmOk` compares such a term with a term `Term`, up to a common factor `D`.
* `Tm.word_spec`: the word stands for the coefficient.
* `step_lin`, `step_force`, …: a function with numerals computes the terms of a template.
* `tmOk_iff`: if the comparison accepts, then `D` times the coefficient is the coefficient of the
  `Term`.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open Finset
open QED.Algebra.CompactCert (force force_eq rec_eq dgt idx comp var Term digit digit_eq dgt_lt)

/-! ### Templates -/

/-- A term of a template: the shift `s`, and the coefficient `c + Σ l_j n_j` with the digits `n_j`
of the seed. A coefficient `(a, c, b)` is `a + c y + b x`. -/
structure Tm where
  /-- The shift, increased by the constant `U`. -/
  s : Nat
  /-- The constant part of the coefficient. -/
  c : Int × Int × Int
  /-- The numbers `j` of the digits with their factors. -/
  l : List (Nat × Int × Int × Int)

/-- The word of a coefficient, without the word of the coefficient `0`. -/
def num3 (c : Int × Int × Int) : Int :=
  Int.add (Int.mul c.1 (Int.ofNat (nat_lit 4294967296)))
    (Int.add (Int.mul c.2.1 (Int.ofNat (nat_lit 65536))) c.2.2)

/-- The word of the coefficient for the digits `d`, before the negative parts are subtracted. -/
def Tm.wordP (m : Tm) (d : Nat → Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (Int.toNat (Int.add (Int.ofNat zeroW) (num3 m.c)))
    (fun u _ ih => force (Int.toNat (num3 u.2)) fun p => cif Nat.beq p (nat_lit 0) then ih
      else Nat.add ih (Nat.mul (d u.1) p)) m.l

/-- The word of the coefficient for the digits `d`. -/
def Tm.word (m : Tm) (d : Nat → Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (m.wordP d)
    (fun u _ ih => force (Int.toNat (Int.neg (num3 u.2))) fun p => cif Nat.beq p (nat_lit 0) then ih
      else Nat.sub ih (Nat.mul (d u.1) p)) m.l

/-- The digit `j` of `κ`. -/
def digK (κ j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight κ (Nat.mul (nat_lit 4) j)) (nat_lit 16)

/-- The terms of the template for the digits `d`. -/
def Tpl.body (d : Nat → Nat) (tp : List Tm) : Terms :=
  List.rec .nil (fun m _ ih => .lin m.s (m.word d) ih) tp

theorem digK_eq (κ : ℕ) : digK κ = dgt κ := funext fun j => digit_eq κ j

/-! ### Proofs that a function computes the terms of a template

For a template the function which the kernel evaluates is written out, with numerals. These lemmas
show, step by step, that it computes the terms. The two sides cannot be compared by reduction for
variable digits, because this would unfold products with large numbers. -/

section Steps

variable {d : ℕ → ℕ} {a b c : ℤ} {j p w w' n s : ℕ} {l : List (ℕ × ℤ × ℤ × ℤ)} {tp : List Tm}
  {r : Terms}

theorem step_force (v : ℕ) (f : ℕ → Terms) (t : Terms) (h : f v = t) : force v f = t := by
  rw [force_eq, h]

/-- The positive parts of the entries `l`, added to `n`. -/
def goP (d : ℕ → ℕ) (n : ℕ) (l : List (ℕ × ℤ × ℤ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => Nat) n
    (fun u _ ih => force (Int.toNat (num3 u.2)) fun p => cif Nat.beq p (nat_lit 0) then ih
      else Nat.add ih (Nat.mul (d u.1) p)) l

/-- The negative parts of the entries `l`, subtracted from `n`. -/
def goN (d : ℕ → ℕ) (n : ℕ) (l : List (ℕ × ℤ × ℤ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => Nat) n
    (fun u _ ih => force (Int.toNat (Int.neg (num3 u.2))) fun p => cif Nat.beq p (nat_lit 0) then ih
      else Nat.sub ih (Nat.mul (d u.1) p)) l

theorem goP_nil (d : ℕ → ℕ) (n : ℕ) : goP d n [] = n := rfl

theorem goN_nil (d : ℕ → ℕ) (n : ℕ) : goN d n [] = n := rfl

theorem goP_skip (h : Nat.beq (Int.toNat (num3 (a, b, c))) 0 = true) (ih : goP d n l = w) :
    goP d n ((j, a, b, c) :: l) = w := by
  have h1 : goP d n ((j, a, b, c) :: l) = force (Int.toNat (num3 (a, b, c))) fun p =>
    cif Nat.beq p 0 then goP d n l else Nat.add (goP d n l) (Nat.mul (d j) p) := rfl
  rw [h1, force_eq, rec_eq, ite_eq_left h, ih]

theorem goP_add (h : Nat.beq (Int.toNat (num3 (a, b, c))) p = true)
    (hp : Nat.beq p 0 = false) (ih : goP d n l = w) :
    goP d n ((j, a, b, c) :: l) = Nat.add w (Nat.mul (d j) p) := by
  have h1 : goP d n ((j, a, b, c) :: l) = force (Int.toNat (num3 (a, b, c))) fun p =>
    cif Nat.beq p 0 then goP d n l else Nat.add (goP d n l) (Nat.mul (d j) p) := rfl
  rw [h1, force_eq, rec_eq, Nat.eq_of_beq_eq_true h, ite_eq_right (by rw [hp]; decide), ih]

theorem goN_skip (h : Nat.beq (Int.toNat (Int.neg (num3 (a, b, c)))) 0 = true)
    (ih : goN d n l = w) : goN d n ((j, a, b, c) :: l) = w := by
  have h1 : goN d n ((j, a, b, c) :: l) = force (Int.toNat (Int.neg (num3 (a, b, c)))) fun p =>
    cif Nat.beq p 0 then goN d n l else Nat.sub (goN d n l) (Nat.mul (d j) p) := rfl
  rw [h1, force_eq, rec_eq, ite_eq_left h, ih]

theorem goN_sub (h : Nat.beq (Int.toNat (Int.neg (num3 (a, b, c)))) p = true)
    (hp : Nat.beq p 0 = false) (ih : goN d n l = w) :
    goN d n ((j, a, b, c) :: l) = Nat.sub w (Nat.mul (d j) p) := by
  have h1 : goN d n ((j, a, b, c) :: l) = force (Int.toNat (Int.neg (num3 (a, b, c)))) fun p =>
    cif Nat.beq p 0 then goN d n l else Nat.sub (goN d n l) (Nat.mul (d j) p) := rfl
  rw [h1, force_eq, rec_eq, Nat.eq_of_beq_eq_true h, ite_eq_right (by rw [hp]; decide), ih]

theorem step_nil (d : ℕ → ℕ) : Terms.nil = Tpl.body d [] := rfl

theorem step_lin
    (hc : Nat.beq (Int.toNat (Int.add (Int.ofNat zeroW) (num3 (a, b, c)))) n = true)
    (h1 : goP d n l = w) (h2 : goN d w l = w') (ih : r = Tpl.body d tp) :
    Terms.lin s w' r = Tpl.body d (⟨s, (a, b, c), l⟩ :: tp) := by
  have h : Tpl.body d (⟨s, (a, b, c), l⟩ :: tp) = Terms.lin s
    (goN d (goP d (Int.toNat (Int.add (Int.ofNat zeroW) (num3 (a, b, c)))) l) l)
      (Tpl.body d tp) := rfl
  rw [h, Nat.eq_of_beq_eq_true hc, h1, h2, ih]

end Steps

/-! ### The words -/

/-- The part `e` of a coefficient, for `e = 0, 1, 2` the factor of `1`, `y`, `x`. -/
def part3 (c : ℤ × ℤ × ℤ) : ℕ → ℤ
  | 0 => c.1
  | 1 => c.2.1
  | _ => c.2.2

/-- The part `e` of the coefficient for the digits `d`. -/
def Tm.part (m : Tm) (d : ℕ → ℕ) (e : ℕ) : ℤ :=
  part3 m.c e + (m.l.map fun u => part3 u.2 e * d u.1).sum

/-- The sum of the absolute values in the part `e`, for digits up to `15`. -/
def Tm.size (m : Tm) (e : ℕ) : ℕ :=
  (part3 m.c e).natAbs + (m.l.map fun u => (part3 u.2 e).natAbs * 15).sum

theorem Tm.abs_part_le (m : Tm) {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 15) (e : ℕ) :
    |m.part d e| ≤ m.size e := by
  unfold Tm.part Tm.size
  have h : |(m.l.map fun u => part3 u.2 e * d u.1).sum| ≤
      ((m.l.map fun u => (part3 u.2 e).natAbs * 15).sum : ℕ) := by
    induction m.l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_mul, Nat.abs_cast, Nat.cast_mul, Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd u.1) (abs_nonneg _)
  rw [Nat.cast_add, Int.natCast_natAbs]
  exact (abs_add_le _ _).trans (by gcongr)

theorem num3_eq (c : ℤ × ℤ × ℤ) : num3 c = c.1 * 4294967296 + (c.2.1 * 65536 + c.2.2) := rfl

theorem Tm.word_eq (m : Tm) (d : ℕ → ℕ) (h0 : 0 ≤ 4611686020574904320 + num3 m.c)
    (h : 0 ≤ 4611686020574904320 + num3 (m.part d 0, m.part d 1, m.part d 2)) :
    (m.word d : ℤ) = 4611686020574904320 + num3 (m.part d 0, m.part d 1, m.part d 2) := by
  have h1 : ∀ l : List (ℕ × ℤ × ℤ × ℤ), (List.rec (motive := fun _ => ℕ)
      (Int.toNat (Int.add (Int.ofNat zeroW) (num3 m.c)))
      (fun u _ ih => force (Int.toNat (num3 u.2)) fun p => cif Nat.beq p 0 then ih
        else Nat.add ih (Nat.mul (d u.1) p)) l : ℕ) =
      4611686020574904320 + num3 m.c + ((l.map fun u => d u.1 * (num3 u.2).toNat).sum : ℕ) := by
    intro l
    induction l with
    | nil =>
      change ((4611686020574904320 + num3 m.c).toNat : ℤ) = _
      rw [Int.toNat_of_nonneg h0]; simp
    | cons u l ih =>
      simp only [force_eq, rec_eq] at ih ⊢
      rw [List.map_cons, List.sum_cons]
      split_ifs with h2
      · rw [ih, Nat.eq_of_beq_eq_true h2, mul_zero, zero_add]
      · change ((_ + d u.1 * _ : ℕ) : ℤ) = _
        rw [Nat.cast_add, ih]; push_cast; ring
  have h2 : ∀ (w : ℕ) (l : List (ℕ × ℤ × ℤ × ℤ)), (List.rec (motive := fun _ => ℕ) w
      (fun u _ ih => force (Int.toNat (Int.neg (num3 u.2))) fun p => cif Nat.beq p 0 then ih
        else Nat.sub ih (Nat.mul (d u.1) p)) l : ℕ) =
      w - (l.map fun u => d u.1 * (-num3 u.2).toNat).sum := by
    intro w l
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [force_eq, rec_eq] at ih ⊢
      rw [List.map_cons, List.sum_cons]
      split_ifs with h2
      · have h3 : (-num3 u.2).toNat = 0 := Nat.eq_of_beq_eq_true h2
        rw [ih, h3, mul_zero, zero_add]
      · change _ - d u.1 * (-num3 u.2).toNat = _
        rw [ih]; omega
  have h3 : ((m.l.map fun u => d u.1 * (num3 u.2).toNat).sum : ℤ) -
      (m.l.map fun u => d u.1 * (-num3 u.2).toNat).sum + num3 m.c =
        num3 (m.part d 0, m.part d 1, m.part d 2) := by
    have h4 : ∀ l : List (ℕ × ℤ × ℤ × ℤ),
        (((l.map fun u => d u.1 * (num3 u.2).toNat).sum : ℕ) : ℤ) -
        ((l.map fun u => d u.1 * (-num3 u.2).toNat).sum : ℕ) =
          num3 ((l.map fun u => part3 u.2 0 * d u.1).sum, (l.map fun u => part3 u.2 1 * d u.1).sum,
            (l.map fun u => part3 u.2 2 * d u.1).sum) := by
      intro l
      induction l with
      | nil => simp [num3_eq]
      | cons u l ih =>
        have h5 : ((num3 u.2).toNat : ℤ) - (-num3 u.2).toNat = num3 u.2 := by omega
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
        have h6 := num3_eq u.2
        generalize num3 u.2 = q at h5 h6 ⊢
        rw [num3_eq] at ih ⊢
        simp only [part3] at ih ⊢
        linear_combination ih + (d u.1 : ℤ) * (h5.trans h6)
    rw [h4, num3_eq, num3_eq, num3_eq]
    simp only [Tm.part, part3]
    ring
  have h5 := h1 m.l
  have h6 := h2 (m.wordP d) m.l
  change m.word d = _ at h6
  change (m.wordP d : ℤ) = _ at h5
  rw [h6]
  omega

/-- **The word stands for the coefficient.** -/
theorem Tm.word_spec (m : Tm) {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 15) (h0 : m.size 0 < 2 ^ 30)
    (h1 : m.size 1 < 2 ^ 15) (h2 : m.size 2 < 2 ^ 15) :
    ((dig1 (m.word d) : ℤ) = 2 ^ 30 + m.part d 0) ∧ ((digY (m.word d) : ℤ) = 2 ^ 15 + m.part d 1) ∧
      ((digX (m.word d) : ℤ) = 2 ^ 15 + m.part d 2) := by
  have a0 := abs_le.1 (m.abs_part_le hd 0)
  have a1 := abs_le.1 (m.abs_part_le hd 1)
  have a2 := abs_le.1 (m.abs_part_le hd 2)
  have b (e : ℕ) : |part3 m.c e| ≤ m.size e := by
    rw [Tm.size, Nat.cast_add, Int.natCast_natAbs]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have b0 := abs_le.1 (b 0)
  have b1 := abs_le.1 (b 1)
  have b2 := abs_le.1 (b 2)
  simp only [part3] at b0 b1 b2
  have h := m.word_eq d (by rw [num3_eq]; omega) (by rw [num3_eq]; dsimp only; omega)
  rw [num3_eq] at h
  simp only at h
  generalize m.part d 0 = p0 at *
  generalize m.part d 1 = p1 at *
  generalize m.part d 2 = p2 at *
  generalize m.word d = w at *
  have e1 : dig1 w = w / 4294967296 := Nat.shiftRight_eq_div_pow _ _
  have e2 : digY w = w / 65536 % 65536 := congrArg (· % 65536) (Nat.shiftRight_eq_div_pow _ _)
  have e3 : digX w = w % 65536 := rfl
  rw [e1, e2, e3]
  norm_num at h0 h1 h2 ⊢
  omega

/-! ### The comparison with a relation -/

/-- Entries `(e, j, c)` of a linear form: the coefficient `c` of `v_e n_j`. -/
abbrev Ent : Type := ℕ × ℕ × ℤ

/-- The coefficient of `v_e n_j`. -/
def coef (E : List Ent) (e j : ℕ) : ℤ :=
  (E.map fun w => bif Nat.beq w.1 e && Nat.beq w.2.1 j then w.2.2 else 0).sum

/-- A linear form is determined by its coefficients. -/
theorem sum_ents {R : Type*} [CommRing R] (X : ℕ → ℕ → R) {N : ℕ} : ∀ {E : List Ent},
    (∀ w ∈ E, w.1 < 3 ∧ w.2.1 < N) → (E.map fun w => (w.2.2 : R) * X w.1 w.2.1).sum =
      ∑ e ∈ range 3, ∑ j ∈ range N, (coef E e j : R) * X e j
  | [], _ => by simp [coef]
  | w :: E, h => by
    have ih := sum_ents X fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨h1, h2⟩ := h w List.mem_cons_self
    have h3 : ∀ e j, (coef (w :: E) e j : R) * X e j =
        (if j = w.2.1 then if e = w.1 then (w.2.2 : R) * X w.1 w.2.1 else 0 else 0) +
          (coef E e j : R) * X e j := fun e j => by
      have h4 : coef (w :: E) e j = (bif Nat.beq w.1 e && Nat.beq w.2.1 j then w.2.2 else 0) +
        coef E e j := rfl
      rw [h4, Int.cast_add, add_mul]
      congr 1
      by_cases he : e = w.1
      · by_cases hj : j = w.2.1
        · subst he hj; simp
        · have : Nat.beq w.2.1 j = false := by
            rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h => hj h.symm
          simp [this, hj]
      · have : Nat.beq w.1 e = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h => he h.symm
        simp [this, he]
    simp only [h3, sum_add_distrib]
    rw [List.map_cons, List.sum_cons, ih]
    congr 1
    simp only [sum_ite_eq', mem_range, h2, ite_true, h1]

/-- The class of the variable `i`: `1` and `y = d - 4` are the classes `0` and `1`. The variable `t`
is the class `2`, or it has the value `1` if `fr` is `false`. -/
def cls (fr : Bool) (i : ℕ) : ℕ := bif Nat.beq i 2 then (bif fr then 2 else 0) else i

/-- The entries of `D` times the coefficient of a term of a template. The digit `j = N` stands for
the constant `1`. -/
def Tm.ents (N : ℕ) (D : ℤ) (m : Tm) : List Ent :=
  [(0, N, D * m.c.1), (1, N, D * m.c.2.1), (2, N, D * m.c.2.2)] ++ m.l.flatMap fun u =>
    [(0, u.1, D * u.2.1), (1, u.1, D * u.2.2.1), (2, u.1, D * u.2.2.2)]

/-- The entries of the coefficient of a term of a relation, as a form in the digits. -/
def termEnts (N : ℕ) (fr : Bool) (u : Term) : List Ent :=
  u.lin.flatMap fun w => bif Nat.blt w.2.1 N then
    [(cls fr w.1, w.2.1, w.2.2), (cls fr w.1, N, -6 * w.2.2)] else [(cls fr w.1, N, w.2.2)]

/-- The entries are in range. -/
def entsOk (N : ℕ) (E : List Ent) : Bool :=
  E.all fun w => Nat.blt w.1 3 && Nat.blt w.2.1 (N + 1)

/-- The term of the template is the term of the relation, divided by `D`. The number `s` is the
shift of the term. -/
def tmOk (N : ℕ) (D : ℤ) (fr : Bool) (s : ℕ) (u : Term) (m : Tm) : Bool :=
  Nat.beq m.s s && (Nat.blt (m.size 0) (2 ^ 30) && Nat.blt (m.size 1) (2 ^ 15) &&
    Nat.blt (m.size 2) (2 ^ 15)) && (m.l.all fun w => Nat.blt w.1 N) &&
    (u.lin.all fun w => Nat.blt w.1 3) && entsOk N (m.ents N D) && entsOk N (termEnts N fr u) &&
    (List.range 3).all fun e => (List.range (N + 1)).all fun j =>
      decide (coef (m.ents N D) e j = coef (termEnts N fr u) e j)

/-- The digit `j` of a seed, or `1` for `j = N`. -/
def dg1 (N κ j : ℕ) : ℤ := if j < N then dgt κ j else 1

section

variable {N : ℕ} {D : ℤ} {fr : Bool} {s : ℕ} {u : Term} {m : Tm} {R : Type*} [CommRing R]

theorem Tm.sum_ents (h : ∀ w ∈ m.l, w.1 < N) (D : ℤ) (κ : ℕ) (V : ℕ → R) :
    ((m.ents N D).map fun w => (w.2.2 : R) * (V w.1 * dg1 N κ w.2.1)).sum =
      D * (m.part (dgt κ) 0 * V 0 + m.part (dgt κ) 1 * V 1 + m.part (dgt κ) 2 * V 2) := by
  have h1 : ∀ l : List (ℕ × ℤ × ℤ × ℤ), (∀ w ∈ l, w.1 < N) →
      ((l.flatMap fun u => [((0, u.1, D * u.2.1) : Ent), (1, u.1, D * u.2.2.1),
        (2, u.1, D * u.2.2.2)]).map fun w => (w.2.2 : R) * (V w.1 * dg1 N κ w.2.1)).sum =
      D * (((l.map fun u => part3 u.2 0 * dgt κ u.1).sum : ℤ) * V 0 +
        ((l.map fun u => part3 u.2 1 * dgt κ u.1).sum : ℤ) * V 1 +
        ((l.map fun u => part3 u.2 2 * dgt κ u.1).sum : ℤ) * V 2) := by
    intro l hl
    induction l with
    | nil => simp
    | cons w l ih =>
      have h2 := hl w List.mem_cons_self
      have h3 := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
      have h4 : (dg1 N κ w.1 : ℤ) = dgt κ w.1 := by simp [dg1, h2]
      rw [List.flatMap_cons, List.map_append, List.sum_append, h3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4, part3]
      push_cast
      ring
  rw [Tm.ents, List.map_append, List.sum_append, h1 _ h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tm.part, part3, dg1,
    lt_irrefl, ite_false]
  push_cast
  ring

theorem termEnts_sum (h : ∀ w ∈ u.lin, w.1 < 3) (κ : ℕ) {V : ℕ → R} {x y : R}
    (hV : ∀ i < 3, var x y 0 i = V (cls fr i)) :
    ((termEnts N fr u).map fun w => (w.2.2 : R) * (V w.1 * dg1 N κ w.2.1)).sum =
      u.coeff x y 0 (idx N κ) := by
  unfold termEnts Term.coeff
  revert h
  induction u.lin with
  | nil => exact fun _ => rfl
  | cons w l ih =>
    intro h
    have h3 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    rw [List.flatMap_cons, List.map_append, List.sum_append, h3, List.map_cons, List.sum_cons,
      hV w.1 (h w List.mem_cons_self)]
    congr 1
    by_cases hj : w.2.1 < N
    · have h4 : Nat.blt w.2.1 N = true := by simpa using hj
      simp only [h4, Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dg1,
        hj, ite_true, lt_irrefl, ite_false, comp, dite_true, idx]
      push_cast
      ring
    · have h4 : Nat.blt w.2.1 N = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq]; exact hj
      simp only [h4, Bool.cond_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dg1,
        hj, ite_false, lt_irrefl, comp, dite_false]
      push_cast
      ring

theorem mem_entsOk {E : List Ent} (h : entsOk N E = true) :
    ∀ w ∈ E, w.1 < 3 ∧ w.2.1 < N + 1 := fun w hw => by
  have := List.all_eq_true.1 h w hw
  simpa using this

/-- What the comparison of two terms checks. -/
theorem tmOk_iff (h : tmOk N D fr s u m = true) : m.s = s ∧ (m.size 0 < 2 ^ 30 ∧
    m.size 1 < 2 ^ 15 ∧ m.size 2 < 2 ^ 15) ∧ ∀ (κ : ℕ) {R : Type*} [CommRing R] {V : ℕ → R}
      {x y : R}, (∀ i < 3, var x y 0 i = V (cls fr i)) →
        D * (m.part (dgt κ) 0 * V 0 + m.part (dgt κ) 1 * V 1 + m.part (dgt κ) 2 * V 2) =
          u.coeff x y 0 (idx N κ) := by
  simp only [tmOk, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, ⟨h2, h3, h4⟩, fun κ R _ V x y hV => ?_⟩
  rw [← Tm.sum_ents h5 D κ V, ← termEnts_sum h6 κ hV,
    RowCert.sum_ents (fun e j => V e * dg1 N κ j) (mem_entsOk h7),
    RowCert.sum_ents (fun e j => V e * dg1 N κ j) (mem_entsOk h8)]
  refine sum_congr rfl fun e he => sum_congr rfl fun j hj => ?_
  rw [h9 e (mem_range.1 he) j (mem_range.1 hj)]

end

end QED.Algebra.RowCert
