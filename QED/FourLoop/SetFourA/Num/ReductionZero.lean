/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Basic.Real.Basic

/-!
# Polynomial identities by one evaluation

An identity between integer polynomials in several variables is checked at one integer point with
rapidly increasing coordinates `2 ^ e 0, 2 ^ e 1, …`. The majorant (all coefficients replaced by
their absolute values) bounds the coefficients of the polynomial in the variables that are not yet
fixed; if it is smaller than the next coordinate, no cancellation between different powers is
possible. The kernel computes with natural numbers: an integer is coded by twice its absolute value
plus a bit for the sign.

* `Expr`: polynomial expressions; `Expr.ev`: the value in a commutative ring;
* `Expr.isZero e`: the test; `Expr.ev_eq_zero`: its soundness;
* `Expr.der`: the formal derivative.
-/

@[expose] public section

open MvPolynomial (C X)

namespace QED.FourLoop.SetFourA.Num.Reduction

/-- A sparse polynomial in one variable `x` with coefficients of type `α`: the entries `(g, q)`
stand for `(q + rest) x ^ g`. -/
abbrev Sparse (α : Type) := List (ℕ × α)

/-- Polynomials in three variables with natural coefficients; the first variable is the innermost
one. -/
abbrev Poly := Sparse (Sparse (Sparse ℕ))

/-- Polynomial expressions. The leaf `data s p n` is a polynomial in the variables `0`, `1`,
`2`: the value of `p` minus the value of `n`, at `2 ^ s` times the variables, in the nested form of
Horner. -/
inductive Expr where
  | var (k : ℕ)
  | int (z : ℤ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  | data (s : ℕ) (p n : Poly)

namespace Expr

instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Mul Expr := ⟨mul⟩
instance : NatPow Expr := ⟨pow⟩
instance (n : ℕ) : OfNat Expr n := ⟨int n⟩

/-- The value of a sparse polynomial at `x`. -/
def horner {α : Type} {R : Type*} [CommSemiring R] (f : α → R) (x : R) : Sparse α → R
  | [] => 0
  | (g, q) :: l => (f q + horner f x l) * x ^ g

/-- The value of a polynomial in three variables. -/
def terms {R : Type*} [CommSemiring R] (a b c : R) : Poly → R :=
  horner (horner (horner (Nat.cast : ℕ → R) a) b) c

/-- The value. -/
def ev {R : Type*} [CommRing R] (v : ℕ → R) : Expr → R
  | var k => v k
  | int z => z
  | add a b => ev v a + ev v b
  | sub a b => ev v a - ev v b
  | mul a b => ev v a * ev v b
  | pow a n => ev v a ^ n
  | data s p n => terms (2 ^ s * v 0) (2 ^ s * v 1) (2 ^ s * v 2) p -
      terms (2 ^ s * v 0) (2 ^ s * v 1) (2 ^ s * v 2) n

section
variable {R : Type*} [CommRing R] (v : ℕ → R)
@[simp] theorem ev_var (k : ℕ) : ev v (var k) = v k := rfl
@[simp] theorem ev_int (z : ℤ) : ev v (int z) = z := rfl
@[simp] theorem ev_add (a b : Expr) : ev v (a + b) = ev v a + ev v b := rfl
@[simp] theorem ev_sub (a b : Expr) : ev v (a - b) = ev v a - ev v b := rfl
@[simp] theorem ev_mul (a b : Expr) : ev v (a * b) = ev v a * ev v b := rfl
@[simp] theorem ev_pow (a : Expr) (n : ℕ) : ev v (a ^ n) = ev v a ^ n := rfl
@[simp] theorem ev_data (s : ℕ) (p n : Poly) : ev v (data s p n) =
    terms (2 ^ s * v 0) (2 ^ s * v 1) (2 ^ s * v 2) p -
      terms (2 ^ s * v 0) (2 ^ s * v 1) (2 ^ s * v 2) n := rfl
@[simp] theorem ev_ofNat (n : ℕ) : ev v (OfNat.ofNat n) = n := by
  change ((n : ℤ) : R) = n; simp
end

/-- The value with all signs positive. -/
def maj {R : Type*} [CommSemiring R] (v : ℕ → R) : Expr → R
  | var k => v k
  | int z => (z.natAbs : R)
  | add a b => maj v a + maj v b
  | sub a b => maj v a + maj v b
  | mul a b => maj v a * maj v b
  | pow a n => maj v a ^ n
  | data s p n => terms (2 ^ s * v 0) (2 ^ s * v 1) (2 ^ s * v 2) p +
      terms (2 ^ s * v 0) (2 ^ s * v 1) (2 ^ s * v 2) n

/-- Only the variables below `n` occur. -/
def varsBelow (n : ℕ) : Expr → Bool
  | var k => k.blt n
  | int _ => true
  | add a b => varsBelow n a && varsBelow n b
  | sub a b => varsBelow n a && varsBelow n b
  | mul a b => varsBelow n a && varsBelow n b
  | pow a _ => varsBelow n a
  | data _ _ _ => Nat.blt 2 n

theorem map_horner {α : Type} {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : α → R) (g : α → S) (h : ∀ q, φ (f q) = g q) (x : R) (l : Sparse α) :
    φ (horner f x l) = horner g (φ x) l := by
  induction l with
  | nil => exact map_zero φ
  | cons t l ih => rw [horner, map_mul, map_add, h, ih, map_pow]; rfl

theorem map_terms {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (a b c : R)
    (l : Poly) : f (terms a b c l) = terms (f a) (f b) (f c) l :=
  map_horner f _ _ (map_horner f _ _ (map_horner f _ _ (map_natCast f) a) b) c l

theorem map_ev {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : ℕ → R) (e : Expr) :
    f (ev v e) = ev (fun k => f (v k)) e := by
  induction e with
  | var k => rfl
  | int z => simp [ev]
  | add a b ha hb => simp [ev, ha, hb]
  | sub a b ha hb => simp [ev, ha, hb]
  | mul a b ha hb => simp [ev, ha, hb]
  | pow a n ha => simp [ev, ha]
  | data s p n =>
    have h : f 2 = 2 := map_ofNat f 2
    simp [ev, map_terms, h]

theorem map_maj {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : ℕ → R)
    (e : Expr) : f (maj v e) = maj (fun k => f (v k)) e := by
  induction e with
  | var k => rfl
  | int z => simp [maj]
  | add a b ha hb => simp [maj, ha, hb]
  | sub a b ha hb => simp [maj, ha, hb]
  | mul a b ha hb => simp [maj, ha, hb]
  | pow a n ha => simp [maj, ha]
  | data s p n =>
    have h : f 2 = 2 := map_ofNat f 2
    simp [maj, map_terms, h]

theorem ev_congr {R : Type*} [CommRing R] {v w : ℕ → R} {n : ℕ} (h : ∀ k < n, v k = w k)
    {e : Expr} (he : varsBelow n e = true) : ev v e = ev w e := by
  induction e with
  | var k => exact h k (by simpa [varsBelow] using he)
  | int z => rfl
  | add a b ha hb =>
    simp only [varsBelow, Bool.and_eq_true] at he; simp only [ev, ha he.1, hb he.2]
  | sub a b ha hb =>
    simp only [varsBelow, Bool.and_eq_true] at he; simp only [ev, ha he.1, hb he.2]
  | mul a b ha hb =>
    simp only [varsBelow, Bool.and_eq_true] at he; simp only [ev, ha he.1, hb he.2]
  | pow a m ha => simp only [ev, ha he]
  | data s p m =>
    have ho : 2 < n := by simpa [varsBelow] using he
    simp only [ev, h 0 (by omega), h 1 (by omega), h 2 ho]

/-! ### Majorants of polynomials -/

/-- The coefficients of `P` dominate those of `p`. -/
def Dom (p : MvPolynomial ℕ ℤ) (P : MvPolynomial ℕ ℕ) : Prop :=
  ∀ m, |p.coeff m| ≤ (P.coeff m : ℤ)

theorem Dom.add {p q : MvPolynomial ℕ ℤ} {P Q : MvPolynomial ℕ ℕ} (h : Dom p P) (k : Dom q Q) :
    Dom (p + q) (P + Q) := fun m => by
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
    Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h m) (k m))

theorem Dom.sub {p q : MvPolynomial ℕ ℤ} {P Q : MvPolynomial ℕ ℕ} (h : Dom p P) (k : Dom q Q) :
    Dom (p - q) (P + Q) := fun m => by
  rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (h m) (k m))

theorem Dom.mul {p q : MvPolynomial ℕ ℤ} {P Q : MvPolynomial ℕ ℕ} (h : Dom p P) (k : Dom q Q) :
    Dom (p * q) (P * Q) := fun m => by
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul (h _) (k _) (abs_nonneg _) (by positivity)

theorem Dom.const (z : ℤ) : Dom (C z) (C z.natAbs) := fun m => by
  classical
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

theorem Dom.pow {p : MvPolynomial ℕ ℤ} {P : MvPolynomial ℕ ℕ} (h : Dom p P) (n : ℕ) :
    Dom (p ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using Dom.const 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Dom.nat (n : ℕ) : Dom (n : MvPolynomial ℕ ℤ) (n : MvPolynomial ℕ ℕ) := by
  simpa using Dom.const n

theorem Dom.horner {α : Type} {f : α → MvPolynomial ℕ ℤ} {F : α → MvPolynomial ℕ ℕ}
    (h : ∀ q, Dom (f q) (F q)) {x : MvPolynomial ℕ ℤ} {X : MvPolynomial ℕ ℕ} (hx : Dom x X)
    (l : Sparse α) : Dom (Expr.horner f x l) (Expr.horner F X l) := by
  induction l with
  | nil => simpa [Expr.horner] using Dom.const 0
  | cons t l ih => exact ((h _).add ih).mul (hx.pow _)

theorem Dom.terms {a b c : MvPolynomial ℕ ℤ} {A B C : MvPolynomial ℕ ℕ} (ha : Dom a A)
    (hb : Dom b B) (hc : Dom c C) (l : Poly) :
    Dom (Expr.terms a b c l) (Expr.terms A B C l) :=
  Dom.horner (Dom.horner (Dom.horner Dom.nat ha) hb) hc l

theorem dom_ev {v : ℕ → MvPolynomial ℕ ℤ} {V : ℕ → MvPolynomial ℕ ℕ} (h : ∀ k, Dom (v k) (V k))
    (e : Expr) : Dom (ev v e) (maj V e) := by
  have hc (z : ℤ) : Dom (z : MvPolynomial ℕ ℤ) (z.natAbs : MvPolynomial ℕ ℕ) := by
    simpa using Dom.const z
  induction e with
  | var k => exact h k
  | int z => exact hc z
  | add a b ha hb => exact ha.add hb
  | sub a b ha hb => exact ha.sub hb
  | mul a b ha hb => exact ha.mul hb
  | pow a n ha => exact ha.pow n
  | data s p n =>
    have h2 (k : ℕ) : Dom (2 ^ s * v k) (2 ^ s * V k) := by
      simpa using ((Dom.nat 2).pow s).mul (h k)
    exact ((h2 0).terms (h2 1) (h2 2) p).sub ((h2 0).terms (h2 1) (h2 2) n)

theorem coeff_le_eval (P : MvPolynomial ℕ ℕ) (m : ℕ →₀ ℕ) :
    P.coeff m ≤ MvPolynomial.eval (fun _ => 1) P := by
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  by_cases h : m ∈ P.support
  · exact Finset.single_le_sum (f := fun d => P.coeff d) (fun _ _ => Nat.zero_le _) h
  · rw [MvPolynomial.notMem_support_iff.1 h]; exact Nat.zero_le _

/-! ### One variable -/

/-- The substitution of an integer for the variable `k`. -/
noncomputable def fixVar (k : ℕ) (x : ℤ) : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
  MvPolynomial.eval₂Hom C fun i => if i = k then C x else X i

theorem fixVar_monomial (k : ℕ) (x : ℤ) (m : ℕ →₀ ℕ) (c : ℤ) :
    fixVar k x (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m.erase k) (c * x ^ m k) := by
  classical
  rw [fixVar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have h : m = m.erase k + Finsupp.single k (m k) := (Finsupp.erase_add_single k m).symm
  have e1 : (m.erase k).prod (fun i e => (if i = k then C x else X i : MvPolynomial ℕ ℤ) ^ e) =
      (m.erase k).prod fun i e => (X i : MvPolynomial ℕ ℤ) ^ e :=
    Finsupp.prod_congr fun i hi => by
      have : i ≠ k := by rintro rfl; simp at hi
      rw [ite_eq_right this]
  conv_lhs => rw [h]
  have e2 : (Finsupp.single k (m k)).prod
      (fun i e => (if i = k then C x else X i : MvPolynomial ℕ ℤ) ^ e) = C x ^ m k := by
    rw [Finsupp.prod_single_index (by simp)]; simp
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), e1, e2,
    MvPolynomial.monomial_eq, C.map_mul, C.map_pow]
  ring

theorem eq_zero_of_fixVar {k : ℕ} {x : ℕ} {p : MvPolynomial ℕ ℤ} (h : fixVar k x p = 0)
    (hb : ∀ m, |p.coeff m| < x) : p = 0 := by
  classical
  by_contra hp
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image p.support (fun m => m k)
    (MvPolynomial.support_nonempty.2 hp)
  have hx : (x : ℤ) ≠ 0 := by
    have := (abs_nonneg _).trans_lt (hb 0); exact this.ne'
  have h1 : (fixVar k x p).coeff (m.erase k) =
      ∑ d ∈ p.support, if d.erase k = m.erase k then p.coeff d * (x : ℤ) ^ d k else 0 := by
    conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun d _ => by
      rw [fixVar_monomial, MvPolynomial.coeff_monomial]
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    ← Finset.add_sum_erase _ _ hm,
    ite_eq_left rfl] at h1
  have h2 : (x : ℤ) ^ (m k + 1) ∣ ∑ d ∈ p.support.erase m,
      if d.erase k = m.erase k then p.coeff d * (x : ℤ) ^ d k else 0 := by
    refine Finset.dvd_sum fun d hd => ?_
    split_ifs with he
    · obtain ⟨hne, hd⟩ := Finset.mem_erase.1 hd
      have hlt : m k < d k := lt_of_le_of_ne (hmin d hd) fun hk => hne (by
        rw [← Finsupp.erase_add_single k d, ← Finsupp.erase_add_single k m, he, hk])
      exact Dvd.dvd.mul_left (pow_dvd_pow _ hlt) _
    · exact dvd_zero _
  have h3 : (x : ℤ) ^ (m k + 1) ∣ p.coeff m * (x : ℤ) ^ m k := by
    have : p.coeff m * (x : ℤ) ^ m k = -∑ d ∈ p.support.erase m,
      if d.erase k = m.erase k then p.coeff d * (x : ℤ) ^ d k else 0 := by linarith
    rw [this]; exact h2.neg_right
  rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ hx)] at h3
  exact MvPolynomial.mem_support_iff.1 hm (Int.eq_zero_of_abs_lt_dvd h3 (hb m))

/-! ### The test -/

/-- The exponent of the coordinate `k` of the point with the coordinates `2 ^ l_k` for `k < j` and
`1` for the others. -/
def corner (l : List ℕ) (j k : ℕ) : ℕ := bif k.blt j then l.getD k 0 else 0

/-- The value of a sparse polynomial at `2 ^ e`. The recursor keeps the computation in the kernel
short. -/
noncomputable def shift {α : Type} (f : α → ℕ) (e : ℕ) (l : Sparse α) : ℕ :=
  List.rec 0 (fun t _ s => Nat.shiftLeft ((f t.2).add s) (e.mul t.1)) l

/-- The value of a polynomial at `2 ^ a`, `2 ^ b`, `2 ^ c`. -/
noncomputable def shifts (a b c : ℕ) (l : Poly) : ℕ :=
  shift (shift (shift (fun n => n) a) b) c l

/-- The majorant at the point `2 ^ e k`. -/
noncomputable def bound (e : ℕ → ℕ) : Expr → ℕ
  | var k => 2 ^ e k
  | int z => z.natAbs
  | add a b => (bound e a).add (bound e b)
  | sub a b => (bound e a).add (bound e b)
  | mul a b => (bound e a).mul (bound e b)
  | pow a n => (bound e a).pow n
  | data s p n => (shifts (s + e 0) (s + e 1) (s + e 2) p).add
      (shifts (s + e 0) (s + e 1) (s + e 2) n)

/-- `f x`; the kernel computes the argument first. -/
def force (x : ℕ) (f : ℕ → ℕ) : ℕ := match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

/-- The integer with the code `n`: the absolute value is `n / 2`, the sign is the parity. -/
def decode (n : ℕ) : ℤ := bif (n.mod 2).beq 0 then (n / 2 : ℕ) else -(n / 2 : ℕ)

/-- The code of `p - n`. -/
def codeSub (p n : ℕ) : ℕ := force p fun p => force n fun n =>
  bif n.ble p then Nat.mul 2 (p.sub n) else (Nat.mul 2 (n.sub p)).add 1

/-- The code of a sum; the sign of the second term is changed if `s = 1`. -/
def codeAdd (s a b : ℕ) : ℕ := force a fun a => force b fun b =>
  bif (a.mod 2).beq ((b.add s).mod 2) then (Nat.mul 2 ((a.div 2).add (b.div 2))).add (a.mod 2)
  else bif (a.mod 2).beq 0 then codeSub (a.div 2) (b.div 2) else codeSub (b.div 2) (a.div 2)

/-- The code of a product. -/
def codeMul (a b : ℕ) : ℕ := force a fun a => force b fun b =>
  (Nat.mul 2 ((a.div 2).mul (b.div 2))).add ((a.add b).mod 2)

/-- The code of a power. -/
def codePow (a n : ℕ) : ℕ := force a fun a =>
  (Nat.mul 2 ((a.div 2).pow n)).add ((a.mod 2).mul (n.mod 2))

/-- The code of the value at the point `2 ^ e k`. -/
noncomputable def run (e : ℕ → ℕ) : Expr → ℕ
  | var k => 2 ^ (e k + 1)
  | int (.ofNat z) => Nat.mul 2 z
  | int (.negSucc z) => (Nat.mul 2 z).add 3
  | add a b => codeAdd 0 (run e a) (run e b)
  | sub a b => codeAdd 1 (run e a) (run e b)
  | mul a b => codeMul (run e a) (run e b)
  | pow a n => codePow (run e a) n
  | data s p n => codeSub (shifts (s + e 0) (s + e 1) (s + e 2) p)
      (shifts (s + e 0) (s + e 1) (s + e 2) n)

theorem shift_eq {α : Type} {f g : α → ℕ} (h : ∀ q, f q = g q) (e : ℕ) (l : Sparse α) :
    shift f e l = horner g (2 ^ e) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change (f t.2 + shift f e l) <<< (e * t.1) = _
    rw [ih, h, Nat.shiftLeft_eq, pow_mul]; rfl

theorem shifts_eq (a b c : ℕ) (l : Poly) : shifts a b c l = terms (2 ^ a) (2 ^ b) (2 ^ c) l :=
  shift_eq (shift_eq (shift_eq (fun _ => (Nat.cast_id _).symm) a) b) c l

theorem bound_eq (e : ℕ → ℕ) (x : Expr) : bound e x = maj (fun k => 2 ^ e k) x := by
  induction x with
  | var k => rfl
  | int z => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | sub a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | pow a n ha => exact congrArg (· ^ n) ha
  | data s p n => simp only [bound, maj, shifts_eq, pow_add, Nat.add_eq]

theorem force_eq (x : ℕ) (f : ℕ → ℕ) : force x f = f x := by cases x <;> rfl

theorem decode_even (n : ℕ) : decode (2 * n) = n := by
  have h : ((2 * n).mod 2).beq 0 = true := by
    rw [Nat.beq_eq]; exact Nat.mul_mod_right 2 n
  rw [decode, h, Bool.cond_true, Nat.mul_div_cancel_left n two_pos]

theorem decode_odd (n : ℕ) : decode (2 * n + 1) = -n := by
  have h : ((2 * n + 1).mod 2).beq 0 = false :=
    Bool.eq_false_iff.2 fun h => by
      have : (2 * n + 1) % 2 = 0 := Nat.eq_of_beq_eq_true h
      omega
  rw [decode, h, Bool.cond_false, show (2 * n + 1) / 2 = n by omega]

theorem code_cases (n : ℕ) : (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · exact .inl ⟨k, h⟩
  · exact .inr ⟨k, h⟩

theorem decode_sub (p n : ℕ) : decode (codeSub p n) = p - n := by
  simp only [codeSub, force_eq]
  cases h : n.ble p with
  | true =>
    have : n ≤ p := Nat.le_of_ble_eq_true h
    exact (decode_even _).trans (Nat.cast_sub this)
  | false =>
    have : p ≤ n := (not_le.1 fun h' => by simp [Nat.ble_eq_true_of_le h'] at h).le
    refine (decode_odd (n - p)).trans ?_
    rw [Nat.cast_sub this]; ring

private theorem parts (k : ℕ) : (2 * k).div 2 = k ∧ (2 * k + 1).div 2 = k ∧ (2 * k).mod 2 = 0 ∧
    (2 * k + 1).mod 2 = 1 :=
  ⟨Nat.mul_div_cancel_left k two_pos, by change (2 * k + 1) / 2 = k; omega,
    Nat.mul_mod_right 2 k, by change (2 * k + 1) % 2 = 1; omega⟩

private theorem beqs : Nat.beq 0 0 = true ∧ Nat.beq 1 1 = true ∧ Nat.beq 0 1 = false ∧
    Nat.beq 1 0 = false := ⟨rfl, rfl, rfl, rfl⟩

theorem decode_add (a b : ℕ) : decode (codeAdd 0 a b) = decode a + decode b := by
  simp only [codeAdd, force_eq]
  rcases code_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases code_cases b with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    simp only [Nat.add_eq, Nat.mul_eq, add_zero, parts, decode_even, decode_odd, decode_sub,
      beqs, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

theorem decode_add_neg (a b : ℕ) : decode (codeAdd 1 a b) = decode a - decode b := by
  have h (m : ℕ) : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  simp only [codeAdd, force_eq]
  rcases code_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases code_cases b with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    simp only [Nat.add_eq, Nat.mul_eq, add_zero, parts, h, decode_even, decode_odd, decode_sub,
      beqs, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

theorem decode_mul (a b : ℕ) : decode (codeMul a b) = decode a * decode b := by
  have h1 (k m : ℕ) : (2 * k + 2 * m).mod 2 = 0 := by change (2 * k + 2 * m) % 2 = 0; omega
  have h2 (k m : ℕ) : (2 * k + (2 * m + 1)).mod 2 = 1 := by
    change (2 * k + (2 * m + 1)) % 2 = 1; omega
  have h3 (k m : ℕ) : (2 * k + 1 + 2 * m).mod 2 = 1 := by change (2 * k + 1 + 2 * m) % 2 = 1; omega
  have h4 (k m : ℕ) : (2 * k + 1 + (2 * m + 1)).mod 2 = 0 := by
    change (2 * k + 1 + (2 * m + 1)) % 2 = 0; omega
  simp only [codeMul, force_eq]
  rcases code_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases code_cases b with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    simp only [Nat.add_eq, Nat.mul_eq, h1, h2, h3, h4, add_zero, parts, decode_even, decode_odd] <;>
    push_cast <;> ring

theorem decode_pow (a n : ℕ) : decode (codePow a n) = decode a ^ n := by
  simp only [codePow, force_eq]
  rcases code_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, zero_mul, add_zero, parts, decode_even]
    push_cast; rfl
  · simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, one_mul, parts, decode_odd]
    rcases code_cases n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [parts, add_zero, decode_even]
      push_cast; exact ((even_two_mul m).neg_pow _).symm
    · simp only [parts, decode_odd]
      push_cast; exact ((odd_two_mul_add_one m).neg_pow _).symm

theorem run_eq (e : ℕ → ℕ) (x : Expr) :
    decode (run e x) = ev (fun k => ((2 ^ e k : ℕ) : ℤ)) x := by
  have hs (a b c : ℕ) (l : Poly) : (shifts a b c l : ℤ) =
      terms (((2 ^ a : ℕ)) : ℤ) ((2 ^ b : ℕ) : ℤ) ((2 ^ c : ℕ) : ℤ) l := by
    rw [shifts_eq]
    exact map_terms (Nat.castRingHom ℤ) _ _ _ l
  induction x with
  | var k => rw [run, pow_succ', decode_even, ev]
  | int z =>
    cases z with
    | ofNat z => exact decode_even z
    | negSucc z =>
      rw [ev, Int.cast_negSucc]
      refine (decode_odd (z + 1)).trans ?_
      simp
  | add a b ha hb => rw [run, decode_add, ha, hb, ev]
  | sub a b ha hb => rw [run, decode_add_neg, ha, hb, ev]
  | mul a b ha hb => rw [run, decode_mul, ha, hb, ev]
  | pow a n ha => rw [run, decode_pow, ha, ev]
  | data s p n =>
    simp only [run, ev, decode_sub, hs, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The majorant at every step is smaller than the next coordinate. -/
noncomputable def boundsOk (e : Expr) (l : List ℕ) : Bool :=
  (List.range l.length).all fun j => (bound (corner l j) e).blt (2 ^ l.getD j 0)

/-- The value at the point with the coordinates `2 ^ l_k` is zero. -/
noncomputable def valueOk (e : Expr) (l : List ℕ) : Bool := (run (corner l l.length) e).ble 1

/-- **The test.** The exponents `l` belong to the variables. The majorant at every step is smaller
than the next coordinate, and the value at the point is zero. -/
noncomputable def isZero (e : Expr) (l : List ℕ) : Bool :=
  varsBelow l.length e && (boundsOk e l && valueOk e l)

theorem isZero_of {e : Expr} {l : List ℕ} (h₁ : varsBelow l.length e = true)
    (h₂ : boundsOk e l = true) (h₃ : valueOk e l = true) : isZero e l = true := by
  rw [isZero, h₁, h₂, h₃]; rfl

/-- **Soundness** for a value which is known to be zero. -/
theorem ev_zero_of_value {e : Expr} {l : List ℕ} (h1 : varsBelow l.length e = true)
    (h2 : ∀ j < l.length, bound (corner l j) e < 2 ^ l.getD j 0)
    (h4 : ev (fun k => ((2 ^ corner l l.length k : ℕ) : ℤ)) e = 0) {R : Type*}
    [CommRing R] (v : ℕ → R) : ev v e = 0 := by
  classical
  let w (j k : ℕ) : MvPolynomial ℕ ℤ := if k < j then C ((2 ^ l.getD k 0 : ℕ) : ℤ) else X k
  let W (j k : ℕ) : MvPolynomial ℕ ℕ := if k < j then C (2 ^ l.getD k 0 : ℕ) else X k
  have hW (j k : ℕ) : Dom (w j k) (W j k) := by
    by_cases hk : k < j
    · simp only [w, W, ite_eq_left hk]
      simpa using Dom.const ((2 ^ l.getD k 0 : ℕ) : ℤ)
    · simp only [w, W, ite_eq_right hk]
      intro m
      rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      split_ifs <;> simp
  have hb (j : ℕ) (m : ℕ →₀ ℕ) : |(ev (w j) e).coeff m| ≤ (bound (corner l j) e : ℤ) := by
    refine (dom_ev (hW j) e m).trans ?_
    have := coeff_le_eval (maj (W j) e) m
    rw [map_maj] at this
    rw [bound_eq]
    refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
    congr 2
    funext k
    by_cases hk : k < j <;> simp [W, corner, hk, Nat.blt_eq]
  have top : ev (w l.length) e = 0 := by
    have e1 : ev (w l.length) e = C (ev (fun k => ((2 ^ l.getD k 0 : ℕ) : ℤ)) e) := by
      rw [map_ev C]
      exact ev_congr (fun k hk => by simp only [w, ite_eq_left hk]) h1
    have e4 : ev (fun k => ((2 ^ l.getD k 0 : ℕ) : ℤ)) e =
        ev (fun k => ((2 ^ corner l l.length k : ℕ) : ℤ)) e :=
      ev_congr (fun k hk => by simp [corner, hk, Nat.blt_eq]) h1
    rw [e1, e4, h4, C.map_zero]
  have step (j : ℕ) (hj : j < l.length) (h : ev (w (j + 1)) e = 0) : ev (w j) e = 0 := by
    refine eq_zero_of_fixVar (k := j) (x := 2 ^ l.getD j 0) ?_ fun m =>
      (hb j m).trans_lt (by exact_mod_cast h2 j hj)
    rw [map_ev, ← h]
    congr 1
    funext k
    rcases lt_trichotomy k j with hk | rfl | hk
    · simp [w, hk, hk.trans (Nat.lt_succ_self j), fixVar]
    · simp [w, fixVar]
    · simp [w, fixVar, hk.ne', not_lt.2 hk.le, show ¬ k < j + 1 by omega]
  have all (i : ℕ) : ∀ j, j + i = l.length → ev (w j) e = 0 := by
    induction i with
    | zero => rintro j rfl; exact top
    | succ i ih => exact fun j hj => step j (by omega) (ih (j + 1) (by omega))
  have h0 := all l.length 0 (zero_add _)
  have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) v) h0
  rw [map_ev, map_zero] at this
  rw [← this]
  congr 1
  funext k
  simp [w]

theorem ev_of_run {f : ℕ → ℕ} {e : Expr} (h : (run f e).ble 1 = true) :
    ev (fun k => ((2 ^ f k : ℕ) : ℤ)) e = 0 := by
  rw [← run_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_ble_eq_true h) with h | h <;> rw [h] <;> rfl

/-- **Soundness.** -/
theorem ev_eq_zero {e : Expr} {l : List ℕ} (h : isZero e l = true) {R : Type*}
    [CommRing R] (v : ℕ → R) : ev v e = 0 := by
  simp only [isZero, boundsOk, valueOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.blt_eq] at h
  exact ev_zero_of_value h.1 h.2.1 (ev_of_run h.2.2) v

theorem bound_mono {f g : ℕ → ℕ} (h : ∀ k, f k ≤ g k) (e : Expr) : bound f e ≤ bound g e := by
  have h1 {α : Type} {F G : α → ℕ} (hF : ∀ q, F q ≤ G q) {a b : ℕ} (hab : a ≤ b)
      (l : Sparse α) : shift F a l ≤ shift G b l := by
    induction l with
    | nil => exact le_rfl
    | cons t l ih =>
      change (F t.2 + shift F a l) <<< (a * t.1) ≤ (G t.2 + shift G b l) <<< (b * t.1)
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      exact Nat.mul_le_mul (Nat.add_le_add (hF _) ih)
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hab))
  have hs {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (l : Poly) :
      shifts a b c l ≤ shifts a' b' c' l :=
    h1 (h1 (h1 (fun _ => le_rfl) ha) hb) hc l
  induction e with
  | var k => exact Nat.pow_le_pow_right two_pos (h k)
  | int z => exact le_rfl
  | add a b ha hb => exact Nat.add_le_add ha hb
  | sub a b ha hb => exact Nat.add_le_add ha hb
  | mul a b ha hb => exact Nat.mul_le_mul ha hb
  | pow a n ha => exact Nat.pow_le_pow_left ha n
  | data s p n =>
    have (i : ℕ) := Nat.add_le_add_left (h i) s
    exact Nat.add_le_add (hs (this 0) (this 1) (this 2) p) (hs (this 0) (this 1) (this 2) n)

/-! ### Derivatives -/

/-- The formal derivative in the variable `k ≥ 3`; a leaf `data` does not depend on it. -/
def der (k : ℕ) : Expr → Expr
  | var i => int (bif Nat.beq i k then 1 else 0)
  | int _ => int 0
  | add a b => add (der k a) (der k b)
  | sub a b => sub (der k a) (der k b)
  | mul a b => add (mul (der k a) b) (mul a (der k b))
  | pow _ 0 => int 0
  | pow a (n + 1) => mul (int (n + 1)) (mul (pow a n) (der k a))
  | data _ _ _ => int 0

theorem hasDerivAt_ev {k : ℕ} (hk : 2 < k) (v : ℕ → ℝ) (t : ℝ) (e : Expr) :
    HasDerivAt (fun t => ev (Function.update v k t) e)
      (ev (Function.update v k t) (der k e)) t := by
  induction e with
  | var i =>
    by_cases h : i = k
    · subst h; simpa [ev, der] using hasDerivAt_id' t
    · have : Nat.beq i k = false :=
        Bool.eq_false_iff.2 fun hh => h (Nat.eq_of_beq_eq_true hh)
      simpa [ev, der, h, this] using hasDerivAt_const t (v i)
  | int z => simpa [ev, der] using hasDerivAt_const t (z : ℝ)
  | add a b ha hb => simp only [ev, der]; exact ha.fun_add hb
  | sub a b ha hb => simp only [ev, der]; exact ha.fun_sub hb
  | mul a b ha hb => simp only [ev, der]; exact ha.fun_mul hb
  | pow a n ha =>
    cases n with
    | zero => simpa [ev, der] using hasDerivAt_const t (1 : ℝ)
    | succ n =>
      simp only [ev, der]
      refine (ha.fun_pow (n + 1)).congr_deriv ?_
      push_cast; ring
  | data s p n =>
    have h (i : ℕ) (hi : i ≤ 2) (r : ℝ) : Function.update v k r i = v i :=
      Function.update_of_ne (by omega) _ _
    simp only [ev, der, h 0 (by omega), h 1 (by omega), h 2 le_rfl, Int.cast_zero]
    exact hasDerivAt_const _ _

end Expr

end QED.FourLoop.SetFourA.Num.Reduction

end
