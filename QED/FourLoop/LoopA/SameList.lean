/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit
public import QED.Algebra.CompactCert.Arith
import Mathlib.Tactic.Ring

/-!
# Two lists of labels with the same value

A combination of labels with polynomials in two variables as a coefficient is written as a list of
monomials, each with one number as a key. The list is cut into sorted pieces and these are merged.

* `flat`, `weight`: the list of the monomials, and the value of a key;
* `norm`: the merged list, in the order of falling keys;
* `sideVal_eq_of_same`: **two combinations have the same value** for all values of the labels and
  the variables, if one check of natural numbers and integers passes. The labels may be repeated and
  may have any order;
* `scale`: all coefficients multiplied by an integer;
* `gather`: the combination of a list of monomials, with each label once.
-/

@[expose] public section

open QED.Algebra.RowCert
open QED.Algebra.CompactCert (force force_eq)

namespace QED.FourLoop.LoopA

/-! ### Steps for the kernel -/

/-- The function `f` at an integer which is computed first. -/
def forceInt {α : Type} (a : ℤ) (f : ℤ → α) : α :=
  Int.casesOn (motive := fun _ => α) a (fun n => force n fun n => f (.ofNat n))
    fun n => force n fun n => f (.negSucc n)

@[simp] theorem forceInt_eq {α : Type} (a : ℤ) (f : ℤ → α) : forceInt a f = f a := by
  rcases a with n | n
  · exact force_eq n fun n => f (.ofNat n)
  · exact force_eq n fun n => f (.negSucc n)

/-- The identity. It ends a chain of steps in the kernel, whose depth is limited. -/
def halt {α : Type} (a : α) : α := a

/-- The two cases of a list. -/
def caseL {α β : Type} (l : List α) (z : β) (f : α → List α → β) : β :=
  List.rec (motive := fun _ => β) z (fun a t _ => f a t) l

/-! ### Monomials -/

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.blt_eq

/-- Monomials with integer coefficients: the key `256 κ + 16 i + j` stands for `x ^ i * y ^ j` times
the value of the label `κ`. -/
abbrev Mono := List (ℕ × ℤ)

/-- The monomials of the label with the key `k`, before the list `r`. -/
def flatRow (k : ℕ) (p : Poly) (r : Mono) : Mono :=
  List.rec (motive := fun _ => Mono) r
    (fun w _ ih => force (Nat.add k (Nat.add (Nat.mul w.1 16) w.2.1)) fun k => (k, w.2.2) :: ih) p

/-- The monomials of a combination. -/
def flat (u : Side) : Mono :=
  List.rec (motive := fun _ => Mono) []
    (fun v _ ih => force (Nat.mul v.1 256) fun k => flatRow k v.2 ih) u

/-- The powers in a polynomial are below `16`. -/
def lowRow (p : Poly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun w _ ih =>
    Bool.rec false (Bool.rec false (halt ih) (Nat.blt w.2.1 16)) (Nat.blt w.1 16)) p

/-- The powers in a combination are below `16`. -/
def lowPowers (u : Side) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun v _ ih => Bool.rec false (halt ih) (lowRow v.2)) u

/-- The value of a key. -/
noncomputable def weight (V : ℕ → ℂ) (x y : ℂ) (k : ℕ) : ℂ :=
  x ^ (k / 16 % 16) * y ^ (k % 16) * V (k / 256)

/-- The value of a list of monomials. -/
noncomputable def monoVal (V : ℕ → ℂ) (x y : ℂ) (l : Mono) : ℂ :=
  (l.map fun a => (a.2 : ℂ) * weight V x y a.1).sum

section Value

variable (V : ℕ → ℂ) (x y : ℂ)

@[simp] theorem monoVal_nil : monoVal V x y [] = 0 := rfl

@[simp] theorem monoVal_cons (a : ℕ × ℤ) (l : Mono) :
    monoVal V x y (a :: l) = a.2 * weight V x y a.1 + monoVal V x y l := by simp [monoVal]

@[simp] theorem monoVal_append (l l' : Mono) :
    monoVal V x y (l ++ l') = monoVal V x y l + monoVal V x y l' := by simp [monoVal]

theorem weight_key (κ : ℕ) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    weight V x y (κ * 256 + (i * 16 + j)) = x ^ i * y ^ j * V κ := by
  rw [weight, show (κ * 256 + (i * 16 + j)) / 16 % 16 = i by omega,
    show (κ * 256 + (i * 16 + j)) % 16 = j by omega,
    show (κ * 256 + (i * 16 + j)) / 256 = κ by omega]

theorem monoVal_flatRow (κ : ℕ) (p : Poly) (r : Mono) (h : lowRow p = true) :
    monoVal V x y (flatRow (κ * 256) p r) = Poly.eval x y p * V κ + monoVal V x y r := by
  induction p with
  | nil => simp [flatRow, Poly.eval]
  | cons w p ih =>
    have e : lowRow (w :: p) =
        Bool.rec false (Bool.rec false (lowRow p) (Nat.blt w.2.1 16)) (Nat.blt w.1 16) := rfl
    rw [e] at h
    cases h1 : Nat.blt w.1 16 <;> rw [h1] at h
    · cases h
    cases h2 : Nat.blt w.2.1 16 <;> rw [h2] at h
    · cases h
    have e1 : flatRow (κ * 256) (w :: p) r =
      force (κ * 256 + (w.1 * 16 + w.2.1)) fun k => (k, w.2.2) :: flatRow (κ * 256) p r := rfl
    have e2 : Poly.eval x y (w :: p) = w.2.2 * (x ^ w.1 * y ^ w.2.1) + Poly.eval x y p := rfl
    rw [e1, e2, force_eq, monoVal_cons, ih h, weight_key V x y _ (blt_iff.1 h1) (blt_iff.1 h2)]
    ring

/-- **The value of the monomials** is the value of the combination. -/
theorem monoVal_flat {u : Side} (h : lowPowers u = true) :
    monoVal V x y (flat u) = sideVal V x y u := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    have e : lowPowers (v :: u) = Bool.rec false (lowPowers u) (lowRow v.2) := rfl
    rw [e] at h
    cases h1 : lowRow v.2 <;> rw [h1] at h
    · cases h
    have e1 : flat (v :: u) = force (v.1 * 256) fun k => flatRow k v.2 (flat u) := rfl
    have e2 : sideVal V x y (v :: u) = Poly.eval x y v.2 * V v.1 + sideVal V x y u := rfl
    rw [e1, e2, force_eq, monoVal_flatRow V x y _ _ _ h1, ih h]

end Value

/-! ### Merging -/

/-- Two lists with falling keys are merged; equal keys are joined. The first argument bounds the
number of steps. -/
def mergeM (n : ℕ) : Mono → Mono → Mono :=
  Nat.rec (motive := fun _ => Mono → Mono → Mono) (fun a b => a ++ b)
    (fun _ ih a b => caseL a b fun x as => caseL b (x :: as) fun y bs =>
      Bool.rec (Bool.rec (forceInt (Int.add x.2 y.2) fun c => (x.1, c) :: ih as bs)
        (y :: ih (x :: as) bs) (Nat.blt x.1 y.1)) (x :: ih as (y :: bs)) (Nat.blt y.1 x.1)) n

/-- The lists are merged in pairs. The first argument bounds the number of steps in one pair; the
last one is empty or contains the list which waits for its partner. -/
def mergePairs (n : ℕ) (l : List Mono) : List Mono → List Mono :=
  List.rec (motive := fun _ => List Mono → List Mono) (fun p => p)
    (fun a _ ih p => caseL p (ih [a]) fun b _ => mergeM n b a :: ih []) l

/-- The lists are merged in pairs, `m` times. -/
def mergeAll (n : ℕ) : ℕ → List Mono → Mono
  | 0, l => l.flatten
  | m + 1, l => mergeAll n m (mergePairs n l [])

/-- A list is cut into pieces with rising keys, each written backwards. The piece `c` with the last
key `k` is not finished. -/
def pieces (l : Mono) : ℕ → Mono → List Mono :=
  List.rec (motive := fun _ => ℕ → Mono → List Mono) (fun _ c => [c])
    (fun a _ ih k c => Bool.rec (c :: ih a.1 [a]) (halt (ih a.1 (a :: c))) (Nat.blt k a.1)) l

/-- **The merged list**, for at most `2 ^ 12` pieces and `10000` monomials. -/
def norm (l : Mono) : Mono := mergeAll 10000 12 (pieces l 0 [])

section Sound

variable (V : ℕ → ℂ) (x y : ℂ)

theorem monoVal_mergeM : ∀ (n : ℕ) (a b : Mono),
    monoVal V x y (mergeM n a b) = monoVal V x y a + monoVal V x y b
  | 0, a, b => monoVal_append ..
  | _ + 1, [], b => by rw [monoVal_nil, zero_add]; rfl
  | _ + 1, a :: as, [] => by rw [monoVal_nil, add_zero]; rfl
  | n + 1, a :: as, b :: bs => by
    have e : mergeM (n + 1) (a :: as) (b :: bs) =
        Bool.rec (Bool.rec (forceInt (Int.add a.2 b.2) fun c => (a.1, c) :: mergeM n as bs)
          (b :: mergeM n (a :: as) bs) (Nat.blt a.1 b.1)) (a :: mergeM n as (b :: bs))
            (Nat.blt b.1 a.1) := rfl
    rw [e]
    cases h1 : Nat.blt b.1 a.1
    · cases h2 : Nat.blt a.1 b.1
      · have e1 : ¬ b.1 < a.1 := fun h => by rw [blt_iff.2 h] at h1; cases h1
        have e2 : ¬ a.1 < b.1 := fun h => by rw [blt_iff.2 h] at h2; cases h2
        have e3 : b.1 = a.1 := by omega
        have e4 : (Int.add a.2 b.2 : ℤ) = a.2 + b.2 := rfl
        simp only [forceInt_eq, monoVal_cons, monoVal_mergeM n, e3, e4]
        push_cast
        ring
      · simp only [monoVal_cons, monoVal_mergeM n]
        ring
    · simp only [monoVal_cons, monoVal_mergeM n]
      ring

theorem monoVal_mergePairs (n : ℕ) (l : List Mono) :
    ((mergePairs n l []).map (monoVal V x y)).sum = (l.map (monoVal V x y)).sum ∧
      ∀ b, ((mergePairs n l [b]).map (monoVal V x y)).sum =
        monoVal V x y b + (l.map (monoVal V x y)).sum := by
  induction l with
  | nil => exact ⟨rfl, fun b => by simp [mergePairs]⟩
  | cons a l ih =>
    refine ⟨(ih.2 a).trans (by simp), fun b => ?_⟩
    change ((mergeM n b a :: mergePairs n l []).map _).sum = _
    rw [List.map_cons, List.sum_cons, ih.1, monoVal_mergeM, List.map_cons, List.sum_cons]
    ring

theorem monoVal_flatten (l : List Mono) :
    monoVal V x y l.flatten = (l.map (monoVal V x y)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatten_cons, monoVal_append, ih, List.map_cons, List.sum_cons]

theorem monoVal_mergeAll (n : ℕ) : ∀ (m : ℕ) (l : List Mono),
    monoVal V x y (mergeAll n m l) = (l.map (monoVal V x y)).sum
  | 0, l => monoVal_flatten V x y l
  | m + 1, l => by rw [mergeAll, monoVal_mergeAll n m, (monoVal_mergePairs V x y n l).1]

theorem monoVal_pieces : ∀ (l : Mono) (k : ℕ) (c : Mono),
    ((pieces l k c).map (monoVal V x y)).sum = monoVal V x y l + monoVal V x y c
  | [], _, c => by simp [pieces]
  | a :: l, k, c => by
    have e : pieces (a :: l) k c = Bool.rec (c :: pieces l a.1 [a]) (pieces l a.1 (a :: c))
      (Nat.blt k a.1) := rfl
    rw [e]
    cases Nat.blt k a.1
    · change ((c :: pieces l a.1 [a]).map _).sum = _
      rw [List.map_cons, List.sum_cons, monoVal_pieces l]
      simp only [monoVal_cons, monoVal_nil]
      ring
    · change ((pieces l a.1 (a :: c)).map _).sum = _
      rw [monoVal_pieces l]
      simp only [monoVal_cons]
      ring

/-- **The merged list has the same value.** -/
theorem monoVal_norm (l : Mono) : monoVal V x y (norm l) = monoVal V x y l := by
  rw [norm, monoVal_mergeAll, monoVal_pieces]
  simp

end Sound

/-! ### Comparison -/

/-- Two integers are equal. -/
def sameInt (a b : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun n => Nat.beq m n) fun _ => false)
    fun m => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) fun n => Nat.beq m n

theorem eq_of_sameInt {a b : ℤ} (h : sameInt a b = true) : a = b := by
  rcases a with m | m <;> rcases b with n | n
  · exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  · exact absurd h (by simp [sameInt])
  · exact absurd h (by simp [sameInt])
  · exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

/-- Two lists are equal, up to monomials with the coefficient `0`. The first argument bounds the
number of steps. -/
def sameM (n : ℕ) : Mono → Mono → Bool :=
  Nat.rec (motive := fun _ => Mono → Mono → Bool) (fun _ _ => false)
    (fun _ ih a b => caseL a (caseL b true fun y bs => Bool.rec false (halt (ih [] bs))
        (sameInt y.2 0))
      fun x as => caseL b (Bool.rec false (halt (ih as [])) (sameInt x.2 0)) fun y bs =>
        Bool.rec (Bool.rec (Bool.rec false (halt (ih (x :: as) bs)) (sameInt y.2 0))
          (halt (ih as (y :: bs))) (sameInt x.2 0))
            (Bool.rec false (halt (ih as bs)) (sameInt x.2 y.2)) (Nat.beq x.1 y.1)) n

theorem monoVal_eq_of_sameM (V : ℕ → ℂ) (x y : ℂ) : ∀ (n : ℕ) (a b : Mono), sameM n a b = true →
    monoVal V x y a = monoVal V x y b
  | 0, _, _, h => by cases h
  | _ + 1, [], [], _ => rfl
  | n + 1, a :: as, [], h => by
    have e : sameM (n + 1) (a :: as) [] = Bool.rec false (sameM n as []) (sameInt a.2 0) := rfl
    rw [e] at h
    cases h1 : sameInt a.2 0 <;> rw [h1] at h
    · cases h
    · rw [monoVal_cons, eq_of_sameInt h1, monoVal_eq_of_sameM V x y n as [] h]
      simp
  | n + 1, [], b :: bs, h => by
    have e : sameM (n + 1) [] (b :: bs) = Bool.rec false (sameM n [] bs) (sameInt b.2 0) := rfl
    rw [e] at h
    cases h1 : sameInt b.2 0 <;> rw [h1] at h
    · cases h
    · rw [monoVal_cons, eq_of_sameInt h1, ← monoVal_eq_of_sameM V x y n [] bs h]
      simp
  | n + 1, a :: as, b :: bs, h => by
    have e : sameM (n + 1) (a :: as) (b :: bs) =
        Bool.rec (Bool.rec (Bool.rec false (sameM n (a :: as) bs) (sameInt b.2 0))
          (sameM n as (b :: bs)) (sameInt a.2 0))
            (Bool.rec false (sameM n as bs) (sameInt a.2 b.2)) (Nat.beq a.1 b.1) := rfl
    rw [e] at h
    cases h1 : Nat.beq a.1 b.1 <;> rw [h1] at h
    · cases h2 : sameInt a.2 0 <;> rw [h2] at h
      · cases h3 : sameInt b.2 0 <;> rw [h3] at h
        · cases h
        · rw [monoVal_cons V x y b, eq_of_sameInt h3,
            ← monoVal_eq_of_sameM V x y n (a :: as) bs h]
          simp
      · rw [monoVal_cons, eq_of_sameInt h2, monoVal_eq_of_sameM V x y n as (b :: bs) h]
        simp
    · cases h2 : sameInt a.2 b.2 <;> rw [h2] at h
      · cases h
      · rw [monoVal_cons, monoVal_cons, eq_of_sameInt h2, Nat.eq_of_beq_eq_true h1,
          monoVal_eq_of_sameM V x y n as bs h]

/-- **The check** that two combinations agree. -/
def sameSide (u v : Side) : Bool :=
  lowPowers u && (lowPowers v && sameM 10000 (norm (flat u)) (norm (flat v)))

/-- **Two combinations have the same value**, if the check passes. -/
theorem sideVal_eq_of_same {u v : Side} (h : sameSide u v = true) (V : ℕ → ℂ) (x y : ℂ) :
    sideVal V x y u = sideVal V x y v := by
  rw [sameSide, Bool.and_eq_true, Bool.and_eq_true] at h
  rw [← monoVal_flat V x y h.1, ← monoVal_flat V x y h.2.1, ← monoVal_norm, ← monoVal_norm V x y
    (flat v)]
  exact monoVal_eq_of_sameM V x y _ _ _ h.2.2

/-! ### Factors -/

/-- All coefficients are multiplied by `c`. -/
def scale (c : ℤ) (u : Side) : Side :=
  u.map fun v => (v.1, v.2.map fun w => (w.1, w.2.1, c * w.2.2))

theorem sideVal_scale (V : ℕ → ℂ) (x y : ℂ) (c : ℤ) (u : Side) :
    sideVal V x y (scale c u) = c * sideVal V x y u := by
  rw [sideVal, sideVal, scale, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun v _ => ?_)
  rw [Function.comp_apply, Poly.eval, Poly.eval, List.map_map, ← mul_assoc,
    ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- A list with falling keys as a combination with rising labels, each label once; the coefficients
are divided by `c`. -/
def gather (c : ℤ) (l : Mono) : Side → Side :=
  List.rec (motive := fun _ => Side → Side) (fun r => r) (fun a _ ih r =>
    Bool.rec (force (Nat.div a.1 256) fun κ => force (Nat.mod (Nat.div a.1 16) 16) fun i =>
      force (Nat.mod a.1 16) fun j => forceInt (Int.ediv a.2 c) fun v =>
        caseL r (halt (ih [(κ, [(i, j, v)])])) fun z s =>
          Bool.rec (halt (ih ((κ, [(i, j, v)]) :: z :: s)))
            (halt (ih ((z.1, (i, j, v) :: z.2) :: s))) (Nat.beq κ z.1))
              (halt (ih r)) (sameInt a.2 0)) l

end QED.FourLoop.LoopA

end
