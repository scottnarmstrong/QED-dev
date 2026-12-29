/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.AnyDim

/-!
# The sum of many lists of coefficients

The results of the runs are lists of coefficients. This file contains lists of labels with
polynomials in one variable, and a test for their sums. The kernel adds packed values of the
polynomials: the list of all terms is sorted with a merge sort, equal labels are added, and the
result is compared with a table.

* `addL`, `scaleL`, `mulL`, `shiftL`: sums, products and the shift by `4` of lists of coefficients;
* `atLabel A y`: the coefficients that belong to the label `y` in the list `A`;
* `hor M B c`: the value of a polynomial at `B` modulo `M`, computed by the kernel;
* `eq_zero_of_num`: a polynomial with small coefficients and the packed value zero is zero;
* `mergeAll`, `sameTab`: the merge sort and the comparison;
* `sameRows`, `sumRows`, `sum_of_rows`: the same with a table of packed rows;
* `sum_of_check`: **the table contains the sums of the list, label by label**.
-/

@[expose] public section

namespace QED.FourLoop.LineTrace

open QED.FourLoop.LineTrace.Kernel
open QED.FourLoop.TraceKernel (Pol force)

/-! ### Lists of coefficients -/

/-- The sum of the absolute values. -/
def sizeL (c : List ℤ) : ℕ := (c.map Int.natAbs).sum

/-- The sum of two polynomials. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addL a b

/-- A multiple of a polynomial. -/
def scaleL (n : ℤ) (c : List ℤ) : List ℤ := c.map (n * ·)

/-- The product of two polynomials. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: a, b => addL (scaleL x b) (0 :: mulL a b)

/-- The polynomial in `x`, if the polynomial `c` in `x + 4` is given. -/
def shiftL : List ℤ → List ℤ
  | [] => []
  | a :: c => addL [a] (addL (0 :: shiftL c) (scaleL 4 (shiftL c)))

section Ring

variable {C : Type*} [CommRing C] (x : C)

/-- The empty list of coefficients has the value zero. -/
theorem polyAt_nil' : polyAt [] x = 0 := rfl

/-- The value of a list of coefficients with a first entry `a` is `a` plus `x` times the value of
the rest. -/
theorem polyAt_cons' (a : ℤ) (c : List ℤ) : polyAt (a :: c) x = a + x * polyAt c x := rfl

/-- The value of `addL a b` is the sum of the values of `a` and `b`. -/
theorem polyAt_addL (a b : List ℤ) : polyAt (addL a b) x = polyAt a x + polyAt b x := by
  induction a generalizing b with
  | nil => rw [addL, polyAt_nil', zero_add]
  | cons y a ih =>
    cases b with
    | nil => rw [addL, polyAt_nil', add_zero]; exact fun h => absurd h (List.cons_ne_nil _ _)
    | cons z b =>
      rw [addL, polyAt_cons', polyAt_cons', polyAt_cons', ih]
      push_cast
      ring

/-- The value of `scaleL n c` is `n` times the value of `c`. -/
theorem polyAt_scaleL (n : ℤ) (c : List ℤ) : polyAt (scaleL n c) x = n * polyAt c x := by
  induction c with
  | nil => rw [scaleL, List.map_nil, polyAt_nil', mul_zero]
  | cons a c ih =>
    rw [scaleL] at ih ⊢
    rw [List.map_cons, polyAt_cons', polyAt_cons', ih]
    push_cast
    ring

/-- The value of `mulL a b` is the product of the values of `a` and `b`. -/
theorem polyAt_mulL (a b : List ℤ) : polyAt (mulL a b) x = polyAt a x * polyAt b x := by
  induction a with
  | nil => rw [mulL, polyAt_nil', zero_mul]
  | cons y a ih =>
    rw [mulL, polyAt_addL, polyAt_scaleL, polyAt_cons', polyAt_cons', ih]
    push_cast
    ring

/-- The value of `shiftL c` at `x` is the value of `c` at `x + 4`. -/
theorem polyAt_shiftL (c : List ℤ) : polyAt (shiftL c) x = polyAt c (x + 4) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [shiftL, polyAt_addL, polyAt_addL, polyAt_scaleL, polyAt_cons', polyAt_cons', polyAt_nil',
      polyAt_cons', ih]
    push_cast
    ring

end Ring

/-- The sum of the absolute values of a list with a first entry is the absolute value of this entry
plus that of the rest. -/
theorem sizeL_cons (a : ℤ) (c : List ℤ) : sizeL (a :: c) = a.natAbs + sizeL c := by
  rw [sizeL, List.map_cons, List.sum_cons]; rfl

/-- The size of a sum of two polynomials is at most the sum of the sizes. -/
theorem sizeL_addL (a b : List ℤ) : sizeL (addL a b) ≤ sizeL a + sizeL b := by
  induction a generalizing b with
  | nil => rw [addL]; exact Nat.le_add_left _ _
  | cons y a ih =>
    cases b with
    | nil => rw [addL]; exacts [Nat.le_add_right _ _, fun h => absurd h (List.cons_ne_nil _ _)]
    | cons z b =>
      rw [addL, sizeL_cons, sizeL_cons, sizeL_cons]
      have := ih b
      have := Int.natAbs_add_le y z
      omega

/-- Multiplying by `n` multiplies the size by the absolute value of `n`. -/
theorem sizeL_scaleL (n : ℤ) (c : List ℤ) : sizeL (scaleL n c) = n.natAbs * sizeL c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [scaleL] at ih ⊢
    rw [List.map_cons, sizeL_cons, sizeL_cons, ih, Int.natAbs_mul, mul_add]

/-- The size of a product of two polynomials is at most the product of the sizes. -/
theorem sizeL_mulL (a b : List ℤ) : sizeL (mulL a b) ≤ sizeL a * sizeL b := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons y a ih =>
    rw [mulL, sizeL_cons, add_mul]
    refine (sizeL_addL _ _).trans (add_le_add (sizeL_scaleL _ _).le ?_)
    rw [sizeL_cons]
    simpa using ih

/-- The shift by `4` multiplies the size at most by `5` to the power of the length. -/
theorem sizeL_shiftL (c : List ℤ) : sizeL (shiftL c) ≤ 5 ^ c.length * sizeL c := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons a c ih =>
    have h1 := sizeL_addL [a] (addL (0 :: shiftL c) (scaleL 4 (shiftL c)))
    have h2 := sizeL_addL (0 :: shiftL c) (scaleL 4 (shiftL c))
    have h3 : sizeL [a] = a.natAbs := by rw [sizeL_cons]; rfl
    have h4 : sizeL (0 :: shiftL c) = sizeL (shiftL c) := by rw [sizeL_cons]; simp
    have h5 : sizeL (scaleL 4 (shiftL c)) = 4 * sizeL (shiftL c) := sizeL_scaleL _ _
    have h6 : 1 ≤ 5 ^ c.length := Nat.one_le_pow _ _ (by norm_num)
    rw [shiftL, sizeL_cons, List.length_cons, pow_succ]
    nlinarith [Nat.zero_le (a.natAbs)]

/-- The length of a sum of two lists is the larger of the two lengths. -/
theorem length_addL (a b : List ℤ) : (addL a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => rw [addL, List.length_nil, Nat.zero_max]
  | cons y a ih =>
    cases b with
    | nil =>
      rw [addL, List.length_nil, Nat.max_zero];
      exact fun h => absurd h (List.cons_ne_nil _ _)
    | cons z b => rw [addL, List.length_cons, ih, List.length_cons, List.length_cons,
        Nat.succ_max_succ]

/-- A multiple of a list has the same length. -/
theorem length_scaleL (n : ℤ) (c : List ℤ) : (scaleL n c).length = c.length := List.length_map _

/-- The length of a product is at most the sum of the lengths. -/
theorem length_mulL (a b : List ℤ) : (mulL a b).length ≤ a.length + b.length := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons y a ih =>
    rw [mulL, length_addL, length_scaleL, List.length_cons, List.length_cons]
    omega

/-- The shift by `4` keeps the length. -/
theorem length_shiftL (c : List ℤ) : (shiftL c).length = c.length := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [shiftL, length_addL, length_addL, length_scaleL, List.length_cons, List.length_cons, ih,
      List.length_cons, List.length_nil]
    omega

/-! ### The packed value -/

/-- An integer modulo `M` as a natural number. -/
noncomputable def intM (M : ℕ) (a : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun n => n) (fun n => Nat.sub M (Nat.mod (Nat.add n 1) M)) a

/-- The value at `B` modulo `M`. -/
noncomputable def hor (M B : ℕ) (c : List ℤ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun a _ r => Nat.mod (Nat.add (intM M a) (Nat.mul B r)) M) c

/-- The number `intM M a` is `a` modulo `M`. -/
theorem intM_cast {M : ℕ} (hM : 0 < M) (a : ℤ) : ((intM M a : ℕ) : ZMod M) = a := by
  cases a with
  | ofNat n => exact (Int.cast_natCast n).symm
  | negSucc n =>
    change ((M - (n + 1) % M : ℕ) : ZMod M) = _
    rw [Nat.cast_sub (Nat.mod_lt _ hM).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub,
      Int.cast_negSucc]

/-- The number `hor M B c` is the value of the polynomial `c` at `B` modulo `M`. -/
theorem hor_cast {M : ℕ} (hM : 0 < M) (B : ℕ) (c : List ℤ) :
    ((hor M B c : ℕ) : ZMod M) = polyAt c (B : ZMod M) := by
  induction c with
  | nil => exact Nat.cast_zero
  | cons a c ih =>
    change (((intM M a + B * hor M B c) % M : ℕ) : ZMod M) = _
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih, intM_cast hM, polyAt_cons']

/-- **A polynomial with small coefficients and the packed value zero is zero.** -/
theorem eq_zero_of_num {W N D : ℕ} (hW : 0 < W) (hN : N % 2 = 1) (hD : W * (D + 1) < N)
    {c : List ℤ} (hc : c.length ≤ D + 1) (hs : sizeL c < 2 ^ W)
    (h : polyAt c (2 ^ W : ZMod (2 ^ N - 1)) = 0) {C : Type*} [CommRing C] (x : C) :
    polyAt c x = 0 := by
  let L : Lay := ⟨[], [], D, 0, W, N⟩
  have hL : L.Good := ⟨by simp [L, Lay.labels], by simp [L], by simp [L, enumP, plc, dis],
    by simpa [L, enumP, plc, Lay.U] using hD, hN, hW⟩
  have hb := bd_polyAt (bd_dim 0) c
  have h1 : polyAt c dX = 0 := by
    refine eq_zero_of_pack hL (Nat.pos_of_ne_zero fun e => by
      simp only [L] at e; omega) (fun m hm => ?_) (fun m => ?_) ?_
    · have h2 := hb.ok m hm
      refine ⟨fun i hi => h2.zero i (Nat.pos_of_ne_zero fun e => hi (e ▸ List.mem_cons_self)),
        ⟨h2.nonneg 0, h2.dim.trans ?_⟩, by simp [L], by simp [L], by simp [L, digP, enumP]⟩
      simp only [L]
      omega
    · have h2 := (natAbs_coeff_le (polyAt c dX) m).trans hb.size
      have h3 : (c.map Int.natAbs).sum < 2 ^ W := hs
      rw [← Int.natCast_natAbs]
      exact_mod_cast h2.trans_lt h3
    · have h2 : L.pack (by simp only [L]; omega) (polyAt c dX) =
          .single 0 ((numOf L.W c : ℤ) : ZMod L.M) := by
        rw [numOf_eq, map_polyAt, Lay.pack, dX, ev_X, Lay.unit_val, Lay.exOf, ite_eq_left rfl,
          ite_eq_left rfl]
        rfl
      have h3 : ((numOf W c : ℤ) : ZMod (2 ^ N - 1)) = 0 := by
        rw [← h]
        clear h hs hc hb h2
        induction c with
        | nil => simp [numOf, polyAt]
        | cons a c ih =>
          have e : numOf W (a :: c) = a + 2 ^ W * numOf W c := rfl
          rw [e, polyAt_cons', ← ih]
          push_cast
          ring
      rw [h2]
      exact (congrArg _ h3).trans (AddMonoidAlgebra.single_zero _)
  -- the variable goes to `x` through the Laurent polynomials
  have key : polyAt c (Polynomial.X : Polynomial ℤ) = 0 := by
    refine Polynomial.toLaurent_injective ?_
    let v (i : ℕ) : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
    have h2 := congrArg (ev v) h1
    rw [map_polyAt, dX, ev_X, map_zero] at h2
    have h3 : (Polynomial.toLaurent : Polynomial ℤ →+* _) Polynomial.X =
        (v 0 : LaurentPolynomial ℤ) := by
      simp [v]
    change (Polynomial.toLaurent : Polynomial ℤ →+* _) _ =
      (Polynomial.toLaurent : Polynomial ℤ →+* _) 0
    rw [map_polyAt, h3, h2, map_zero]
  have h2 := congrArg (Polynomial.eval₂RingHom (Int.castRingHom C) x) key
  rwa [map_polyAt, map_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h2

/-! ### Labels -/

/-- The coefficients that belong to the label `y`. -/
def atLabel (A : List (ℕ × List ℤ)) (y : ℕ) : List ℤ :=
  A.foldr (fun e r => if e.1 = y then addL e.2 r else r) []

/-- The digits `e` of a key, for a list of places and largest digits `o`: the sum of `o - e` with
the places. -/
def yv : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (w, o) :: J, c => (o - c % 16) * w + yv J (c / 16)

/-- The sum of the digits. -/
def sv : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | _ :: J, c => c % 16 + sv J (c / 16)

/-- No digit is larger than its bound. -/
def okv : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (_, o) :: J, c => c % 16 ≤ o ∧ okv J (c / 16)

/-- A list of coefficients with its place in the sum. -/
structure Part where
  /-- The coefficients. -/
  T : Target
  /-- For the variables in the keys: the place in the label, and the exponent for the digit `0`. -/
  K : List (ℕ × ℕ)
  /-- The same for the other variables. -/
  P : List (ℕ × ℕ)
  /-- A number that is added to all labels. -/
  Y : ℕ
  /-- The power of `2` for the digits `0`. -/
  E : ℕ
  /-- A polynomial that multiplies all. -/
  a : List ℤ
  /-- The largest degree in `T`. -/
  n : ℕ
  /-- The number of bits for the sum of the coefficients in `T`. -/
  W : ℕ

namespace Part

/-- The label of a term. -/
def label (p : Part) (k c : ℕ) : ℕ := p.Y + yv p.K k + yv p.P c

/-- The sum of the digits of a term. -/
def digits (p : Part) (k c : ℕ) : ℕ := sv p.K k + sv p.P c

/-- **The terms of a part**: labels and polynomials in `d - 4`. -/
def list (p : Part) : List (ℕ × List ℤ) := p.T.flatMap fun g => g.2.map fun e =>
  (p.label g.1 e.1, mulL p.a (scaleL (2 ^ (p.E - p.digits g.1 e.1)) (shiftL e.2)))

/-- The digits are not larger than their bounds. -/
def Ok (p : Part) : Prop := ∀ g ∈ p.T, ∀ e ∈ g.2, okv p.K g.1 ∧ okv p.P e.1 ∧ p.digits g.1 e.1 ≤ p.E

/-- What is known of the coefficients. -/
structure Fits (p : Part) : Prop where
  dim : ∀ g ∈ p.T, ∀ e ∈ g.2, e.2.length ≤ p.n + 1
  size : p.T.size < 2 ^ p.W

/-- A bound for the sum of all coefficients. -/
def bound (p : Part) : ℕ := sizeL p.a * (2 ^ p.E * (5 ^ (p.n + 1) * 2 ^ p.W))

end Part

/-- The places after a multiplication with the label `y`: the exponents are added. -/
def moved (y : ℕ) (J : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  J.map fun p => (p.1, p.2 + y / p.1 % 16 - 6)

/-- The largest digit at a place, plus `6`: `15`, but only `6` for the last three places (there the
exponents of the labels are not positive). -/
def capOf (w : ℕ) : ℕ := cond (Nat.ble w (16 ^ 10)) 21 12

/-- The sums of the exponents are digits. -/
def MovedOk (y : ℕ) (J : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ J, 6 ≤ p.2 + y / p.1 % 16 ∧ p.2 + y / p.1 % 16 ≤ capOf p.1

/-- A list of coefficients `T`, multiplied by a list `A` of labels with polynomials. -/
structure Fam where
  /-- The short list. -/
  A : List (ℕ × List ℤ)
  /-- The coefficients. -/
  T : Target
  /-- For the variables in the keys: the place in the label, and the exponent for the digit `0`. -/
  K : List (ℕ × ℕ)
  /-- The same for the other variables of the coefficients. -/
  P : List (ℕ × ℕ)
  /-- The same for the variables that the coefficients do not contain. -/
  R : List (ℕ × ℕ)
  /-- A number that is added to all labels. -/
  Y : ℕ
  /-- The power of `2` for the digits `0`. -/
  E : ℕ
  /-- The largest degree in `T`. -/
  n : ℕ
  /-- The number of bits for the sum of the coefficients in `T`. -/
  W : ℕ

namespace Fam

/-- The part for one term of the short list. -/
def part (f : Fam) (e : ℕ × List ℤ) : Part :=
  ⟨f.T, moved e.1 f.K, moved e.1 f.P, f.Y + yv (moved e.1 f.R) 0, f.E, e.2, f.n, f.W⟩

/-- **The terms of a product**: labels and polynomials in `d - 4`. -/
def list (f : Fam) : List (ℕ × List ℤ) := f.A.flatMap fun e => (f.part e).list

/-- The digits are not larger than their bounds. -/
def Ok (f : Fam) : Prop := ∀ e ∈ f.A,
  MovedOk e.1 f.K ∧ MovedOk e.1 f.P ∧ MovedOk e.1 f.R ∧ (f.part e).Ok

/-- What is known of the coefficients. -/
structure Fits (f : Fam) : Prop where
  dim : ∀ g ∈ f.T, ∀ e ∈ g.2, e.2.length ≤ f.n + 1
  size : f.T.size < 2 ^ f.W

/-- A bound for the sum of all coefficients. -/
def bound (f : Fam) : ℕ :=
  (f.A.map fun e => sizeL e.2).sum * (2 ^ f.E * (5 ^ (f.n + 1) * 2 ^ f.W))

end Fam

noncomputable section

/-- The label and the sum of the digits; `z` if a digit is too large. -/
def walk {α : Type} (z : α) (J : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → α) → α) (fun _ y s f => f y s)
    (fun p _ ih c y s f => force (Nat.mod c 16) fun e =>
      Bool.rec (motive := fun _ => α) z
        (force (Nat.add y (Nat.mul (Nat.sub p.2 e) p.1)) fun y => force (Nat.add s e) fun s =>
          force (Nat.div c 16) fun c => ih c y s f) (Nat.ble e p.2)) J

/-- The terms of a key. -/
def rowK (M B E h : ℕ) (P : List (ℕ × ℕ)) (y s : ℕ) (es : List (ℕ × List ℤ)) :
    Pol → (Pol → Bool) → Bool :=
  List.rec (motive := fun _ => Pol → (Pol → Bool) → Bool) (fun q f => f q)
    (fun e _ ih q f => walk false P e.1 y s fun y s => Bool.rec (motive := fun _ => Bool) false
      (force (Nat.mod (Nat.mul h (Nat.mul (Nat.pow 2 (Nat.sub E s)) (hor M (Nat.add B 4) e.2))) M)
        fun v => ih (.cons y v q) f) (Nat.ble s E)) es

/-- All terms of a part, in front of a list. -/
def partK (M B : ℕ) (p : Part) (acc : List Pol) (f : List Pol → Bool) : Bool :=
  force (hor M B p.a) fun h =>
    List.rec (motive := fun _ => List Pol → Bool) f
      (fun g _ ih acc => walk false p.K g.1 p.Y 0 fun y s =>
        rowK M B p.E h p.P y s g.2 .nil fun q => TraceKernel.step (ih (q :: acc))) p.T acc

/-- The function `moved` with a test. -/
def movedK (y : ℕ) (J : List (ℕ × ℕ)) : (List (ℕ × ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → Bool) → Bool) (fun f => f [])
    (fun p _ ih f => force p.1 fun w => force (Nat.add p.2 (Nat.mod (Nat.div y w) 16)) fun o =>
      Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (force (Nat.sub o 6) fun o => ih fun t => f ((w, o) :: t)) (Nat.ble o (capOf w)))
        (Nat.ble 6 o)) J

/-- All terms of a product, in front of a list. -/
def famK (M B : ℕ) (p : Fam) (acc : List Pol) (f : List Pol → Bool) : Bool :=
  List.rec (motive := fun _ => List Pol → Bool) f
    (fun e _ ih acc => movedK e.1 p.K fun K => movedK e.1 p.P fun P => movedK e.1 p.R fun R =>
      walk false R 0 p.Y 0 fun Y _ => partK M B ⟨p.T, K, P, Y, p.E, e.2, p.n, p.W⟩ acc fun acc =>
        TraceKernel.step (ih acc)) p.A acc

/-- One round of the merge sort: neighbours are merged. `p` is the element that waits. -/
def pairs (l : List Pol) : Option Pol → List Pol :=
  List.rec (motive := fun _ => Option Pol → List Pol)
    (fun p => Option.rec (motive := fun _ => List Pol) [] (fun a => [a]) p)
    (fun b _ ih p => Option.rec (motive := fun _ => List Pol) (ih (some b))
      (fun a => merge a b :: ih none) p) l

/-- The merge sort with `n` rounds. -/
def mergeAll (n : ℕ) : List Pol → Pol :=
  Nat.rec (motive := fun _ => List Pol → Pol)
    (fun l => List.rec (motive := fun _ => Pol) .nil (fun a _ r => merge a r) l)
    (fun _ ih l => ih (pairs l none)) n

/-- The comparison with `m` times a table. Labels with the coefficient zero may be left out. -/
def sameTab (M B m : ℕ) (p : Pol) : List (ℕ × List ℤ) → Bool :=
  Pol.rec (motive := fun _ => List (ℕ × List ℤ) → Bool)
    (fun t => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t)
    (fun k c _ ih t => Bool.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) false (fun e t _ =>
        Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (TraceKernel.step (ih t))
          (Nat.beq (Nat.mod c M)
            (Nat.mod (Nat.mul m (hor M B e.2)) M)))
        (Nat.beq k e.1)) t)
      (TraceKernel.step (ih t)) (Nat.beq (Nat.mod c M) 0)) p

/-- **The test of the kernel**: the sum of the parts is `m` times the table. -/
def sumCheck (M B m : ℕ) (ps : List Fam) (tab : List (ℕ × List ℤ)) : Bool :=
  List.rec (motive := fun _ => List Pol → Bool) (fun acc => sameTab M B m (mergeAll 40 acc) tab)
    (fun p _ ih acc => famK M B p acc ih) ps []

/-- The coefficient `i` in a packed row: `24` bits, shifted by `2 ^ 23`. -/
def rowField (r i : ℕ) : ℕ := r / 2 ^ (72 + 24 * i) % 2 ^ 24

/-- A packed row: the label in the lowest `64` bits, and seven coefficients. -/
def rowOf (r : ℕ) : ℕ × List ℤ :=
  (r % 2 ^ 64, (List.range 7).map fun i => Int.subNatNat (rowField r i) (2 ^ 23))

/-- The `24` bits of `r` from the place `n` on. -/
def bits24 (r n : ℕ) : ℕ := Nat.land (Nat.shiftRight r n) (nat_lit 16777215)

/-- The seven numbers of a packed row at `B`. -/
def rowAtB (B r : ℕ) : ℕ :=
  Nat.add (bits24 r (nat_lit 72)) (Nat.mul B (Nat.add (bits24 r (nat_lit 96)) (Nat.mul B
    (Nat.add (bits24 r (nat_lit 120)) (Nat.mul B (Nat.add (bits24 r (nat_lit 144)) (Nat.mul B
      (Nat.add (bits24 r (nat_lit 168)) (Nat.mul B (Nat.add (bits24 r (nat_lit 192)) (Nat.mul B
        (bits24 r (nat_lit 216)))))))))))))

/-- The `24` bits at the place of the coefficient `i` of a packed row are the
field `rowField r i`. -/
theorem bits24_eq (r i : ℕ) : bits24 r (72 + 24 * i) = rowField r i := by
  change (r >>> (72 + 24 * i)) &&& (2 ^ 24 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, rowField]

/-- The shift of all seven coefficients at `B`. -/
def shiftB (B : ℕ) : ℕ := 2 ^ 23 * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B))))))

/-- The comparison with `m` times a table of packed rows; `h` is `m * shiftB B`. -/
def sameRows (M B m h : ℕ) (p : Pol) : List ℕ → Bool :=
  Pol.rec (motive := fun _ => List ℕ → Bool)
    (fun t => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t)
    (fun k c _ ih t => Bool.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) false (fun r t _ => force r fun r =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (TraceKernel.step (ih t))
            (Nat.beq (Nat.mod (Nat.add c h) M) (Nat.mod (Nat.mul m (rowAtB B r)) M)))
          (Nat.beq k (Nat.mod r (nat_lit 18446744073709551616)))) t)
      (TraceKernel.step (ih t)) (Nat.beq (Nat.mod c M) 0)) p

/-- **The test of the kernel with packed rows**: the sum of the parts is `m` times the table. -/
def sumRows (M B m : ℕ) (ps : List Fam) (tab : List ℕ) : Bool :=
  force (m * shiftB B) fun h => List.rec (motive := fun _ => List Pol → Bool)
    (fun acc => sameRows M B m h (mergeAll 40 acc) tab) (fun p _ ih acc => famK M B p acc ih) ps []

end

/-! ### Soundness -/

section Sound

variable {M : ℕ}

/-- The packed value of a list of labels. -/
noncomputable def listV (M B : ℕ) (A : List (ℕ × List ℤ)) : Lau M :=
  (A.map fun e => (.single (e.1 : ℤ) (polyAt e.2 (B : ZMod M)) : Lau M)).sum

/-- The packed value of a list with a first entry is the term of this entry plus the packed value of
the rest. -/
theorem listV_cons (B : ℕ) (e : ℕ × List ℤ) (A : List (ℕ × List ℤ)) :
    listV M B (e :: A) = .single (e.1 : ℤ) (polyAt e.2 (B : ZMod M)) + listV M B A := by
  rw [listV, List.map_cons, List.sum_cons]; rfl

/-- The packed value of a concatenation of lists is the sum of the packed values. -/
theorem listV_append (B : ℕ) (A A' : List (ℕ × List ℤ)) :
    listV M B (A ++ A') = listV M B A + listV M B A' := by
  rw [listV, List.map_append, List.sum_append]; rfl

/-- The coefficient of the packed value at the label `y` is the value at `B` of the coefficients
that belong to `y`. -/
theorem listV_coeff (B : ℕ) (A : List (ℕ × List ℤ)) (y : ℕ) :
    (listV M B A).coeff (y : ℤ) = polyAt (atLabel A y) (B : ZMod M) := by
  classical
  induction A with
  | nil => rfl
  | cons e A ih =>
    rw [listV_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    have h : atLabel (e :: A) y = if e.1 = y then addL e.2 (atLabel A y) else atLabel A y := rfl
    have h' : (AddMonoidAlgebra.single (e.1 : ℤ) (polyAt e.2 (B : ZMod M)) : Lau M).coeff (y : ℤ) =
        if e.1 = y then polyAt e.2 (B : ZMod M) else 0 := by
      refine Finsupp.single_apply.trans ?_
      simp only [Nat.cast_inj]
    rw [h, h']
    split_ifs
    · rw [polyAt_addL]
    · rw [zero_add]

/-- If `walk` with the value false for a failure returns true, then all digits are within their
bounds, and `f` is true at the label and the sum of the digits. -/
theorem walk_eq {z : Bool} {J : List (ℕ × ℕ)} {c y s : ℕ} {f : ℕ → ℕ → Bool} (hz : z = false)
    (h : walk z J c y s f = true) : okv J c ∧ f (y + yv J c) (s + sv J c) = true := by
  induction J generalizing c y s with
  | nil => exact ⟨trivial, h⟩
  | cons p J ih =>
    obtain ⟨w, o⟩ := p
    simp only [walk, force_eq] at h
    cases e : Nat.ble (Nat.mod c 16) o with
    | false => rw [e] at h; exact absurd (hz.symm.trans h) Bool.false_ne_true
    | true =>
      rw [e] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨⟨Nat.le_of_ble_eq_true e, h1⟩, ?_⟩
      rw [yv, sv, ← add_assoc, ← add_assoc]
      exact h2

/-- If `rowK` returns true, then all digits of the terms are within their bounds, and `f` is true
for a list whose value is the old value plus the packed value of the terms. -/
theorem rowK_eq (hM : 0 < M) {B E h : ℕ} {a : List ℤ} (ha : (h : ZMod M) = polyAt a (B : ZMod M))
    {P : List (ℕ × ℕ)} {y s : ℕ} {es : List (ℕ × List ℤ)} {q : Pol} {f : Pol → Bool}
    (hr : rowK M B E h P y s es q f = true) :
    (∀ e ∈ es, okv P e.1 ∧ s + sv P e.1 ≤ E) ∧ ∃ q', f q' = true ∧ polV M q' = polV M q +
      listV M B (es.map fun e => (y + yv P e.1,
        mulL a (scaleL (2 ^ (E - (s + sv P e.1))) (shiftL e.2)))) := by
  induction es generalizing q with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, q, hr, by simp [listV]⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := walk_eq rfl hr
    cases h3 : Nat.ble (s + sv P e.1) E with
    | false => rw [h3] at h2; exact absurd h2 Bool.false_ne_true
    | true =>
      rw [h3] at h2
      simp only [force_eq] at h2
      obtain ⟨h4, q', h5, h6⟩ := ih h2
      refine ⟨List.forall_mem_cons.2 ⟨⟨h1, Nat.le_of_ble_eq_true h3⟩, h4⟩, q', h5, ?_⟩
      have h7 : (((h * (2 ^ (E - (s + sv P e.1)) * hor M (B + 4) e.2) % M : ℕ)) : ZMod M) =
          polyAt (mulL a (scaleL (2 ^ (E - (s + sv P e.1))) (shiftL e.2))) (B : ZMod M) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hor_cast hM, ha, polyAt_mulL,
          polyAt_scaleL, polyAt_shiftL]
        push_cast
        rfl
      rw [h6, List.map_cons, listV_cons, ← h7, polV]
      change _ + polV M q + _ = _
      rw [add_comm (AddMonoidAlgebra.single _ _) (polV M q), add_assoc]
      rfl

/-- If `partK` returns true, then the digits of the part are within their bounds, and `f` is true
for lists whose values add up to the old sum plus the packed value of the terms of the part. -/
theorem partK_eq (hM : 0 < M) {B : ℕ} {p : Part} {acc : List Pol} {f : List Pol → Bool}
    (h : partK M B p acc f = true) : p.Ok ∧ ∃ acc', f acc' = true ∧
      (acc'.map (polV M)).sum = (acc.map (polV M)).sum + listV M B p.list := by
  rw [partK, force_eq] at h
  have ha := hor_cast hM B p.a
  rw [Part.Ok, Part.list]
  revert h
  generalize p.T = T
  intro h
  induction T generalizing acc with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, acc, h, by simp [listV]⟩
  | cons g T ih =>
    obtain ⟨h1, h2⟩ := walk_eq rfl h
    obtain ⟨h3, q, h4, h5⟩ := rowK_eq hM ha h2
    obtain ⟨h6, acc', h7, h8⟩ := ih h4
    simp only [zero_add] at h3 h5
    refine ⟨List.forall_mem_cons.2 ⟨fun e he => ⟨h1, h3 e he⟩, h6⟩, acc', h7, ?_⟩
    rw [h8, List.map_cons, List.sum_cons, h5, List.flatMap_cons, listV_append, polV, zero_add,
      ← add_assoc]
    congr 1
    exact add_comm _ _

/-- If `movedK` returns true, then the sums of the exponents are within their bounds, and `f` is
true at the moved places. -/
theorem movedK_eq {y : ℕ} {J : List (ℕ × ℕ)} {f : List (ℕ × ℕ) → Bool}
    (h : movedK y J f = true) : MovedOk y J ∧ f (moved y J) = true := by
  induction J generalizing f with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | cons p J ih =>
    simp only [movedK, force_eq] at h
    cases e : Nat.ble 6 (Nat.add p.2 (Nat.mod (Nat.div y p.1) 16)) with
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [e] at h
      cases e' : Nat.ble (Nat.add p.2 (Nat.mod (Nat.div y p.1) 16)) (capOf p.1) with
      | false => simp only [e'] at h; exact absurd h Bool.false_ne_true
      | true =>
        simp only [e'] at h
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.forall_mem_cons.2
          ⟨⟨Nat.le_of_ble_eq_true e, Nat.le_of_ble_eq_true e'⟩, h1⟩, h2⟩

/-- If `famK` returns true, then the digits of the product are within their bounds, and `f` is true
for lists whose values add up to the old sum plus the packed value of the terms of the product. -/
theorem famK_eq (hM : 0 < M) {B : ℕ} {p : Fam} {acc : List Pol} {f : List Pol → Bool}
    (h : famK M B p acc f = true) : p.Ok ∧ ∃ acc', f acc' = true ∧
      (acc'.map (polV M)).sum = (acc.map (polV M)).sum + listV M B p.list := by
  have key (A : List (ℕ × List ℤ)) (acc : List Pol) (h : List.rec
      (motive := fun _ => List Pol → Bool) f
      (fun e _ ih acc => movedK e.1 p.K fun K => movedK e.1 p.P fun P => movedK e.1 p.R fun R =>
        walk false R 0 p.Y 0 fun Y _ => partK M B ⟨p.T, K, P, Y, p.E, e.2, p.n, p.W⟩ acc fun acc =>
          TraceKernel.step (ih acc)) A acc = true) :
      (∀ e ∈ A, MovedOk e.1 p.K ∧ MovedOk e.1 p.P ∧ MovedOk e.1 p.R ∧ (p.part e).Ok) ∧
        ∃ acc', f acc' = true ∧ (acc'.map (polV M)).sum =
          (acc.map (polV M)).sum + listV M B (A.flatMap fun e => (p.part e).list) := by
    induction A generalizing acc with
    | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, acc, h, by simp [listV]⟩
    | cons e A ih =>
      obtain ⟨h1, h⟩ := movedK_eq h
      obtain ⟨h2, h⟩ := movedK_eq h
      obtain ⟨h3, h⟩ := movedK_eq h
      obtain ⟨-, h⟩ := walk_eq rfl h
      obtain ⟨h4, acc1, h, h5⟩ := partK_eq hM h
      obtain ⟨h6, acc2, h7, h8⟩ := ih acc1 h
      refine ⟨List.forall_mem_cons.2 ⟨⟨h1, h2, h3, h4⟩, h6⟩, acc2, h7, ?_⟩
      rw [h8, h5, List.flatMap_cons, listV_append, add_assoc]
      rfl
  exact key p.A acc h

/-- One round of the merge sort does not change the sum of the values. -/
theorem pairs_eq (l : List Pol) (p : Option Pol) : ((pairs l p).map (polV M)).sum =
    (p.elim 0 (polV M)) + (l.map (polV M)).sum := by
  induction l generalizing p with
  | nil => cases p with
    | none => exact (add_zero _).symm
    | some a => rfl
  | cons b l ih => cases p with
    | none =>
      rw [List.map_cons, List.sum_cons]
      exact (ih (some b)).trans (zero_add _).symm
    | some a =>
      change ((merge a b :: pairs l none).map (polV M)).sum = _
      rw [List.map_cons, List.sum_cons, ih, polV_merge, List.map_cons, List.sum_cons,
        Option.elim_none, zero_add, Option.elim_some, add_assoc]

/-- The value of the merge sort of a list of polynomials is the sum of their values. -/
theorem mergeAll_eq (n : ℕ) (l : List Pol) : polV M (mergeAll n l) = (l.map (polV M)).sum := by
  induction n generalizing l with
  | zero =>
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← polV_merge]
      rfl
  | succ n ih => exact (ih _).trans ((pairs_eq l none).trans (zero_add _))

/-- If `sameTab` returns true, then the value of the sorted list is `m` times the packed value of
the table. -/
theorem sameTab_eq (hM : 0 < M) {B m : ℕ} {p : Pol} {t : List (ℕ × List ℤ)}
    (h : sameTab M B m p t = true) : polV M p = .single 0 (m : ZMod M) * listV M B t := by
  induction p generalizing t with
  | nil =>
    cases t with
    | nil => exact (mul_zero _).symm
    | cons => exact absurd h Bool.false_ne_true
  | cons k c p ih =>
    have h0 : ((c % M : ℕ) : ZMod M) = c := ZMod.natCast_mod c M
    cases e : Nat.beq (Nat.mod c M) 0 with
    | true =>
      have h1 : sameTab M B m p t = true := by
        simp only [sameTab, e] at h
        exact h
      have h2 : c % M = 0 := Nat.eq_of_beq_eq_true e
      rw [h2, Nat.cast_zero] at h0
      rw [polV, ← h0, AddMonoidAlgebra.single_zero, zero_add, ih h1]
    | false =>
      simp only [sameTab, e] at h
      cases t with
      | nil => exact absurd h Bool.false_ne_true
      | cons x t =>
        cases e1 : Nat.beq k x.1 with
        | false => simp only [e1] at h; exact absurd h Bool.false_ne_true
        | true =>
          cases e2 : Nat.beq (Nat.mod c M) (Nat.mod (Nat.mul m (hor M B x.2)) M) with
          | false => simp only [e1, e2] at h; exact absurd h Bool.false_ne_true
          | true =>
            simp only [e1, e2] at h
            have h2 : c % M = m * hor M B x.2 % M := Nat.eq_of_beq_eq_true e2
            rw [h2, ZMod.natCast_mod, Nat.cast_mul, hor_cast hM] at h0
            rw [polV, listV_cons, ← h0, Nat.eq_of_beq_eq_true e1, ih h, mul_add,
              AddMonoidAlgebra.single_mul_single, zero_add]

/-- The number `rowAtB B r` is, modulo `M`, the value at `B` of the coefficients of the packed row
plus the shift `shiftB B`. -/
theorem rowAtB_eq (B r : ℕ) : ((rowAtB B r : ℕ) : ZMod M) =
    polyAt (rowOf r).2 (B : ZMod M) + (shiftB B : ℕ) := by
  have h (i : ℕ) : ((Int.subNatNat (rowField r i) (2 ^ 23) : ℤ) : ZMod M) =
      (rowField r i : ℕ) - 2 ^ 23 := by
    rw [Int.subNatNat_eq_coe]; push_cast; norm_num
  have h1 : polyAt (rowOf r).2 (B : ZMod M) = ((rowField r 0 : ℕ) - 2 ^ 23 : ZMod M) +
      B * ((rowField r 1 : ℕ) - 2 ^ 23 + B * ((rowField r 2 : ℕ) - 2 ^ 23 +
        B * ((rowField r 3 : ℕ) -
        2 ^ 23 + B * ((rowField r 4 : ℕ) - 2 ^ 23 + B * ((rowField r 5 : ℕ) - 2 ^ 23 +
          B * ((rowField r 6 : ℕ) - 2 ^ 23)))))) := by
    simp only [← h]
    change polyAt [_, _, _, _, _, _, _] _ = _
    simp only [polyAt_cons', polyAt_nil', mul_zero, add_zero]
  have h2 : rowAtB B r = rowField r 0 + B * (rowField r 1 + B * (rowField r 2 + B * (rowField r 3 +
      B * (rowField r 4 + B * (rowField r 5 + B * rowField r 6))))) := by
    simp only [← bits24_eq]
    rfl
  rw [h1, h2, shiftB]
  push_cast
  ring

/-- If `sameRows` returns true, then the value of the sorted list is `m` times the packed value of
the table of rows. -/
theorem sameRows_eq {B m : ℕ} {p : Pol} {t : List ℕ}
    (h : sameRows M B m (m * shiftB B) p t = true) :
    polV M p = .single 0 (m : ZMod M) * listV M B (t.map rowOf) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | nil => exact (mul_zero _).symm
    | cons => exact absurd h Bool.false_ne_true
  | cons k c p ih =>
    have h0 : ((c % M : ℕ) : ZMod M) = c := ZMod.natCast_mod c M
    cases e : Nat.beq (Nat.mod c M) 0 with
    | true =>
      have h1 : sameRows M B m (m * shiftB B) p t = true := by
        simp only [sameRows, e] at h
        exact h
      have h2 : c % M = 0 := Nat.eq_of_beq_eq_true e
      rw [h2, Nat.cast_zero] at h0
      rw [polV, ← h0, AddMonoidAlgebra.single_zero, zero_add, ih h1]
    | false =>
      simp only [sameRows, e] at h
      cases t with
      | nil => exact absurd h Bool.false_ne_true
      | cons r t =>
        simp only [force_eq] at h
        cases e1 : Nat.beq k (Nat.mod r 18446744073709551616) with
        | false => simp only [e1] at h; exact absurd h Bool.false_ne_true
        | true =>
          cases e2 : Nat.beq (Nat.mod (Nat.add c (m * shiftB B)) M)
              (Nat.mod (Nat.mul m (rowAtB B r)) M) with
          | false => simp only [e1, e2] at h; exact absurd h Bool.false_ne_true
          | true =>
            simp only [e1, e2] at h
            have h2 : (c + m * shiftB B) % M = m * rowAtB B r % M := Nat.eq_of_beq_eq_true e2
            have h3 := congrArg (Nat.cast : ℕ → ZMod M) h2
            rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
              rowAtB_eq, mul_add, add_left_inj] at h3
            have h4 : k = (rowOf r).1 := Nat.eq_of_beq_eq_true e1
            rw [polV, List.map_cons, listV_cons, h3, ← h4, ih h, mul_add,
              AddMonoidAlgebra.single_mul_single, zero_add]

/-- If all products are processed by `famK` and the merged list passes a test that determines its
value `v`, then the digits are within their bounds and the packed value of all terms is `v`. -/
theorem fams_eq (hM : 0 < M) {B : ℕ} {ps : List Fam} {f : Pol → Bool} {v : Lau M}
    (hf : ∀ p, f p = true → polV M p = v)
    (h : List.rec (motive := fun _ => List Pol → Bool) (fun acc => f (mergeAll 40 acc))
      (fun p _ ih acc => famK M B p acc ih) ps [] = true) :
    (∀ p ∈ ps, p.Ok) ∧ listV M B (ps.flatMap Fam.list) = v := by
  have key (acc : List Pol) (h : List.rec (motive := fun _ => List Pol → Bool)
      (fun acc => f (mergeAll 40 acc))
      (fun p _ ih acc => famK M B p acc ih) ps acc = true) : (∀ p ∈ ps, p.Ok) ∧
        (acc.map (polV M)).sum + listV M B (ps.flatMap Fam.list) = v := by
    clear * - h hM hf
    induction ps generalizing acc with
    | nil =>
      refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
      rw [← hf _ h, mergeAll_eq]
      exact add_zero _
    | cons p ps ih =>
      obtain ⟨h1, acc', h2, h3⟩ := famK_eq hM h
      obtain ⟨h4, h5⟩ := ih acc' h2
      refine ⟨List.forall_mem_cons.2 ⟨h1, h4⟩, ?_⟩
      rw [List.flatMap_cons, listV_append, ← h5, h3, add_assoc]
  have := key [] h
  rwa [List.map_nil, List.sum_nil, zero_add] at this

/-- If `sumCheck` returns true, then the digits are within their bounds and the packed value of all
terms is `m` times that of the table. -/
theorem sumCheck_eq (hM : 0 < M) {B m : ℕ} {ps : List Fam} {tab : List (ℕ × List ℤ)}
    (h : sumCheck M B m ps tab = true) : (∀ p ∈ ps, p.Ok) ∧
      listV M B (ps.flatMap Fam.list) = .single 0 (m : ZMod M) * listV M B tab :=
  fams_eq hM (fun _ h => sameTab_eq hM h) h

/-- The size of the coefficients of one label is at most the sum of the sizes of all entries. -/
theorem sizeL_atLabel (A : List (ℕ × List ℤ)) (y : ℕ) :
    sizeL (atLabel A y) ≤ (A.map fun e => sizeL e.2).sum := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons e A ih =>
    rw [List.map_cons, List.sum_cons]
    change sizeL (if e.1 = y then addL e.2 (atLabel A y) else atLabel A y) ≤ _
    split_ifs
    · exact (sizeL_addL _ _).trans (Nat.add_le_add_left ih _)
    · omega

/-- The coefficients of one label are not longer than the longest entry of the list. -/
theorem length_atLabel {A : List (ℕ × List ℤ)} {n : ℕ} (h : ∀ e ∈ A, e.2.length ≤ n) (y : ℕ) :
    (atLabel A y).length ≤ n := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons e A ih =>
    rw [List.forall_mem_cons] at h
    change (if e.1 = y then addL e.2 (atLabel A y) else atLabel A y).length ≤ _
    split_ifs
    · rw [length_addL]; exact max_le h.1 (ih h.2)
    · exact ih h.2

/-- The sum of the sizes of the terms of a part is at most its bound. -/
theorem Part.size_list {p : Part} (hp : p.Fits) :
    (p.list.map fun e => sizeL e.2).sum ≤ p.bound := by
  have h1 : ∀ T : Target, (∀ g ∈ T, ∀ e ∈ g.2, e.2.length ≤ p.n + 1) →
      ((T.flatMap fun g => g.2.map fun e => (p.label g.1 e.1,
        mulL p.a (scaleL (2 ^ (p.E - p.digits g.1 e.1)) (shiftL e.2)))).map fun e =>
          sizeL e.2).sum ≤
      sizeL p.a * (2 ^ p.E * (5 ^ (p.n + 1) * T.size)) := by
    intro T hT
    induction T with
    | nil => exact Nat.zero_le _
    | cons g T ih =>
      rw [List.forall_mem_cons] at hT
      have h2 : Target.size (g :: T) = (g.2.map fun e => sizeL e.2).sum + Target.size T := by
        simp only [Target.size, sumF_eq, List.map_cons, List.sum_cons, sizeL]
      rw [List.flatMap_cons, List.map_append, List.sum_append, h2]
      have h4 (es : List (ℕ × List ℤ)) (h3 : ∀ e ∈ es, e.2.length ≤ p.n + 1) :
          ((es.map fun e => (p.label g.1 e.1, mulL p.a (scaleL (2 ^ (p.E - p.digits g.1 e.1))
            (shiftL e.2)))).map fun e => sizeL e.2).sum ≤
          sizeL p.a * (2 ^ p.E * (5 ^ (p.n + 1) * (es.map fun e => sizeL e.2).sum)) := by
        induction es with
        | nil => exact Nat.zero_le _
        | cons e es ihe =>
          rw [List.forall_mem_cons] at h3
          have h5 : sizeL (mulL p.a (scaleL (2 ^ (p.E - p.digits g.1 e.1)) (shiftL e.2))) ≤
              sizeL p.a * (2 ^ p.E * (5 ^ (p.n + 1) * sizeL e.2)) := by
            refine (sizeL_mulL _ _).trans (Nat.mul_le_mul_left _ ?_)
            rw [sizeL_scaleL, Int.natAbs_pow]
            refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) ?_
            exact (sizeL_shiftL _).trans (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) h3.1))
          rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          exact (add_le_add h5 (ihe h3.2)).trans (le_of_eq (by ring))
      exact (add_le_add (h4 g.2 hT.1) (ih hT.2)).trans (le_of_eq (by ring))
  refine (h1 p.T hp.dim).trans ?_
  rw [Part.bound]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp.size.le))

/-- The sum of the sizes of the terms of a product is at most its bound. -/
theorem Fam.size_list {p : Fam} (hp : p.Fits) :
    (p.list.map fun e => sizeL e.2).sum ≤ p.bound := by
  rw [Fam.list, Fam.bound]
  generalize p.A = A
  induction A with
  | nil => exact Nat.zero_le _
  | cons e A ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (Part.size_list (p := p.part e) ⟨hp.dim, hp.size⟩) ih

/-- If the packed values of the sum of the products and of `m` times the table agree, and the
coefficients are small, then for each label the two polynomials agree at every element of every
commutative ring. -/
theorem sum_of_value {W N D m : ℕ} (hW : 0 < W) (hN : N % 2 = 1) (hD : W * (D + 1) < N)
    {ps : List Fam} {tab : List (ℕ × List ℤ)} (hf : ∀ p ∈ ps, p.Fits)
    (hn : ∀ p ∈ ps, ∀ e ∈ p.A, e.2.length + p.n ≤ D) (ht : ∀ e ∈ tab, e.2.length ≤ D + 1)
    (hs : (ps.map Fam.bound).sum + m * (tab.map fun e => sizeL e.2).sum < 2 ^ W)
    (h2 : listV (2 ^ N - 1) (2 ^ W) (ps.flatMap Fam.list) =
      .single 0 (m : ZMod (2 ^ N - 1)) * listV (2 ^ N - 1) (2 ^ W) tab) :
    ∀ (y : ℕ) {C : Type*} [CommRing C] (x : C),
      m * polyAt (atLabel tab y) x = polyAt (atLabel (ps.flatMap Fam.list) y) x := by
  intro y C _ x
  have h3 := congrArg (fun z : Lau (2 ^ N - 1) => z.coeff (y : ℤ)) h2
  have h7 (z : Lau (2 ^ N - 1)) (r : ZMod (2 ^ N - 1)) :
      (AddMonoidAlgebra.single 0 r * z).coeff (y : ℤ) = r * z.coeff (y : ℤ) :=
    AddMonoidAlgebra.coeff_single_zero_mul z r y
  simp only [h7, listV_coeff] at h3
  let c := addL (scaleL m (atLabel tab y)) (scaleL (-1) (atLabel (ps.flatMap Fam.list) y))
  have h4 : sizeL (atLabel (ps.flatMap Fam.list) y) ≤ (ps.map Fam.bound).sum := by
    refine (sizeL_atLabel _ _).trans ?_
    clear * - hf
    induction ps with
    | nil => exact Nat.zero_le _
    | cons p ps ih =>
      rw [List.forall_mem_cons] at hf
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      exact add_le_add (Fam.size_list hf.1) (ih hf.2)
  have h5 : polyAt c x = 0 := by
    refine eq_zero_of_num hW hN hD ?_ ?_ ?_ x
    · rw [length_addL, length_scaleL, length_scaleL]
      refine max_le (length_atLabel ht y) (length_atLabel (fun e he => ?_) y)
      obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
      obtain ⟨b, hb, he⟩ := List.mem_flatMap.1 he
      obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      have h6 := length_mulL b.2 (scaleL (2 ^ (p.E - (p.part b).digits g.1 e'.1)) (shiftL e'.2))
      rw [length_scaleL, length_shiftL] at h6
      have := (hf p hp).dim g hg e' he'
      have := hn p hp b hb
      refine h6.trans ?_
      omega
    · refine (sizeL_addL _ _).trans_lt ?_
      rw [sizeL_scaleL, sizeL_scaleL, Int.natAbs_natCast]
      have := Nat.mul_le_mul_left m (sizeL_atLabel tab y)
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul]
      omega
    · rw [polyAt_addL, polyAt_scaleL, polyAt_scaleL]
      push_cast at h3
      rw [h3]
      push_cast
      ring
  rw [polyAt_addL, polyAt_scaleL, polyAt_scaleL] at h5
  push_cast at h5
  linear_combination h5

/-- Under the condition `W * (D + 1) < N` the modulus `2 ^ N - 1` is positive. -/
theorem pos_of {W N D : ℕ} (hD : W * (D + 1) < N) : 0 < 2 ^ N - 1 := by
  have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The table, times `m`, contains the sums of the parts, label by label.** -/
theorem sum_of_check {W N D m : ℕ} (hW : 0 < W) (hN : N % 2 = 1) (hD : W * (D + 1) < N)
    {ps : List Fam} {tab : List (ℕ × List ℤ)} (hf : ∀ p ∈ ps, p.Fits)
    (hn : ∀ p ∈ ps, ∀ e ∈ p.A, e.2.length + p.n ≤ D) (ht : ∀ e ∈ tab, e.2.length ≤ D + 1)
    (hs : (ps.map Fam.bound).sum + m * (tab.map fun e => sizeL e.2).sum < 2 ^ W)
    (h : sumCheck (2 ^ N - 1) (2 ^ W) m ps tab = true) :
    (∀ p ∈ ps, p.Ok) ∧ ∀ (y : ℕ) {C : Type*} [CommRing C] (x : C),
      m * polyAt (atLabel tab y) x = polyAt (atLabel (ps.flatMap Fam.list) y) x := by
  obtain ⟨h1, h2⟩ := sumCheck_eq (pos_of hD) h
  exact ⟨h1, sum_of_value hW hN hD hf hn ht hs h2⟩

/-- **The same for a table of packed rows.** Its coefficients are at most `2 ^ 23` by their form. -/
theorem sum_of_rows {W N D m : ℕ} (hW : 0 < W) (hN : N % 2 = 1) (hD : W * (D + 1) < N)
    {ps : List Fam} {tab : List ℕ} (hf : ∀ p ∈ ps, p.Fits)
    (hn : ∀ p ∈ ps, ∀ e ∈ p.A, e.2.length + p.n ≤ D) (hD6 : 6 ≤ D)
    (hs : (ps.map Fam.bound).sum + m * (tab.length * (7 * 2 ^ 23)) < 2 ^ W)
    (h : sumRows (2 ^ N - 1) (2 ^ W) m ps tab = true) :
    (∀ p ∈ ps, p.Ok) ∧ ∀ (y : ℕ) {C : Type*} [CommRing C] (x : C),
      m * polyAt (atLabel (tab.map rowOf) y) x = polyAt (atLabel (ps.flatMap Fam.list) y) x := by
  rw [sumRows, force_eq] at h
  obtain ⟨h1, h2⟩ := fams_eq (pos_of hD) (fun _ h => sameRows_eq h) h
  refine ⟨h1, sum_of_value hW hN hD hf hn (fun e he => ?_) (lt_of_le_of_lt ?_ hs) h2⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 he
    simp only [rowOf, List.length_map, List.length_range]
    omega
  · refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
    rw [List.map_map]
    refine (List.sum_le_length_nsmul _ (7 * 2 ^ 23) fun x hx => ?_).trans (by simp)
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    have h3 (i : ℕ) : (Int.subNatNat (rowField r i) (2 ^ 23)).natAbs ≤ 2 ^ 23 := by
      have : rowField r i < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
      rw [Int.subNatNat_eq_coe]
      omega
    refine (List.sum_le_length_nsmul _ (2 ^ 23) fun x hx => ?_).trans (by simp [rowOf])
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact h3 i

end Sound

end QED.FourLoop.LineTrace

end
