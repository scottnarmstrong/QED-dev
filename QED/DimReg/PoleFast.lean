/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.NumTable
public import QED.Algebra.CompactCert.Core

/-!
# The checks of the tables in the form for the kernel

`stepPk` and `stepQk` are `Pack.stepP` and `Pack.stepQ`, written with the operations that the kernel
does on literals, and with intermediate results evaluated before they are used (`force`).
-/

@[expose] public section

open QED.Algebra.CompactCert (force)

namespace QED.DimReg.LineCont.Pack

theorem force_eq' {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

/-- `satS` with evaluated steps. -/
noncomputable def satK (H c r : ℕ) : ℕ :=
  force (Nat.sub (Nat.lor c H) r) fun x => force (Nat.land x H) fun g =>
    Nat.land x (Nat.sub g (Nat.shiftRight g (nat_lit 3)))

theorem satK_eq (H c r : ℕ) : satK H c r = satS H c r := by
  simp only [satK, force_eq']; rfl

/-- The value of the table at `x`, compared with `p`. -/
noncomputable def leAt (t : Tab) (p x : ℕ) : Bool :=
  Tab.rec (motive := fun _ => Bool) false (fun _ c v _ gl gr =>
    Bool.rec (Bool.rec (Nat.ble (Nat.mod v (nat_lit 8)) p) gr (Nat.blt c x)) gl (Nat.blt x c)) t

theorem leAt_eq (t : Tab) (p x : ℕ) :
    leAt t p x = (t.get x).elim false fun w => Nat.ble (w % 8) p := by
  induction t with
  | leaf => rfl
  | node l c v r hl hr =>
    have h1 : leAt (.node l c v r) p x = Bool.rec (Bool.rec (Nat.ble (Nat.mod v 8) p)
      (leAt r p x) (Nat.blt c x)) (leAt l p x) (Nat.blt x c) := rfl
    have h2 : (Tab.node l c v r).get x = bif Nat.blt x c then l.get x else
      bif Nat.blt c x then r.get x else some v := rfl
    rw [h1, h2, hl, hr]
    cases Nat.blt x c <;> cases Nat.blt c x <;> rfl

/-- All members of a list pass. -/
noncomputable def allK {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec false ih (f a)) l

theorem allK_eq {α : Type} (f : α → Bool) (l : List α) : allK f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : allK f (a :: l) = Bool.rec false (allK f l) (f a) := rfl
    rw [h, ih, List.all_cons]
    cases f a <;> rfl

/-- The check of one entry of the table for positive labels. -/
noncomputable def stepPk (H nz : ℕ) (As : List ℕ) (t : Tab) (c v : ℕ) : Bool :=
  Bool.rec (force (Nat.mul (nat_lit 4) (Nat.div v (nat_lit 8))) fun s =>
    force (Nat.mod (Nat.shiftRight c s) (nat_lit 16)) fun d =>
    Bool.rec false (Bool.rec
      -- the slack is negative: no loss
      (allK (fun a => Bool.rec (force (satK H c a) (leAt t (Nat.mod v (nat_lit 8)))) true
        (Nat.beq (Nat.mod (Nat.shiftRight a s) (nat_lit 16)) (nat_lit 0))) As)
      -- the slack is zero: one power is lost
      (Bool.rec false (Bool.rec false
        (force (Nat.sub (Nat.mod v (nat_lit 8)) (nat_lit 1)) fun p =>
        allK (fun a => Bool.rec (force (satK H c a) (leAt t p)) true
          (Nat.beq (Nat.mod (Nat.shiftRight a s) (nat_lit 16)) (nat_lit 0))) As)
        (Nat.beq (Nat.mod (Nat.shiftRight nz (Nat.div v (nat_lit 8))) (nat_lit 2)) (nat_lit 1)))
        (Nat.ble (nat_lit 1) (Nat.mod v (nat_lit 8))))
      (Nat.beq d (nat_lit 1))) (Nat.ble (nat_lit 1) d)) true (Nat.beq c (nat_lit 0))

theorem ble_add_one (a p : ℕ) (hp : Nat.ble 1 p = true) :
    Nat.ble (a + 1) p = Nat.ble a (p - 1) := by
  rw [Nat.ble_eq] at hp
  rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
  omega

theorem stepPk_eq (H nz : ℕ) (As : List ℕ) (t : Tab) (c v : ℕ) :
    stepPk H nz As t c v = stepP H nz As t c v := by
  simp only [stepPk, stepP, force_eq', leAt_eq, satK_eq, allK_eq]
  change _ = (Nat.beq c 0 || _)
  cases Nat.beq c 0 with
  | true => rfl
  | false =>
    change _ = (Nat.ble 1 (c >>> (4 * (v / 8)) % 16) && _)
    change (Bool.rec false _ (Nat.ble 1 (c >>> (4 * (v / 8)) % 16)) : Bool) = _
    cases Nat.ble 1 (c >>> (4 * (v / 8)) % 16) with
    | false => rfl
    | true =>
      change (Bool.rec _ _ (Nat.beq (c >>> (4 * (v / 8)) % 16) 1) : Bool) = _
      have hb : ∀ a b : ℕ, (a == b) = Nat.beq a b := fun _ _ => rfl
      simp only [hb]
      cases Nat.beq (c >>> (4 * (v / 8)) % 16) 1 with
      | false =>
        simp only [Bool.true_and, Bool.cond_false, Bool.not_false, Bool.true_or, add_zero]
        refine congrArg (fun f => List.all As f) (funext fun a => ?_)
        change (Bool.rec _ true (Nat.beq (a >>> (4 * (v / 8)) % 16) 0) : Bool) = _
        cases Nat.beq (a >>> (4 * (v / 8)) % 16) 0 <;> rfl
      | true =>
        simp only [Bool.true_and, Bool.cond_true, Bool.not_true, Bool.false_or]
        change (Bool.rec false _ (Nat.ble 1 (v % 8)) : Bool) = _
        cases hp : Nat.ble 1 (v % 8) with
        | false => rfl
        | true =>
          simp only [Bool.true_and]
          change (Bool.rec false _ (Nat.beq (nz >>> (v / 8) % 2) 1) : Bool) = _
          cases Nat.beq (nz >>> (v / 8) % 2) 1 with
          | false => rfl
          | true =>
            simp only [Bool.true_and]
            refine congrArg (fun f => List.all As f) (funext fun a => ?_)
            simp only [ble_add_one _ _ hp]
            change (Bool.rec _ true (Nat.beq (a >>> (4 * (v / 8)) % 16) 0) : Bool) = _
            cases Nat.beq (a >>> (4 * (v / 8)) % 16) 0 <;> rfl

/-- The check of one entry of the table for numerators. -/
noncomputable def stepQk (H HK s : ℕ) (Es : List (ℕ × ℕ)) (tP tQ : Tab) (x v : ℕ) : Bool :=
  force (Nat.pow (nat_lit 2) s) fun M => force (Nat.div x M) fun r => force (Nat.mod x M) fun c =>
  force (Nat.mul (nat_lit 4) (Nat.div v (nat_lit 8))) fun b =>
  force (Nat.mod v (nat_lit 8)) fun p =>
  Bool.rec false (allK (fun e => Prod.rec (fun e1 e2 => Bool.rec
    (Bool.rec true (force (satK HK r e1) fun r' => force (satK H c e2) fun c' =>
      Bool.rec (force (Nat.add (Nat.mul r' M) c') (leAt tQ p)) (leAt tP p c')
        (Nat.beq r' (nat_lit 0))) (Nat.beq (satK HK e1 r) (nat_lit 0))) true
    (Nat.beq (Nat.mod (Nat.shiftRight e1 b) (nat_lit 16)) (nat_lit 0))) e) Es)
    (Nat.ble (nat_lit 1) (Nat.mod (Nat.shiftRight r b) (nat_lit 16)))

theorem stepQk_eq (H HK s : ℕ) (Es : List (ℕ × ℕ)) (tP tQ : Tab) (x v : ℕ) :
    stepQk H HK s Es tP tQ x v = stepQ H HK s Es tP tQ x v := by
  simp only [stepQk, stepQ, force_eq', satK_eq, leAt_eq, allK_eq]
  change (Bool.rec false _ (Nat.ble 1 ((x / 2 ^ s) >>> (4 * (v / 8)) % 16)) : Bool) = _
  cases Nat.ble 1 ((x / 2 ^ s) >>> (4 * (v / 8)) % 16) with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    refine congrArg (fun f => List.all Es f) (funext fun ⟨e1, e2⟩ => ?_)
    have hb : ∀ a b : ℕ, (a == b) = Nat.beq a b := fun _ _ => rfl
    simp only [hb, getQ]
    change (Bool.rec _ true (Nat.beq (e1 >>> (4 * (v / 8)) % 16) 0) : Bool) = _
    cases Nat.beq (e1 >>> (4 * (v / 8)) % 16) 0 with
    | true => rfl
    | false =>
      change (Bool.rec true _ (Nat.beq (satS HK e1 (x / 2 ^ s)) 0) : Bool) = _
      cases Nat.beq (satS HK e1 (x / 2 ^ s)) 0 with
      | false => rfl
      | true =>
        change (Bool.rec _ _ (Nat.beq (satS HK (x / 2 ^ s) e1) 0) : Bool) = _
        cases Nat.beq (satS HK (x / 2 ^ s) e1) 0 <;> rfl

theorem allP_of {H nz : ℕ} {As : List ℕ} {t : Tab} (h : t.all (stepPk H nz As t) = true) :
    t.all (stepP H nz As t) = true := by
  rwa [funext fun c => funext fun v => stepPk_eq H nz As t c v] at h

theorem allQ_of {H HK s : ℕ} {Es : List (ℕ × ℕ)} {tP tQ : Tab}
    (h : tQ.all (stepQk H HK s Es tP tQ) = true) : tQ.all (stepQ H HK s Es tP tQ) = true := by
  rwa [funext fun x => funext fun v => stepQk_eq H HK s Es tP tQ x v] at h

end QED.DimReg.LineCont.Pack
