/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegTag
public import QED.FourLoop.Passage.RowTestCode

/-!
# Reading stored tables, for many similar polynomials

The programs `withCols` and `withOrds` cut a large number into polynomials. If many polynomials of
a table begin alike, very many remaining numbers agree in their lowest `64` bits, and the kernel is
slow (see `RowLegTag`). Here the same programs are written with addends: the addend for a
polynomial is the remaining number modulo a prime. No proof uses anything about the addends.

* `withColsT_eq`: the new program for a stored system is equal to the old one;
* `withOrdsT_eq`: the same for a stored table of rows;
* `finCheck_of_tag`, `farCheck_of_tag`: the old test of a residual is true if the new one is, with
  the new program for the system.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)
open Leg (bindT bindT_eq bindDT bindDT_eq)

noncomputable section

variable {β : Type}

/-- The addend for the number `x`. -/
def tagOf (x : ℕ) (f : ℕ → β) : β := bindN (Nat.mod x 2305843009213693951) f

theorem tagOf_eq (x : ℕ) (f : ℕ → β) : tagOf x f = f (Nat.mod x 2305843009213693951) :=
  bindN_eq _ _

/-- The value of `f` at `n` digits of the width `a` from `x`, each minus `H`. The number `A` is
`2 ^ a`, and `H'` is `H - 1`. -/
def digsT (a A H H' : ℕ) (n : ℕ) : ℕ → (List ℤ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List ℤ → β) → β) (fun _ f => f [])
    (fun _ ih x f => bindN (Nat.shiftRight x a) fun x' => bindN (Nat.mod x A) fun r =>
      Bool.rec (bindN (Nat.sub H' r) fun k => ih x' fun l => f (Int.negSucc k :: l))
        (bindN (Nat.sub r H) fun k => ih x' fun l => f (Int.ofNat k :: l)) (Nat.ble H r)) n

/-- The digits of `withDigs`. -/
def digs (a A H n x : ℕ) : List ℤ := (withDigs a A H n x Prod.mk).1

theorem digs_succ (a A H n x : ℕ) :
    digs a A H (n + 1) x = Int.subNatNat (Nat.mod x A) H :: digs a A H n (x.shiftRight a) := by
  rw [digs, withDigs_succ, withDigs_eq]; rfl

theorem digsT_eq (a A H : ℕ) : ∀ (n x : ℕ) (f : List ℤ → β),
    digsT a A H (Nat.sub H 1) n x f = f (digs a A H n x)
  | 0, _, _ => rfl
  | n + 1, x, f => by
    have h : digsT a A H (Nat.sub H 1) (n + 1) x f =
        bindN (Nat.shiftRight x a) fun x' => bindN (Nat.mod x A) fun r =>
          Bool.rec (bindN (Nat.sub (Nat.sub H 1) r) fun k =>
              digsT a A H (Nat.sub H 1) n x' fun l => f (Int.negSucc k :: l))
            (bindN (Nat.sub r H) fun k =>
              digsT a A H (Nat.sub H 1) n x' fun l => f (Int.ofNat k :: l)) (Nat.ble H r) := rfl
    rw [h]
    simp only [bindN_eq, digsT_eq a A H n, digs_succ]
    rcases Nat.lt_or_ge (Nat.mod x A) H with h1 | h1
    · rw [Bool.eq_false_iff.2 fun e => absurd (Nat.le_of_ble_eq_true e) (Nat.not_le.2 h1),
        Int.subNatNat_of_lt h1, show Nat.sub (Nat.sub H 1) (Nat.mod x A) =
          Nat.pred (H - Nat.mod x A) from Nat.sub_right_comm H 1 _]
    · rw [Nat.ble_eq_true_of_le h1, Int.subNatNat_of_le h1]; rfl

/-- The digits do not depend on the rest of the number. -/
theorem digs_mod (a H : ℕ) : ∀ n x : ℕ, digs a (2 ^ a) H n (x % 2 ^ (a * n)) =
    digs a (2 ^ a) H n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [digs_succ, digs_succ]
    have h1 : x % 2 ^ (a * (n + 1)) % 2 ^ a = x % 2 ^ a :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_mul_of_pos_right a n.succ_pos))
    have h2 : (x % 2 ^ (a * (n + 1))) >>> a = (x >>> a) % 2 ^ (a * n) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_succ, Nat.pow_add,
        Nat.mul_comm, Nat.mod_mul_right_div_self]
    exact congrArg₂ (fun r l => Int.subNatNat r H :: l) h1
      ((congrArg (digs a (2 ^ a) H n) h2).trans (digs_mod a H n _))

/-- The rest of the number after the digits. -/
theorem withDigs_snd (a A H : ℕ) : ∀ n x : ℕ,
    (withDigs a A H n x Prod.mk).2 = x >>> (a * n)
  | 0, _ => rfl
  | n + 1, x => by
    rw [withDigs_succ, withDigs_eq]
    refine (withDigs_snd a A H n _).trans ?_
    rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
    rfl

/-- `withPol`, where the coefficients are read from the part of the number that contains them. -/
def withPolT (x : ℕ) (f : List ℤ → ℕ → β) : β :=
  tagOf x fun τ => bindT τ x fun x =>
  bindN (Nat.mod x 32) fun n => bindN (Nat.mod (Nat.shiftRight x 5) 256) fun a =>
  bindN (Nat.pow 2 a) fun A => bindN (Nat.pow 2 (Nat.pred a)) fun H => bindN (Nat.mul a n) fun s =>
  bindT τ (Nat.shiftRight (Nat.shiftRight x 13) s) fun x' =>
  bindN (Nat.mod (Nat.shiftRight x 13) (Nat.pow 2 s)) fun y =>
    digsT a A H (Nat.sub H 1) n y fun l => f l x'

theorem withPolT_eq : withPolT (β := β) = withPol := by
  funext x f
  unfold withPolT withPol
  simp only [tagOf_eq, bindT_eq, bindN_eq, digsT_eq]
  rw [withDigs_eq, withDigs_snd]
  exact congrArg (fun l => f l _) (digs_mod _ _ _ _)

/-- `withPols` with these parts. -/
def withPolsT (n : ℕ) : ℕ → (List (List ℤ) → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℤ) → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => withPolT x fun p x => ih x fun l x => f (p :: l) x) n

theorem withPolsT_eq (n : ℕ) : withPolsT (β := β) n = withPols n := by
  unfold withPolsT withPols
  simp only [withPolT_eq]

/-- `withEnts` with these parts. -/
def withEntsT (K n : ℕ) : ℕ → (List (ℕ × List (List ℤ)) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (ℕ × List (List ℤ)) → β) → β) (fun _ f => f [])
    (fun _ ih x f => tagOf x fun τ => bindT τ x fun x => bindN (Nat.mod x 1024) fun i =>
      bindT τ (Nat.shiftRight x 10) fun x => withPolsT K x fun p x => ih x fun l =>
        f ((i, p) :: l)) n

theorem withEntsT_eq (K n : ℕ) : withEntsT (β := β) K n = withEnts K n := by
  unfold withEntsT withEnts
  simp only [tagOf_eq, bindT_eq, bindN_eq, withPolsT_eq]

/-- `withCol` with these parts. -/
def withColT (K x : ℕ) (f : Col → β) : β :=
  withPolsT K x fun e x => tagOf x fun τ => bindT τ x fun x => bindN (Nat.mod x 1024) fun n =>
    bindT τ (Nat.shiftRight x 10) fun x => withEntsT K n x fun l => f ⟨e, l⟩

theorem withColT_eq (K : ℕ) : withColT (β := β) K = withCol K := by
  funext x f
  unfold withColT withCol
  simp only [tagOf_eq, bindT_eq, bindN_eq, withPolsT_eq, withEntsT_eq]

/-- `withCols` with these parts. -/
def withColsT (K : ℕ) (X : List ℕ) : (List Col → β) → β :=
  List.rec (motive := fun _ => (List Col → β) → β) (fun f => f [])
    (fun x _ ih f => withColT K x fun c => ih fun l => f (c :: l)) X

/-- **The columns of a stored system** are the same. -/
theorem withColsT_eq (K : ℕ) (X : List ℕ) : withColsT (β := β) K X = withCols K X := by
  unfold withColsT withCols
  simp only [withColT_eq]

/-! ### Tables with large coefficients -/

namespace Packed

/-- `withDigs` with the addend `τ` also for the digits. -/
def withDigsD (τ a A H : ℕ) (n : ℕ) : ℕ → (List ℤ → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List ℤ → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => bindT τ (Nat.mod x A) fun r => bindDT τ r H fun z =>
      bindT τ (Nat.shiftRight x a) fun x => ih x fun l x => f (z :: l) x) n

theorem withDigsD_eq (τ a A H n : ℕ) : withDigsD (β := β) τ a A H n = withDigs a A H n := by
  unfold withDigsD withDigs
  simp only [bindT_eq, bindDT_eq, bindN_eq, bindZ_eq]

/-- `withLens` with these parts. -/
def withLensT (w A H : ℕ) (m : ℕ) : ℕ → (List (List ℤ) → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℤ) → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => tagOf x fun τ => bindT τ x fun x => bindN (Nat.mod x 32) fun g =>
      bindT τ (Nat.shiftRight x 5) fun x =>
        withDigsD τ w A H g x fun p x => ih x fun l x => f (p :: l) x) m

theorem withLensT_eq (w A H m : ℕ) : withLensT (β := β) w A H m = withLens w A H m := by
  unfold withLensT withLens
  simp only [tagOf_eq, bindT_eq, bindN_eq, withDigsD_eq]

/-- `withOrds` with these parts. -/
def withOrdsT (w A H : ℕ) (m : ℕ) (n : ℕ) : ℕ → (List (List (List ℤ)) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List (List ℤ)) → β) → β) (fun _ f => f [])
    (fun _ ih x f => withLensT w A H m x fun q x => ih x fun l => f (q :: l)) n

/-- **The entries of a stored function** are the same. -/
theorem withOrdsT_eq (w A H m n : ℕ) : withOrdsT (β := β) w A H m n = withOrds w A H m n := by
  unfold withOrdsT withOrds
  simp only [withLensT_eq]

end Packed

/-! ### The checks of the residual -/

namespace Leg

/-- **The checks of a block at finite `x`** follow from the new test. -/
theorem finCheck_of_tag {B : Block} {N : ℕ} {os cs : List ℕ} {m₁ m₂ : ℕ}
    (h : withColsT 1 cs (fun S => B.finCheckT N os S m₁ m₂) = true) :
    withCols 1 cs (fun S => B.finCheck N os S m₁ m₂) = true := by
  rw [withColsT_eq, withCols_eq] at h
  rw [withCols_eq]
  rwa [Block.finCheckT_eq] at h

/-- **The checks of a block on the last leg** follow from the new test. -/
theorem farCheck_of_tag {B : Block} {A N : ℕ} {os cs : List ℕ} {m₁ m₂ : ℕ}
    (h : withColsT 1 cs (fun S => B.farCheckT A N os S m₁ m₂) = true) :
    withCols 1 cs (fun S => B.farCheck A N os S m₁ m₂) = true := by
  rw [withColsT_eq, withCols_eq] at h
  rw [withCols_eq]
  rwa [Block.farCheckT_eq] at h

end Leg

end

end QED.FourLoop.Passage
