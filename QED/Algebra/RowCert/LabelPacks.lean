/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPieces

/-!
# Lists of labels in a few large numbers

The list of labels of a certificate (`ByLabel.Labs`) has three numbers for each label. Here some
labels with their places are stored together in one number, so the compiled file has far fewer
objects. The test goes through the same labels and places as `ByLabel.check`.

* `ByLabel.Pack`: some labels in one number;
* `ByLabel.packCheck`: the test of a list of packs;
* `ByLabel.Pack.labs`: the labels of a pack in the form `Labs`;
* `ByLabel.checkBy_of_packCheck`: **an accepted list of packs gives an accepted list of labels**;
* `ByLabel.labelPiece_of_packs`: the same as a piece of a certificate.
-/

@[expose] public section

namespace QED.Algebra.RowCert.ByLabel

open QED.Algebra.CompactCert (force rec_eq force_eq)

/-- `n` labels in the number `N`, the first one in the lowest bits. A label has, from the lowest bit
on, one bit which is `1` for a label with the value zero, `19` bits for the number `c` of its
places, `w` bits for its difference to the label before it, minus one, and `44 c` bits for its
places, as in `Labs`. -/
structure Pack where
  /-- The number of the labels. -/
  n : Nat
  /-- The number of the bits for a difference. -/
  w : Nat
  /-- The labels. -/
  N : Nat

/-- Reads the first label of `N`, where `L'` is the label before it. It gives the lowest bit, the
number of the places, the places, the label, and the number with the other labels. -/
def readLab (w N L' : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  force (Nat.mod N (Nat.pow (nat_lit 2) (Nat.add w (nat_lit 20)))) fun h =>
  force (Nat.shiftRight N (Nat.add w (nat_lit 20))) fun N =>
  force (Nat.mod (Nat.shiftRight h (nat_lit 1)) (nat_lit 524288)) fun c =>
  force (Nat.add L' (Nat.succ (Nat.shiftRight h (nat_lit 20)))) fun L =>
  force (Nat.mod N (Nat.pow (nat_lit 2) (Nat.mul (nat_lit 44) c))) fun P =>
  force (Nat.shiftRight N (Nat.mul (nat_lit 44) c)) fun N =>
  f (Nat.mod h (nat_lit 2)) c P L N

/-- The test of `n` labels in the number `N`, and then `k`. The arguments after `N` are the label
before them and the sum of the weights. -/
def packRun (act : Nat → Nat → Nat → Kn → Kn) (isZ : Nat → Nat → Bool) (zero : Nat → Bool)
    (X w : Nat) (k : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ L m => k L m)
    (fun _ ih N L' m => readLab w N L' fun z c P L N =>
      Nat.rec (motive := fun _ => Bool)
        (places act L (fun e m v => cif Nat.beq e (nat_lit 0) then
          cif isZ L v then step (ih N L m) else false else false) c P X (nat_lit 0) m (nat_lit 0))
        (fun _ _ => cif zero L then
          places act L (fun e m _ => cif Nat.beq e (nat_lit 0) then step (ih N L m) else false)
            c P X (nat_lit 0) m (nat_lit 0) else false) z) n

/-- **The test of a list of packs.** This is `checkBy` for the labels of the packs. -/
noncomputable def packCheck (act : Nat → Nat → Nat → Kn → Kn) (isZ : Nat → Nat → Bool)
    (zero : Nat → Bool) (X A B W : Nat) (l : List Pack) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun L' m => cif Nat.ble L' B then cif Nat.ble W (nat_lit 67108864) then Nat.beq m W else false
      else false)
    (fun p _ ih => Pack.rec (motive := fun _ => Nat → Nat → Bool)
      (fun n w N => packRun act isZ zero X w ih n N) p) l A (nat_lit 0)

/-! ### The labels of a pack -/

/-- The first `n` labels of the number `N`, after the label `L'`. -/
def labsOf (w : ℕ) : ℕ → ℕ → ℕ → Labs
  | 0, _, _ => .nil
  | n + 1, N, L' =>
    let h := N % 2 ^ (w + 20)
    let c := (h >>> 1) % 524288
    let L := L' + (h >>> 20 + 1)
    let r := labsOf w n (N >>> (w + 20) >>> (44 * c)) L
    let P := (N >>> (w + 20)) % 2 ^ (44 * c)
    if h % 2 = 0 then .cons L c P r else .zer L c P r

/-- The last of the first `n` labels of the number `N`, after the label `L'`. -/
def lastOf (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, L' => L'
  | n + 1, N, L' =>
    let h := N % 2 ^ (w + 20)
    let c := (h >>> 1) % 524288
    lastOf w n (N >>> (w + 20) >>> (44 * c)) (L' + (h >>> 20 + 1))

/-- The labels of the pack `p`, after the label `A`. -/
def Pack.labs (p : Pack) (A : ℕ) : Labs := labsOf p.w p.n p.N A

/-- The labels of all packs, after the label `A`. -/
def packLabs : List Pack → ℕ → List Labs
  | [], _ => []
  | p :: l, A => p.labs A :: packLabs l (lastOf p.w p.n p.N A)

variable {act : ℕ → ℕ → ℕ → Kn → Kn} {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {X B W : ℕ}

theorem checkGo_nil (ls : List Labs) (A m : ℕ) :
    checkGo act isZ zero X B W (.nil :: ls) A m = checkGo act isZ zero X B W ls A m := rfl

theorem checkGo_cons (L n P : ℕ) (r : Labs) (ls : List Labs) (A m : ℕ) :
    checkGo act isZ zero X B W (.cons L n P r :: ls) A m = cif Nat.blt A L then
      places act L (fun e m v => cif Nat.beq e 0 then
        cif isZ L v then step (checkGo act isZ zero X B W (r :: ls) L m) else false else false)
          n P X 0 m 0 else false := rfl

theorem checkGo_zer (L n P : ℕ) (r : Labs) (ls : List Labs) (A m : ℕ) :
    checkGo act isZ zero X B W (.zer L n P r :: ls) A m = cif Nat.blt A L then cif zero L then
      places act L (fun e m _ => cif Nat.beq e 0 then
        step (checkGo act isZ zero X B W (r :: ls) L m) else false) n P X 0 m 0
          else false else false := rfl

/-- One label of the test. -/
theorem packRun_succ (w : ℕ) (k : ℕ → ℕ → Bool) (n N A m : ℕ) :
    packRun act isZ zero X w k (n + 1) N A m = readLab w N A fun z c P L N =>
      Nat.rec (motive := fun _ => Bool)
        (places act L (fun e m v => cif Nat.beq e 0 then
          cif isZ L v then step (packRun act isZ zero X w k n N L m) else false else false)
            c P X 0 m 0)
        (fun _ _ => cif zero L then places act L (fun e m _ => cif Nat.beq e 0 then
          step (packRun act isZ zero X w k n N L m) else false) c P X 0 m 0 else false) z := rfl

/-- The test of the labels in one number is that of the list `labsOf`. -/
theorem packRun_eq (w : ℕ) (ls : ℕ → List Labs) {k : ℕ → ℕ → Bool}
    (hk : ∀ L m, k L m = checkGo act isZ zero X B W (ls L) L m) : ∀ n N A m : ℕ,
    packRun act isZ zero X w k n N A m =
      checkGo act isZ zero X B W (labsOf w n N A :: ls (lastOf w n N A)) A m := by
  intro n
  induction n with
  | zero => exact fun N A m => hk A m
  | succ n ih =>
    intro N A m
    set h := N % 2 ^ (w + 20) with hh
    set c := (h >>> 1) % 524288 with hc
    set L := A + (h >>> 20 + 1) with hL
    set P := (N >>> (w + 20)) % 2 ^ (44 * c) with hP
    set N' := N >>> (w + 20) >>> (44 * c) with hN
    have hA : Nat.blt A L = true := Nat.ble_eq_true_of_le (by omega)
    have e1 : packRun act isZ zero X w k (n + 1) N A m = Nat.rec (motive := fun _ => Bool)
        (places act L (fun e m v => cif Nat.beq e 0 then
          cif isZ L v then step (packRun act isZ zero X w k n N' L m) else false else false)
            c P X 0 m 0)
        (fun _ _ => cif zero L then places act L (fun e m _ => cif Nat.beq e 0 then
          step (packRun act isZ zero X w k n N' L m) else false) c P X 0 m 0 else false)
        (h % 2) := by
      rw [packRun_succ]
      simp only [readLab, force_eq]
      rfl
    have e2 : labsOf w (n + 1) N A =
        if h % 2 = 0 then .cons L c P (labsOf w n N' L) else .zer L c P (labsOf w n N' L) := rfl
    have e3 : lastOf w (n + 1) N A = lastOf w n N' L := rfl
    rw [e1, e2, e3]
    rcases hz : h % 2 with _ | z
    · rw [ite_eq_left rfl, checkGo_cons, hA]
      simp only [ih]
      rfl
    · rw [ite_eq_right (Nat.succ_ne_zero z), checkGo_zer, hA]
      simp only [ih]

/-- **An accepted list of packs gives an accepted list of labels.** -/
theorem checkBy_of_packCheck {A : ℕ} {l : List Pack}
    (h : packCheck act isZ zero X A B W l = true) :
    checkBy act isZ zero X A B W (packLabs l A) = true := by
  have key : ∀ (l : List Pack) (A m : ℕ), List.rec (motive := fun _ => Nat → Nat → Bool)
      (fun L' m => cif Nat.ble L' B then cif Nat.ble W 67108864 then Nat.beq m W else false
        else false)
      (fun p _ ih => Pack.rec (motive := fun _ => Nat → Nat → Bool)
        (fun n w N => packRun act isZ zero X w ih n N) p) l A m =
      checkGo act isZ zero X B W (packLabs l A) A m := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons p l ih => exact fun A m => packRun_eq p.w (packLabs l) ih p.n p.N A m
  rw [checkBy_eq, ← key]
  exact h

/-- **An accepted list of packs is a piece of a certificate.** -/
theorem labelPiece_of_packs {isZ : ℕ → Bool} {A : ℕ} (l : List Pack)
    (h : packCheck act (fun _ => isZ) zero X A B W l = true) :
    LabelPiece act isZ zero X A B W :=
  ⟨packLabs l A, checkBy_of_packCheck h⟩

end QED.Algebra.RowCert.ByLabel
