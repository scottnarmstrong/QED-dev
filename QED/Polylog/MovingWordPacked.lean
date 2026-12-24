/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordSum

/-!
# Checking expansions of moving words by derivatives: computation

A sum of products (word in the current variable times moving words at infinity) equals a sum of
words exactly if the limits at the base point agree and the derivatives along every kernel agree.
The derivative strips the first letter of the word or deletes one letter of one moving word, so
no shuffles occur, and the recursion ends at weight zero.

Keys are packed numbers: the word in the current variable in base `64` (first letter lowest,
letters shifted by one) plus `2 ^ 24` times the moving words, given by their indices in a table,
in base `4096`. All functions are written with recursors and continuations, because the kernel
runs them: `mwpForce` hands an evaluated literal to its continuation.
-/

@[expose] public section

namespace QED.Polylog.MwordPacked

/-- Evaluate a number: the continuation gets a literal. -/
def mwpForce {R : Type} (n : ℕ) (k : ℕ → R) : R :=
  Nat.rec (motive := fun _ => R) (k 0) (fun m _ => k m) (Nat.add n 1)

/-- Formal sums: key, positive and negative part of the coefficient. -/
inductive Sum
  | nil
  | cons (key a b : ℕ) (t : Sum)

/-- Search tree of collected terms. -/
inductive Tree
  | nil
  | node (l : Tree) (key a b : ℕ) (r : Tree)

/-- One search tree for every kernel. -/
inductive Forest
  | nil
  | node (l : Forest) (k : ℕ) (t : Tree) (r : Forest)

/-- Target: the words as a tree (first child, next sibling) with the constants at every word. -/
inductive Target
  | nil
  | node (k : ℕ) (m : Sum) (sub next : Target)

/-- Derivative of a moving word: kernel, index of the shorter word, coefficient. -/
inductive Diff
  | nil
  | cons (k id a b : ℕ) (t : Diff)

/-- Table of the moving words by binary digits of the index: the word as a number in base `1024`,
its derivative, its limit. -/
inductive Table
  | leaf
  | node (w : ℕ) (d : Diff) (m : Sum) (l r : Table)

/-- Insert a term. -/
noncomputable def Tree.ins (key a b : ℕ) (t : Tree) : (Tree → Bool) → Bool :=
  Tree.rec (motive := fun _ => (Tree → Bool) → Bool) (fun K => K (.node .nil key a b .nil))
    (fun l q c d r il ir K => cond (Nat.beq key q)
      (mwpForce (Nat.add a c) fun a => mwpForce (Nat.add b d) fun b => K (.node l q a b r))
      (cond (Nat.ble key q) (il fun l => K (.node l q c d r)) (ir fun r => K (.node l q c d r)))) t

/-- Insert a term for one kernel. -/
noncomputable def Forest.ins (k key a b : ℕ) (f : Forest) : (Forest → Bool) → Bool :=
  Forest.rec (motive := fun _ => (Forest → Bool) → Bool)
    (fun K => K (.node .nil k (.node .nil key a b .nil) .nil))
    (fun l q t r il ir K => cond (Nat.beq k q) (t.ins key a b fun t => K (.node l q t r))
      (cond (Nat.ble k q) (il fun l => K (.node l q t r)) (ir fun r => K (.node l q t r)))) f

/-- The tree of one kernel. -/
noncomputable def Forest.get (k : ℕ) (f : Forest) : Tree :=
  Forest.rec (motive := fun _ => Tree) .nil
    (fun _ q t _ il ir => cond (Nat.beq k q) t (cond (Nat.ble k q) il ir)) f

/-- The terms with nonzero coefficient, in front of a sum. The root comes first: when the result is
inserted in a tree again, the new tree is as balanced as the old one. -/
noncomputable def Tree.toSum (t : Tree) : Sum → Sum :=
  Tree.rec (motive := fun _ => Sum → Sum) (fun S => S)
    (fun _ q a b _ il ir S => cond (Nat.beq a b) (il (ir S)) (.cons q a b (il (ir S)))) t

/-- The empty sum. -/
noncomputable def Sum.isNil (E : Sum) : Bool :=
  Sum.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ => false) E

/-- Subtract a sum from a tree. -/
noncomputable def Sum.sub (E : Sum) : Tree → (Tree → Bool) → Bool :=
  Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun key a b _ ih t K => t.ins key b a fun t => ih t K) E

/-- Row of the table; an index that does not occur belongs to the empty word. -/
noncomputable def Table.get {R : Type} (W : Table) : ℕ → (ℕ → Diff → Sum → R) → R :=
  Table.rec (motive := fun _ => ℕ → (ℕ → Diff → Sum → R) → R)
    (fun _ K => K 0 .nil (.cons 0 1 0 .nil))
    (fun w d m _ _ il ir n K => cond (Nat.beq n 1) (K w d m)
      (mwpForce (Nat.div n 2) fun n' => cond (Nat.beq (Nat.mod n 2) 0) (il n' K) (ir n' K))) W

/-- Insert a digit in a packed list, largest digit last. -/
noncomputable def insDigit (f v : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun p => Nat.add (Nat.mul p 4096) v)
    (fun _ ih p => cond (Nat.ble (Nat.mod p 4096) v) (Nat.add (Nat.mul p 4096) v)
      (Nat.add (Nat.mul (ih (Nat.div p 4096)) 4096) (Nat.mod p 4096))) f

/-- Insert all digits of a packed list. -/
noncomputable def insDigits (f : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (ℕ → Bool) → Bool)
    (fun v p K => cond (Nat.beq v 0) (K p) false)
    (fun _ ih v p K => cond (Nat.beq v 0) (K p)
      (mwpForce (insDigit 5 (Nat.mod v 4096) p) fun p => mwpForce (Nat.div v 4096) fun v =>
        ih v p K)) f

/-- Add the derivative of one moving word times the other factors, only along the kernel `sel`
unless `sel = 0`. -/
noncomputable def Diff.add (sel y rest a b : ℕ) (d : Diff) : Forest → (Forest → Bool) → Bool :=
  Diff.rec (motive := fun _ => Forest → (Forest → Bool) → Bool) (fun f K => K f)
    (fun k id p n _ ih f K => cond (cond (Nat.beq sel 0) true (Nat.beq sel k))
      (mwpForce (Nat.add y (Nat.mul 16777216
        (cond (Nat.beq id 0) rest (insDigit 5 id rest)))) fun key =>
      mwpForce (Nat.add (Nat.mul a p) (Nat.mul b n)) fun a' =>
      mwpForce (Nat.add (Nat.mul a n) (Nat.mul b p)) fun b' =>
      f.ins k key a' b' fun f => ih f K) (ih f K)) d

/-- The derivatives of all moving words of a product `p`; `q` is the place value of the current
digit. -/
noncomputable def addFactors (W : Table) (sel y p a b fuel : ℕ) :
    ℕ → Forest → (Forest → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → Forest → (Forest → Bool) → Bool)
    (fun q f K => cond (Nat.beq (Nat.div p q) 0) (K f) false)
    (fun _ ih q f K => mwpForce (Nat.div p q) fun h => cond (Nat.beq h 0) (K f)
      (W.get (Nat.mod h 4096) fun _ d _ =>
        mwpForce (Nat.add (Nat.mul (Nat.div h 4096) q) (Nat.mod p q)) fun rest =>
        d.add sel y rest a b f fun f => mwpForce (Nat.mul q 4096) fun q => ih q f K)) fuel

/-- Add the product of the limits of the factors of `p`, times the atoms `c`. -/
noncomputable def addLimit (W : Table) (fuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool)
    (fun p c a b t K => cond (Nat.beq p 0) (t.ins c a b K) false)
    (fun _ ih p c a b t K => cond (Nat.beq p 0) (t.ins c a b K)
      (W.get (Nat.mod p 4096) fun _ _ m => mwpForce (Nat.div p 4096) fun p' =>
        Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
          (fun v u d _ ih' t K => insDigits 5 v c fun c =>
            mwpForce (Nat.add (Nat.mul a u) (Nat.mul b d)) fun a' =>
            mwpForce (Nat.add (Nat.mul a d) (Nat.mul b u)) fun b' =>
            ih p' c a' b' t fun t => ih' t K) m t K)) fuel

/-- One term of `Sum.build`; `N = 2 ^ 24` and `M = 64`. -/
noncomputable def buildStep (N M : ℕ) (W : Table) (sel key a b : ℕ)
    (ih : Forest → Tree → (Forest → Tree → Bool) → Bool) (f : Forest) (t : Tree)
    (K : Forest → Tree → Bool) : Bool :=
  mwpForce (Nat.mod key N) fun y => mwpForce (Nat.div key N) fun p =>
    addFactors W sel y p a b 5 1 f fun f => cond (Nat.beq y 0)
      (cond (Nat.beq sel 0) (addLimit W 5 p 0 a b t fun t => ih f t K) (ih f t K))
      (cond (cond (Nat.beq sel 0) true (Nat.beq sel (Nat.mod y M)))
        (mwpForce (Nat.add (Nat.div y M) (Nat.mul N p)) fun key' =>
          f.ins (Nat.mod y M) key' a b fun f => ih f t K) (ih f t K))

/-- Derivatives along the kernels, and the limits if `sel = 0`. -/
noncomputable def Sum.build (W : Table) (sel : ℕ) (E : Sum) :
    Forest → Tree → (Forest → Tree → Bool) → Bool :=
  Sum.rec (motive := fun _ => Forest → Tree → (Forest → Tree → Bool) → Bool) (fun f t K => K f t)
    (fun key a b _ ih => buildStep 16777216 64 W sel key a b ih) E

/-- `k` is one of the first letters of the target. -/
noncomputable def Target.has (k : ℕ) (F : Target) : Bool :=
  Target.rec (motive := fun _ => Bool) false (fun q _ _ _ _ ih => cond (Nat.beq k q) true ih) F

/-- Every kernel that is not a first letter of the target has derivative zero. -/
noncomputable def Forest.covered (F : Target) (f : Forest) : Bool :=
  Forest.rec (motive := fun _ => Bool) true
    (fun _ k t _ il ir => cond il (cond ir (cond (F.has k) true (t.toSum .nil).isNil) false)
      false) f

/-- The tree has only zero coefficients after subtraction of `m`. -/
noncomputable def Tree.isSum (t : Tree) (m : Sum) : Bool := m.sub t fun t => (t.toSum .nil).isNil

/-- `E` equals the constant `m` plus the words of the target. -/
noncomputable def check (W : Table) (fuel : ℕ) : Sum → Sum → Target → Bool :=
  Nat.rec (motive := fun _ => Sum → Sum → Target → Bool) (fun _ _ _ => false)
    (fun _ ih E m F => E.build W 0 .nil .nil fun f t =>
      cond (t.isSum m) (cond (f.covered F)
        (Target.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun k m s _ _ ih' lo => cond (Nat.ble lo k)
            (cond (ih ((f.get k).toSum .nil) m s) (ih' (Nat.succ k)) false) false) F 0)
        false) false) fuel

/-- Continue with the derivative along a list of kernels. -/
noncomputable def along (W : Table) (l : List ℕ) : Sum → (Sum → Bool) → Bool :=
  List.rec (motive := fun _ => Sum → (Sum → Bool) → Bool) (fun E K => K E)
    (fun k _ ih E K => E.build W k .nil .nil fun f _ => ih ((f.get k).toSum .nil) K) l

/-- One step of the check, without the derivatives themselves. -/
noncomputable def checkTop (W : Table) (E m : Sum) (F : Target) : Bool :=
  E.build W 0 .nil .nil fun f t => cond (t.isSum m) (f.covered F) false

/-! ### Control

A moving word with derivative `0` and limit `-1` times an atom. An earlier version of `addLimit` lost
the sign and accepted the limit `0`. -/

example : check (.node 1 .nil (.cons 1 0 1 .nil) .leaf .leaf) 1 (.cons 16777216 1 0 .nil)
    (.cons 1 0 1 .nil) .nil = true := by decide +kernel

example : check (.node 1 .nil (.cons 1 0 1 .nil) .leaf .leaf) 1 (.cons 16777216 1 0 .nil)
    .nil .nil = false := by decide +kernel

end QED.Polylog.MwordPacked

end
