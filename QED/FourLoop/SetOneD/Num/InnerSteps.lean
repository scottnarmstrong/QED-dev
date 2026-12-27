/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerCheck

/-!
# The check of the numerator with a tree that is evaluated in short steps

`numOK` evaluates the tree after each polynomial, so a long polynomial gives a deep nested sum.
`numSteps` evaluates it after every 16 monomials. It has the same value, `numSteps_eq`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR (Data)
open QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open Sparse

/-- Adds the monomials of a polynomial, multiplied by `s`, evaluates the tree after `k` monomials
and then after every 16, and applies `g`. -/
def addSteps (s : ℤ) : Sparse → ℕ → Tree → (Tree → Bool) → Bool
  | [], _, t, g => g t
  | m :: p, 0, t, g => (t.add (code m.2) (s * m.1)).force fun t' => addSteps s p 16 t' g
  | m :: p, k + 1, t, g => addSteps s p k (t.add (code m.2) (s * m.1)) g

theorem addSteps_eq (s : ℤ) (g : Tree → Bool) :
    ∀ (p : Sparse) (k : ℕ) (t : Tree), addSteps s p k t g = g (addAll s p t)
  | [], _, _ => by rw [addSteps, addAll]
  | m :: p, 0, t => by rw [addSteps, Tree.force_eq, addSteps_eq s g p, addAll]
  | m :: p, k + 1, t => by rw [addSteps, addSteps_eq s g p, addAll]

/-- The function `rows` with `addSteps`. -/
def rowSteps {A : Type} (n : ℤ) (f : A → Sparse) : List A → Tree → (Tree → Bool) → Bool
  | [], t, g => g t
  | a :: l, t, g => (f a).all (fun m => decide (m.2.length < 32)) &&
      addSteps n (f a) 16 t fun t' => t'.force fun t' => rowSteps n f l t' g

theorem rowSteps_eq {A : Type} (n : ℤ) (f : A → Sparse) (g : Tree → Bool) :
    ∀ (l : List A) (t : Tree), rowSteps n f l t g = rows n f l t g
  | [], _ => by rw [rowSteps, rows]
  | a :: l, t => by
    rw [rowSteps, rows, addSteps_eq, Tree.force_eq, Tree.force_eq, rowSteps_eq n f g l]

/-- The check of the numerator, in short steps. -/
def numSteps (S : Data) (k : ℕ) (C : TermData) (Q : List Pairs) : Bool :=
  rowSteps 1 (fun m => scale 4 [] (numMono C m)) (S.tm k).num .leaf fun t =>
    rowSteps (-1) loopRow ((C.loops.zip Q).flatMap fun P => P.2.map fun r => (P.1, r)) t Tree.zero

/-- **The two checks are the same.** -/
theorem numSteps_eq (S : Data) (k : ℕ) (C : TermData) (Q : List Pairs) :
    numSteps S k C Q = numOK S k C Q := by
  rw [numSteps, numOK, sameLong, rowSteps_eq]
  congr 1
  funext t
  exact rowSteps_eq _ _ _ _ _

end QED.FourLoop.QuenchedLoop.Num.Inner
end
