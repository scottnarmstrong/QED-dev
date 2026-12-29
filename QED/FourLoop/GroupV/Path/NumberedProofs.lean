/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Nat.Notation
public meta import Lean.Elab.Term

/-!
# One theorem from many theorems with numbers in their names

A statement for all `i < N` is often proved by `N` theorems `name0`, `name1`, … from many files. The
term `numbered_proofs% name` puts them together: where a proof of `∀ i < N, P i` is expected, it
takes the theorems `name0`, …, `name(N - 1)` as proofs of `P 0`, …, `P (N - 1)`. The proof is a
binary tree of the two lemmas below, so its depth is about `log N`. A theorem that is not there is
an error, and the kernel compares the statement of each theorem with `P i`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

/-- A property of one number, as a property of all numbers of an interval. -/
theorem forall_between_of_single {P : ℕ → Prop} {a : ℕ} (h : P a) :
    ∀ i, a ≤ i → i < a + 1 → P i :=
  fun _ h1 h2 => (Nat.le_antisymm (Nat.le_of_lt_succ h2) h1) ▸ h

/-- Two intervals one after the other. -/
theorem forall_between_append {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ i, a ≤ i → i < b → P i)
    (h2 : ∀ i, b ≤ i → i < c → P i) : ∀ i, a ≤ i → i < c → P i :=
  fun i h3 h4 => (Nat.lt_or_ge i b).elim (h1 i h3) fun h => h2 i h h4

end QED.FourLoop.GroupV.Path

end

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Term Meta

/-- The proof for the numbers from `a` to `b - 1`. -/
partial def intervalProof (P : Expr) (proof : Nat → TermElabM Expr) (a b : Nat) :
    TermElabM Expr := do
  if b = a + 1 then
    return mkApp3 (mkConst ``forall_between_of_single) P (mkNatLit a) (← proof a)
  let m := (a + b) / 2
  return mkAppN (mkConst ``forall_between_append) #[P, mkNatLit a, mkNatLit m, mkNatLit b,
    ← intervalProof P proof a m, ← intervalProof P proof m b]

/-- See the head of the file. -/
elab "numbered_proofs% " n:ident : term <= type => do
  let .forallE _ nat (.forallE _ lt P _) _ := (← instantiateMVars type).consumeMData |
    throwError "the statement is not of the form ∀ i < N, P i"
  let some N := lt.getAppArgs.back?.bind (·.nat?) | throwError "no number in {lt}"
  if N = 0 then throwError "there are no numbers below 0"
  let P := .lam `i nat (P.lowerLooseBVars 1 1) .default
  let proof (i : Nat) : TermElabM Expr := do
    return mkConst (← resolveGlobalConstNoOverload (mkIdentFrom n (n.getId.appendAfter s!"{i}")))
  let h ← intervalProof P proof 0 N
  return .lam `i nat (mkApp2 h (.bvar 0) (mkApp (mkConst ``Nat.zero_le) (.bvar 0))) .default

end QED.FourLoop.GroupV.Path.Text

end
