/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpDefs
public import QED.ThreeLoopE.SetESplitDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The terms of f3j with one-loop blocks as terms of `ThmR.Data`

If a forest contains `A` or `D`, and also `P` or `C`, the first Symanzik polynomial of its term is
the product of `V = α₂ + α₅`, `W = α₁ + α₄`, `T = α₀ + α₃`. The labels of the numerators are then
monomials in `1 / V, 1 / W, 1 / T, α₅ / V, α₃ / T, α₄ / W`. `f3jO` contains these terms; the
numerators are the landed lists `jsBase`, `jsOs`, `jsPh`. A forest with `A` has two terms, since its
subtraction has two exponents.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert ThmR

/-- A numerator of f3j as a numerator of `ThmR.Data`. -/
def oNum (l : LinComb) : List (List ℤ × List (ℕ × ℕ)) :=
  l.map fun t => match t.1 with
    | [i, j, k, a, c, b] =>
      (t.2, [(0, i.toNat), (1, j.toNat), (2, k.toNat), (3, a.toNat), (4, c.toNat), (5, b.toNat)])
    | _ => ([], [])

/-- A term with the exponents of `jsE a b`. -/
def oTerm (a b : Bool) (l : LinComb) : ThmR.Term :=
  ⟨0, [bif a then (4, 1) else (7, 9), bif b then (5, 2) else (8, 9), (6, 3)], oNum l⟩

/-- The terms of `C D`, `P A`, `A C`, `P A C`, `A C D`; those with `A` have two parts. -/
def f3jO : Data where
  P := [[([1, 1, 1], 1), ([1, 1, 0, 0, 0, 1], 1), ([1, 0, 1, 0, 1], 1), ([1, 0, 0, 0, 1, 1], 1),
      ([0, 1, 1, 1], 1), ([0, 1, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 1], 1), ([0, 0, 0, 1, 1, 1], 1)],
    [([0, 0, 1], 1), ([0, 0, 0, 0, 0, 1], 1)], [([0, 1], 1), ([0, 0, 0, 0, 1], 1)],
    [([1], 1), ([0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 2], 1)], [([0, 0, 0, 0, 2], 1)],
    [([0, 0, 0, 2], 1)], [([0, 0, 1], 1)], [([0, 1], 1)], [([], 1)]]
  atoms := [([([], 1)], 1), ([([], 1)], 2), ([([], 1)], 3), ([([0, 0, 0, 0, 0, 1], 1)], 1),
    ([([0, 0, 0, 1], 1)], 3), ([([0, 0, 0, 0, 1], 1)], 2)]
  nu := [1, 1, 1, 3, 3, 2]
  terms := [oTerm true true (jsBase .CD), oTerm true false (jsOs .PA), oTerm false false (jsPh .PA),
    oTerm true true (jsOs .AC), oTerm false true (jsPh .AC), oTerm true false (jsOs .PAC),
    oTerm false false (jsPh .PAC), oTerm true true (jsOs .ACD), oTerm false true (jsPh .ACD)]

/-- The labels have six entries, and none is negative. -/
def oOk (l : LinComb) : Bool := l.all fun t => match t.1 with
  | [i, j, k, a, c, b] => decide (0 ≤ i) && decide (0 ≤ j) && decide (0 ≤ k) && decide (0 ≤ a) &&
      decide (0 ≤ c) && decide (0 ≤ b)
  | _ => false

variable {α : Fin 6 → ℝ}

theorem evC_eq (d : ℂ) (c : List ℤ) : evC c d = Poly.eval d c := by
  induction c with
  | nil => rfl
  | cons a c ih => rw [evC, ih]; rfl

theorem oNum_eval (d : ℂ) : ∀ l : LinComb, oOk l = true →
    ((oNum l).map fun m => evC m.1 d * f3jO.evA m.2 (ext α)).sum = jpEv d 0 0 α l
  | [], _ => rfl
  | t :: l, h => by
    simp only [oOk, List.all_cons, Bool.and_eq_true] at h
    have ih := oNum_eval d l h.2
    rw [jpEv, LinComb.eval_cons, ← jpEv, ← ih, oNum, List.map_cons, List.map_cons, List.sum_cons]
    refine congrArg (· + _) ?_
    obtain ⟨m, c⟩ := t
    match m, h.1 with
    | [i, j, k, a, e, b], h1 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, ha⟩, he⟩, hb⟩ := h1
      lift i to ℕ using hi
      lift j to ℕ using hj
      lift k to ℕ using hk
      lift a to ℕ using ha
      lift e to ℕ using he
      lift b to ℕ using hb
      rw [evC_eq]
      refine congrArg (Poly.eval d c * ·) ?_
      simp [Data.evA, Data.at, Data.p, f3jO, ev, evM, ext, jpJ, jdMon, jdW, jdT, jdC, jdB, jV]
      ring

/-- **One term with one-loop blocks.** -/
theorem oTerm_letter (d : ℂ) (a b : Bool) {l : LinComb} (hl : oOk l = true) :
    f3jO.letter (oTerm a b l) d α = (∏ i, (α i : ℂ) ^ (jNu i - 1)) *
      (((α 2 + α 5) * (α 1 + α 4) * (α 0 + α 3) : ℝ) : ℂ) ^ (-d / 2) *
        ((Real.exp (-jsE a b 0 0 α) : ℂ) * jpEv d 0 0 α l) := by
  have hn : (∏ i : Fin 6, (α i : ℂ) ^ (f3jO.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (jNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3jO.p 0) (ext α) =
      (((α 2 + α 5) * (α 1 + α 4) * (α 0 + α 3) : ℝ) : ℂ) := by
    simp [f3jO, Data.p, ev, evM, ext]; ring
  have hE : Complex.exp (-(((oTerm a b l).ex.map fun e =>
      ev (f3jO.p e.1) (ext α) / ev (f3jO.p e.2) (ext α)).sum)) = Real.exp (-jsE a b 0 0 α) := by
    rw [Complex.ofReal_exp]
    congr 1
    cases a <;> cases b <;>
      simp [oTerm, f3jO, Data.p, ev, evM, ext, jsE, jV, jdB, jdW, jdC, jdT] <;> ring
  rw [Data.letter, hn, Data.tval, hE, show (oTerm a b l).u = 0 from rfl, hU,
    show (oTerm a b l).num = oNum l from rfl, oNum_eval d l hl]
  ring

end QED.ThreeLoopE.SetEF3j
