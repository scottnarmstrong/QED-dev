/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEOpen

/-!
# The values of the letters

`letterW` is the explicit choice of the values. The four letters that are not evaluated yet (the
terms 2 and 4 of f3h, `P` and `A` of f3j) stand as their electron integrals (`rawVal`), and for them
only the convergence is left (`letterEq_raw`); every other letter stands with its value.

* `letterIds_letterW`: the hypotheses of the deduction, from the convergence of these four letters
  and the algebraic statement.
-/

public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- The value of a letter as its electron integral. -/
@[expose] noncomputable def rawVal {q : ℕ} (T : ℂ → (Fin (3 + q) → ℝ) → ℂ) : List LVal :=
  [.raw fun d a => SetECrossDom.eInt (T d) a]

/-- The electron integral of the letter `T` converges. -/
@[expose] def LetterConv {q : ℕ} (T : ℂ → (Fin (3 + q) → ℝ) → ℂ) : Prop :=
  PhAll fun d a => IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q))

/-- For a letter that stands as its integral only the convergence is left. -/
theorem letterEq_raw {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} (h : LetterConv T) :
    LetterEq T (rawVal T) := by
  refine ⟨h, h.mono fun d a _ _ => ?_⟩
  have e : lsum (rawVal T) d = SetECrossDom.eInt (T d) := by
    funext x
    simp [lsum, rawVal, LVal.val]
  rw [e]

/-- The term `k` of f3h as its integral. -/
@[expose] noncomputable def rawH (k : ℕ) : List LVal :=
  rawVal (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data k)

/-- The letter `S` of f3j as its integral, for a set `S` with one element. -/
@[expose] noncomputable def rawJ (S : SetEF3j.JForest) : List LVal :=
  rawVal (q := 3) fun d α => -SetEF3j.jsTerm S d α

/-- **The values of the letters.** -/
@[expose] noncomputable def letterW : LetterVals := openW (rawH 2) (rawH 4) (rawJ .P) (rawJ .A)

/-- **All hypotheses for `letterW`**, from the convergence of the four letters that stand as
integrals and the algebraic statement. -/
theorem letterIds_letterW
    (h : ∀ k ∈ ([2, 4] : List ℕ),
      LetterConv (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data k))
    (hj : ∀ S ∈ ([.P, .A] : List SetEF3j.JForest),
      LetterConv (q := 3) fun d α => -SetEF3j.jsTerm S d α)
    (hAlg : LetterAlg ctDens letterW) : LetterIds ctDens termB termG letterW :=
  letterIds_of_open (letterEq_raw (h 2 (by simp))) (letterEq_raw (h 4 (by simp)))
    (letterEq_raw (hj .P (by simp))) (letterEq_raw (hj .A (by simp))) hAlg

end QED.ChainProof.SetECrossMaj
