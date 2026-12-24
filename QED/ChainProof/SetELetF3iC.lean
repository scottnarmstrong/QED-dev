/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3iCSplit
public import QED.ChainProof.SetELetterMassVal
public import QED.ChainProof.SetELetF3ad
public import QED.ThreeLoopE.SetECrossLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The letter `C` of f3i

The term `6` of the data of f3i (four times the density): the soft photon `0` with the line `3`,
and the crossed two-loop block of the photons `1, 2` with the lines `4, 5, 6` on the mass shell.

* `bare_a2a`: the block with the numerator `valueP` is the electron integral of the term `0` of the
  data of `a₂` in the family f2a, so its value is `8 crossFix`.
* `letter_C`: the value of the letter is `128 (d - 1) (d - 2) eikFix crossFix`.
-/

@[expose] public section

open MeasureTheory
open QED.DimReg.DilVal QED.ThreeLoopE J2aFix Engine OneBlock OneLetter
open GaussLetter (crossFix)

namespace QED.ChainProof.SetECrossMaj.F3i

open SetEF3i.LetC

theorem cE_red : combOk (massTab 1) massBasis₁ [[([], -2)]] cE [([], 1)]
    [(0, [([0, 0, 0, 1], 1)])] [] = true := by decide +kernel

theorem cE_val {d b : ℝ} (h4 : 4 < d) (hb : 0 < b) : oneVal true 1 d b cE = -2 * eikFix d b := by
  rw [mass_one h4 hb cE_red (by simp [CPoly.eval, Mono.eval])]
  simp [CPoly.eval, Mono.eval, massVals]

theorem mom_pos : ∀ k ∈ mom, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2 := by decide

/-- The two-loop factor of the letter. -/
theorem massVal_dataP {d a b : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal mom dataP d a b = -16 * (d - 1) * (d - 2) * massVal mom valueP d a b := by
  have h := massVal_cert (d := d) cert_check mom_pos (by linarith) ha hb (fun _ => 1)
    (mem_orth.2 fun _ => one_pos) (by simp [cert, CPoly.eval, Mono.eval])
  refine h.trans ?_
  have e : mtAtom mom a b (d / 2) 10 (fun _ => 1) = d / 2 := rfl
  change _ = _ * massVal mom cert.value d a b
  congr 1
  simp only [cert, CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil, zero_add,
    Nat.reduceAdd, e]
  push_cast
  ring

/-- The atoms of the data of `a₂` in the symbols of the block. -/
def aR : List (ℕ × CPoly) :=
  [(4, CPoly.var 6), (2, CPoly.var 7), (1, CPoly.var 8), (0, CPoly.var 9),
    (3, CPoly.smul (-1) (CPoly.var 10))]

/-- **The bare term of `a₂` in the family f2a** has the value of the letter. -/
theorem bare_a2a {d : ℝ} (hd : 0 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.A2a.data.letter (ThmR.A2a.data.tm 0) d
      (Fin.append a y)) (orth _) ∧
    ∫ y in orth (Fin 3), ThmR.A2a.data.letter (ThmR.A2a.data.tm 0) d (Fin.append a y) =
      (massVal mom valueP d (a 0) (a 1) : ℝ) :=
  letter_mass (q := mom) (ls := [2, 3, 4]) (reps := aR) (by decide +kernel) rfl (by decide)
    (by decide) mom_pos hd ha

/-- The block with the numerator `valueP` in the notation of the letters of f3a. -/
theorem massVal_valueP {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal mom valueP d a b = 8 * crossFix d a b := by
  have hp : ∀ i : Fin 2, 0 < ![a, b] i := by
    intro i; fin_cases i <;> simpa
  have h := (bare_a2a hd hp).2.symm.trans (GaussLetter.crossFix_eq hd.le hp).2
  exact Complex.ofReal_injective h

/-- **The letter `C` of f3i.** -/
theorem letter_C : LetterEq (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data 6)
    [.two (fun d => 128 * (d - 1) * (d - 2)) (cx eikFix) (cx₂ crossFix)] := by
  have h := letterEq_mass₁ (w := 1 / 2) (r := 6) (n := 4) 1 (m := true) (l₁ := [3])
    (l₂ := [4, 5, 6]) (q := mom) (P := cE) (G := dataP) c_check (by decide +kernel) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (c := fun _ => -1) (f := eikFix)
    fun d b h4 hb => by
      rw [show [3].length = 1 from rfl, cE_val h4 hb]
      simp [damp]
  have hw : (fun _ : ℂ => ((1 / 2 : ℝ) : ℂ)) = fun _ => 1 / 2 := by funext; push_cast; ring
  rw [hw] at h
  exact h.congr_val fun d a h4 ha => by
    simp only [lsum, LVal.val, List.map_cons, List.map_nil, List.sum_singleton, massC, cx₂,
      Complex.ofReal_re, massVal_dataP h4 (ha 1) (ha 2),
      massVal_valueP (by linarith : 0 < d) (ha 1) (ha 2)]
    push_cast
    ring

end QED.ChainProof.SetECrossMaj.F3i
