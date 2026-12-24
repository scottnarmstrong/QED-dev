/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMass
public import QED.ChainProof.SetELetF3bBE
public import QED.ThreeLoopE.SetEF3iCCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The letter `C` of f3i

The term `6` of the data of f3i (four times the density): the soft photon `0` with the line `3`,
and the crossed two-loop block of the photons `1, 2` with the lines `4, 5, 6` on the mass shell.

* `letter_C`: its value is `16 (d - 1) (d - 2) eikFix` times the value `massTwo mom valueP` of the
  bare term of the two-loop function `a₂`.
* `bare_a2a`: that value is the electron integral of the term `0` of the data of `a₂` in the
  family f2a.
-/

@[expose] public section

open MeasureTheory
open QED.DimReg.DilVal QED.ThreeLoopE J2aFix Engine OneBlock OneLetter

namespace QED.ChainProof.SetECrossMaj.F3i

open SetEF3i.LetC

/-- The atoms of the data in the symbols: `1 / V`, `x₃ / V`, and `R₀₀, R₁₁, S₁, S₀, R₀₁`. -/
def cR : List (ℕ × CPoly) :=
  [(21, CPoly.var 8), (22, [([0, 0, 0, 0, 1, 0, 0, 0, 1], 1)]), (25, CPoly.var 9),
    (27, CPoly.var 10), (37, CPoly.var 11), (36, CPoly.var 12), (26, CPoly.smul (-1) (CPoly.var 13))]

theorem c_check : (massSplit ⟨0, [3], true⟩ 1 2 4 mom [4, 5, 6] [[0], [1]] cR F3b.beE dataP).check
    SetEF3i.R.data (SetEF3i.R.data.terms.getD 6 ⟨0, [], []⟩) = true := by decide +kernel

/-- **Control**: with one changed coefficient the check fails. -/
theorem c_control : (massSplit ⟨0, [3], true⟩ 1 2 4 mom [4, 5, 6] [[0], [1]] cR
    (([], 1) :: F3b.beE) dataP).check
    SetEF3i.R.data (SetEF3i.R.data.terms.getD 6 ⟨0, [], []⟩) = false := by decide +kernel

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

/-- **The letter `C` of f3i.** -/
theorem letter_C : LetterEq (q := 4) (dataLetter (1 / 2 : ℝ) SetEF3i.R.data 6)
    [.two (fun d => 16 * (d - 1) * (d - 2)) (cx eikFix) (massTwo mom valueP)] :=
  letterEq_mass 1 (m := true) (ks := [3]) c_check (by decide +kernel) (by decide) rfl (by decide)
    (by decide) mom_pos (fun d a b h4 ha hb => massVal_dataP h4 ha hb) fun d b h4 hb => by
      have h := mass_one h4 hb F3b.be_E (by simp [CPoly.eval, Mono.eval])
      rw [show [3].length = 1 from rfl, h]
      simp [CPoly.eval, Mono.eval, massVals]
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
      massTwo mom valueP d (a 0) (a 1) :=
  letter_mass (q := mom) (ls := [2, 3, 4]) (reps := aR) (by decide +kernel) rfl (by decide)
    (by decide) mom_pos hd ha

end QED.ChainProof.SetECrossMaj.F3i
