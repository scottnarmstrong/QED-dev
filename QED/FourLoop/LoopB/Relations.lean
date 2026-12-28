/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Exchange
public import QED.FourLoop.LoopB.Families
import Mathlib.Tactic.FinCases

/-!
# The relations between the values of the eight families

For each of the eight families of `QED.FourLoop.LoopB.Families` a table (`scal`) writes twice each
product of two momenta as an integer combination of the fourteen forms and of the square of the
external momentum. The tables are checked in the kernel. They give for irrational `d > 0` and each
`t > 0`, where `t` is the square of the mass in the closed loop:

* `ibp`, `relation`: **all relations of integration by parts**, for each label `n` with powers of
  the numerators at most `0`, each loop momentum `i < 4` and each momentum `j ≤ 4`, where `4` is
  the external momentum;
* `hasDerivAt_val`, `hasDerivAt_mass`: **the derivative** of each value in `t` and in the mass;
* `relation_pack`, `slope_pack`, `zero_pack`: the relations, the derivative and the labels with the
  value `0` for labels packed into one number, with fourteen digits of 4 bits (the power plus `6`)
  and above them the number of the family;
* `move_pack`, `move_collect`: **the relations between equivalent sectors**, for each change of the
  momenta with `Prob.ChgOk`, which is the check `Prob.chOk`. A symmetry is a change from a family
  to itself;
* `move_pack_one`: the same at `t = 1`, where there are more changes.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopB.Families

/-! ### The tables -/

/-- The table of the family 0. -/
def scal0 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -4, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -2, 0, 0, -1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 1. -/
def scal1 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -4, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -2, 0, 0, -1],
  [0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 1, -2, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 2. -/
def scal2 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -4, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 1, 0, 1, -1, 1, -1, -2, 0, -2, -1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 3. -/
def scal3 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 2, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 4. -/
def scal4 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 5. -/
def scal5 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 6. -/
def scal6 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family 7. -/
def scal7 : Scal := ⟨2, [
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 0, -2, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]⟩

/-- The table of the family `k`. -/
def scal (k : Fin 8) : Scal :=
  match k with
  | 0 => scal0
  | 1 => scal1
  | 2 => scal2
  | 3 => scal3
  | 4 => scal4
  | 5 => scal5
  | 6 => scal6
  | 7 => scal7

theorem scalOk0 : prob.scalOk 0 scal0 = true := by decide +kernel

theorem scalOk1 : prob.scalOk 1 scal1 = true := by decide +kernel

theorem scalOk2 : prob.scalOk 2 scal2 = true := by decide +kernel

theorem scalOk3 : prob.scalOk 3 scal3 = true := by decide +kernel

theorem scalOk4 : prob.scalOk 4 scal4 = true := by decide +kernel

theorem scalOk5 : prob.scalOk 5 scal5 = true := by decide +kernel

theorem scalOk6 : prob.scalOk 6 scal6 = true := by decide +kernel

theorem scalOk7 : prob.scalOk 7 scal7 = true := by decide +kernel

theorem scalOk : ∀ k : Fin 8, prob.scalOk k (scal k) = true
  | 0 => scalOk0
  | 1 => scalOk1
  | 2 => scalOk2
  | 3 => scalOk3
  | 4 => scalOk4
  | 5 => scalOk5
  | 6 => scalOk6
  | 7 => scalOk7

/-! ### The relations -/

variable {d t : ℝ}

/-- **Integration by parts** in the family `k`: the momentum `j` is added to the loop momentum `i`.
The integers `relA`, `relM`, `relT` are computed from the table. -/
theorem ibp (hd : Irr d) (ht : 0 < t) (k : Fin 8) {i j : ℕ} (hi : i < 4) (hj : j ≤ 4)
    {n : Fin (prob.sec k).K → ℤ} (hn : Off (prob.sec k).lines n) :
    (if i = j then ((scal k).D : ℂ) * d else 0) * prob.val d t k n =
      ∑ v : Fin (prob.sec k).K, (n v : ℂ) *
        (∑ c : Fin (prob.sec k).K, (prob.relA k (scal k) i j v c : ℂ) *
            prob.val d t k (n + Pi.single v 1 - Pi.single c 1) +
          ((prob.relM k (scal k) i j v : ℂ) + prob.relT k (scal k) i j v * t) *
            prob.val d t k (n + Pi.single v 1)) :=
  Prob.ibp (scalOk k) (valued hd ht k) hi hj hn

/-- **The relations as lists of terms**, with coefficients that are affine in the powers and in
`1`, `d - 4`, `t`. -/
theorem relation (hd : Irr d) (ht : 0 < t) (k : Fin 8) (o : ℕ) {i j : ℕ} (hi : i < 4) (hj : j ≤ 4)
    {n : Fin (prob.sec k).K → ℤ} (hn : Off (prob.sec k).lines n) :
    termSum (prob.relTerms k (scal k) o i j) (prob.val d t k) ((d : ℂ) - 4) t n = 0 :=
  Prob.relTerms_sum (scalOk k) (valued hd ht k) o hi hj hn

/-- **The derivative of a value** in the square `t` of the mass in the closed loop. -/
theorem hasDerivAt_val (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (k : Fin 8) (o : ℕ)
    {n : Fin (prob.sec k).K → ℤ} (hn : Off (prob.sec k).lines n) :
    HasDerivAt (fun t => prob.val d t k n)
      (termSum (prob.slopeTerms k o) (prob.val d t k) ((d : ℂ) - 4) t n) t :=
  Prob.slopeTerms_sum (shell k) hd h0 ht o hn

/-- **The derivative of a value in the mass** `M` in the closed loop. -/
theorem hasDerivAt_mass (hd : Irr d) (h0 : 0 < d) {M : ℝ} (hM : 0 < M) (k : Fin 8) (o : ℕ)
    {n : Fin (prob.sec k).K → ℤ} (hn : Off (prob.sec k).lines n) :
    HasDerivAt (fun M : ℝ => prob.val d (M ^ 2) k n) ((2 * M : ℝ) * termSum (prob.slopeTerms k o)
      (prob.val d (M ^ 2) k) ((d : ℂ) - 4) (M ^ 2 : ℝ) n) M := by
  have h1 := hasDerivAt_val hd h0 (pow_pos hM 2) k o hn
  have h2 : HasDerivAt (fun M : ℝ => M ^ 2) (2 * M) M := by simpa using hasDerivAt_pow 2 M
  exact (HasDerivAt.scomp (g₁ := fun t => prob.val d t k n) (h := fun M : ℝ => M ^ 2) M h1
    h2).congr_deriv Complex.real_smul

/-! ### Packed labels -/

theorem card_eq (k : Fin 8) : (prob.sec k).K = 14 := by fin_cases k <;> rfl

/-- **The relations for packed labels.** -/
theorem relation_pack (hd : Irr d) (ht : 0 < t) (k : Fin 8) (o : ℕ) {i j : ℕ} (hi : i < 4)
    (hj : j ≤ 4) {κ : ℕ} (hκ : prob.Seed 14 k κ) :
    ((prob.relTerms k (scal k) o i j).map fun u => u.coeff ((d : ℂ) - 4) t 0 (idx 14 κ) *
      prob.packVal 14 d t (κ + shNum 14 u.sh - 16 ^ 14)).sum = 0 :=
  Prob.relTerms_pack (scalOk k) (valued hd ht k) (card_eq k) hκ o hi hj

/-- **The derivative for packed labels.** -/
theorem slope_pack (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (k : Fin 8) (o : ℕ) {κ : ℕ}
    (hκ : prob.Seed 14 k κ) : HasDerivAt (fun t => prob.packVal 14 d t κ)
      ((prob.slopeTerms k o).map fun u => u.coeff ((d : ℂ) - 4) t 0 (idx 14 κ) *
        prob.packVal 14 d t (κ + shNum 14 u.sh - 16 ^ 14)).sum t :=
  Prob.slopeTerms_pack (shell k) hd h0 ht (card_eq k) hκ o

/-- **The packed labels with the value `0`**: the number with all digits raised by one has no bit
in common with the mask of the lines outside a zero sector. -/
theorem zero_pack (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (k : Fin 8) {z : ℕ × ℕ} (hz : z ∈ zeros k)
    {κ : ℕ} (hk : κ / 16 ^ 14 = k) (hκ : ∀ a < 14, dgt κ a ≤ 14)
    (hn : ∀ a < 14, (prob.sec k).N ≤ a → dgt κ a ≤ 6)
    (hm : Nat.land (κ + upNum 14) (outMask (prob.sec k).N z.1) = 0) :
    prob.packVal 14 d t κ = 0 := by
  have hK := card_eq k
  rw [Prob.packVal_eq hK hk]
  refine val_zero hd h0 ht k hz (fun b hb => ?_) fun i hi => ?_
  · rw [mem_range_lines, not_lt] at hb
    have := hn b (b.2.trans_eq hK) hb
    simp only [idx]
    omega
  · have h1 : (prob.sec k).N ≤ 14 := (Nat.le_add_right _ _).trans_eq hK
    have := zero_mask hκ hm (i.2.trans_le h1) (testBit_outMask i.2 hi)
    change ((dgt κ i : ℕ) : ℤ) - 6 ≤ 0
    omega

/-! ### Moves between sectors -/

section Move

variable {m : Chg} {k k' : Fin 8} {κ : ℕ}

/-- **The value of a label by values of labels in an equivalent sector**: `m` is a change of the
momenta from lines of the family `k` to lines of the family `k'`. The variables that are not in the
list of lines have powers at most `0`, with the sum `-r` and `r ≤ 6`, and the digits of the lines
are at least `r`. The list `expn m.fs (m.num 14 κ)` does not depend on the powers of the lines. -/
theorem move_pack (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (hk : m.k = k) (hk' : m.k' = k')
    (h : prob.ChgOk m)
    (hκ : κ / 16 ^ 14 = k)
    (hl : ∀ a < 14, a ∈ m.ls.map Prod.fst → digSum 14 (m.num 14 κ) ≤ dgt κ a)
    (hn : ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6) (hr : digSum 14 (m.num 14 κ) ≤ 6) :
    (m.D : ℂ) ^ digSum 14 (m.num 14 κ) * prob.packVal 14 d t κ =
      ((expn m.fs (m.num 14 κ)).map fun u => (u.2 : ℂ) * (t : ℂ) ^ (u.1 % 16) *
        prob.packVal 14 d t (m.base 14 κ - u.1 / 16)).sum :=
  Prob.move_pack h h0 ht.le (hk ▸ valued hd ht k) (hk' ▸ valued hd ht k')
    (hk ▸ card_eq k) (hk' ▸ card_eq k') (hκ.trans hk.symm) hl hn hr

/-- The relation `move_pack` with one element for each label. The numbers of `collect T` are the
values of these polynomials at `T` (`collect_eq`). -/
theorem move_collect (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (hk : m.k = k) (hk' : m.k' = k')
    (h : prob.ChgOk m)
    (hκ : κ / 16 ^ 14 = k)
    (hl : ∀ a < 14, a ∈ m.ls.map Prod.fst → digSum 14 (m.num 14 κ) ≤ dgt κ a)
    (hn : ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6) (hr : digSum 14 (m.num 14 κ) ≤ 6) :
    (m.D : ℂ) ^ digSum 14 (m.num 14 κ) * prob.packVal 14 d t κ =
      ((collectP (expn m.fs (m.num 14 κ))).map fun u =>
        (u.2.1.eval₂ (Nat.castRingHom ℂ) t - u.2.2.eval₂ (Nat.castRingHom ℂ) t) *
          prob.packVal 14 d t (m.base 14 κ - u.1)).sum :=
  Prob.move_collect h h0 ht.le (hk ▸ valued hd ht k) (hk' ▸ valued hd ht k')
    (hk ▸ card_eq k) (hk' ▸ card_eq k') (hκ.trans hk.symm) hl hn hr

/-- **The relation `move_pack` at `t = 1`**, for a change that is good with the constants
at `t = 1`. Such a change can send a line of the closed loop to an electron line. -/
theorem move_pack_one (hd : Irr d) (h0 : 0 < d) (hk : m.k = k) (hk' : m.k' = k')
    (h : prob.one.ChgOk m)
    (hκ : κ / 16 ^ 14 = k)
    (hl : ∀ a < 14, a ∈ m.ls.map Prod.fst → digSum 14 (m.num 14 κ) ≤ dgt κ a)
    (hn : ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6) (hr : digSum 14 (m.num 14 κ) ≤ 6) :
    (m.D : ℂ) ^ digSum 14 (m.num 14 κ) * prob.packVal 14 d 1 κ =
      ((expn m.fs (m.num 14 κ)).map fun u =>
        (u.2 : ℂ) * prob.packVal 14 d 1 (m.base 14 κ - u.1 / 16)).sum := by
  have h1 := Prob.move_pack (t := 1) h h0 zero_le_one
    (Prob.one_fine (hk ▸ valued hd one_pos k) 1) (Prob.one_fine (hk' ▸ valued hd one_pos k') 1)
    ((prob.one_K _).trans (hk ▸ card_eq k)) ((prob.one_K _).trans (hk' ▸ card_eq k'))
    (hκ.trans hk.symm) hl hn hr
  simpa only [Prob.one_packVal, Complex.ofReal_one, one_pow, mul_one] using h1

end Move

end QED.FourLoop.LoopB.Families
