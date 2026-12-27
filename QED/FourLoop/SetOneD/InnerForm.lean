/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerWords

/-!
# The common form of the subtraction terms

A subtraction term of a table is a finite sum of weights, functions of the photon parameters and of
the lines of the inner loops, times one loop in the remaining lines with several tables of products
of scalar products. `loopPart` is this loop, for the rows of a word `l` and any table `T`:

* the word itself, `T = massTable l`;
* the word without its mass insertion, in the lines of `l`: `T = foldTable j l'`, in which the two
  lines next to the insertion are one line;
* the derivative of `loopPart` in the parameter of a line: again a `loopPart`, for `cutTable`.
-/

@[expose] public section

open MeasureTheory QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {n m : ℕ}

/-- Coefficients and products of scalar products of lines. -/
abbrev Pairs : Type := List (ℤ × List (Fin 9 × Fin 9))

/-- The coefficients in the squared external momentum for the rows of the word `l` and the products
in `T`, without the exponential of the line parameters. -/
def pairsCoeff (l : List (Letter n)) (T : Pairs) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) : ℝ :=
  let β := massParam t α
  (gU (massRow l) β)⁻¹ ^ 2 * (T.map fun r =>
    (r.1 : ℝ) * pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) r.2 k).sum

/-- The loop with the rows of the word `l` and the products in `T`, without its terms of order zero
and one in the squared external momentum `s`. -/
def loopPart (l : List (Letter n)) (T : Pairs) (t : Fin n → ℝ) (s : ℝ) (α : Fin m → ℝ) : ℝ :=
  Real.exp (-∑ i, α i) * expRest (massRate l t α) (pairsCoeff l T t α) s

/-- Minus the table with the factor `v ^ 2 + 1` for the momentum `v` of the line `j`. This is the
table of the derivative of `loopPart` in the parameter of the line `j`. -/
def cutTable (j : Fin 9) (T : Pairs) : Pairs :=
  T.flatMap fun r => [(-r.1, r.2), (-r.1, r.2 ++ [(j, j)])]

/-- The lines of a word without insertion in the lines of the word with an insertion behind the
line `j`: the line `j + 1` is left out. -/
def skipLine (j i : Fin 9) : Fin 9 := if i ≤ j then i else i + 1

/-- The products in `T` in the lines of the word with an insertion behind the line `j`. -/
def foldTable (j : Fin 9) (T : Pairs) : Pairs :=
  T.map fun r => (r.1, r.2.map fun p => (skipLine j p.1, skipLine j p.2))

theorem massCoeff_pairs (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) :
    massCoeff l t α k = Real.exp (-∑ i, α i) * pairsCoeff l (massTable l) t α k := by
  simp only [massCoeff, pairsCoeff, massSum]
  ring

theorem plainCoeff_pairs (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) :
    plainCoeff l t α k = Real.exp (-∑ i, α i) * pairsCoeff l (plainTable l) t α k := by
  simp only [plainCoeff, pairsCoeff]
  ring

theorem expRest_mul (A r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) :
    expRest r (fun k => A * q k) z = A * expRest r q z := by
  simp only [expRest]
  ring

theorem mass_loopPart (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) (α : Fin m → ℝ) :
    expRest (massRate l t α) (massCoeff l t α) s = loopPart l (massTable l) t s α := by
  rw [show massCoeff l t α = fun k => _ from funext (massCoeff_pairs l t α), expRest_mul, loopPart]

theorem plain_loopPart (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) (α : Fin m → ℝ) :
    expRest (massRate l t α) (plainCoeff l t α) s = loopPart l (plainTable l) t s α := by
  rw [show plainCoeff l t α = fun k => _ from funext (plainCoeff_pairs l t α), expRest_mul,
    loopPart]

/-! ### Weights of an inner loop with one photon -/

/-- The weight of a vertex: `t` is the photon parameter, `x` the sum of the two inner lines. -/
def vertexWeight (t x : ℝ) : ℝ := 2 / (t + x) ^ 3

/-- The part of the weight of a self-energy with the inner line `x` that is a derivative of the
remaining loop. -/
def waveWeight (t x : ℝ) : ℝ := 2 * t / (t + x) ^ 3

/-- The weight of a self-energy with the inner line `x` in front of the mass insertion. -/
def markWeight (t x : ℝ) : ℝ := -4 / (t + x) ^ 2 + waveWeight t x

end

end QED.FourLoop.QuenchedLoop.Electron
end
