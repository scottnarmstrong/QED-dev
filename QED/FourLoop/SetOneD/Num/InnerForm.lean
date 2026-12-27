/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerWeight

/-!
# The common form of the subtraction terms in the dimension `d`

This is `QED.FourLoop.SetOneD.InnerForm` with traces in `d` dimensions: the coefficients of the
products of scalar products are polynomials in `d`, the contraction of an index gives `d`, and the
determinant has the power `-d / 2`. `loopPart` is the loop of a word for any table of products, and
`TermForm` states that a term of a table is a sum of weights times such loops.
-/

@[expose] public section

open MeasureTheory QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.ThreeLoopE.SetEGauss QED.WickModel
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (chain circle linkMean massParam massRow massExt massRate
  expRest expCurve only nine allParams cov mean)

noncomputable section

variable {n m : ℕ} (d : ℝ)

/-! ### Gaussian means in the dimension `d` -/

section Means

variable (c : Fin 9 → Fin 9 → ℝ) (μ : Fin 9 → ℝ)

/-- The connected part of the mean of two scalar products without the external momentum. -/
def linkFree (p q : Fin 9 × Fin 9) : ℝ := d * (c p.1 q.1 * c p.2 q.2 + c p.1 q.2 * c p.2 q.1)

/-- The coefficients of the mean of a product of at most three scalar products as a polynomial in
the squared external momentum, for lines with covariances `c` and means `μ`. -/
def pairCoeff : List (Fin 9 × Fin 9) → Fin 4 → ℝ
  | [] => ![1, 0, 0, 0]
  | [p] => ![d * c p.1 p.2, μ p.1 * μ p.2, 0, 0]
  | [p, q] =>
      let a := d * c p.1 p.2
      let b := d * c q.1 q.2
      let a' := μ p.1 * μ p.2
      let b' := μ q.1 * μ q.2
      ![a * b + linkFree d c p q, a * b' + a' * b + linkMean c μ p q, a' * b', 0]
  | [p, q, s] =>
      let a := d * c p.1 p.2
      let b := d * c q.1 q.2
      let e := d * c s.1 s.2
      let a' := μ p.1 * μ p.2
      let b' := μ q.1 * μ q.2
      let e' := μ s.1 * μ s.2
      ![a * b * e + linkFree d c p q * e + linkFree d c p s * b + linkFree d c q s * a +
          d * circle c p q s,
        a * b * e' + a * b' * e + a' * b * e + (linkFree d c p q * e' + linkMean c μ p q * e) +
          (linkFree d c p s * b' + linkMean c μ p s * b) +
          (linkFree d c q s * a' + linkMean c μ q s * a) +
          (chain c μ p q s + chain c μ q p s + chain c μ p s q),
        a * b' * e' + a' * b * e' + a' * b' * e + linkMean c μ p q * e' + linkMean c μ p s * b' +
          linkMean c μ q s * a',
        a' * b' * e']
  | _ => 0

/-- At `d = 4` the coefficients are those of `ElectronZero`. -/
theorem pairCoeff_four (P : List (Fin 9 × Fin 9)) :
    pairCoeff 4 c μ P = Electron.pairCoeff c μ P := by
  match P with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => rfl

end Means

/-! ### Traces in the dimension `d` -/

/-- The value of a polynomial in `d`; the first coefficient is that of `1`. -/
def polyAt : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: c, d => a + d * polyAt c d

theorem evC_real (d : ℝ) : ∀ c : List ℤ, evC c d = (polyAt c d : ℂ)
  | [] => by simp [evC, polyAt]
  | a :: c => by
    rw [evC, evC_real d c, polyAt]
    push_cast
    rfl

/-- Coefficients, polynomials in `d`, and products of scalar products of lines. -/
abbrev Pairs : Type := List (List ℤ × List (Fin 9 × Fin 9))

/-- The coefficients of `matchingsBelow` in the traces of the words with at most one photon, as
polynomials in `d`. The code of a word is `massCode` of its letters. -/
def traceData : List (List ℕ × List (List ℤ)) := [
  ([0, 1, 1], [[0, 0, 1], [0, -2, 1], [-4, 4, -1], [0, -2, 1], [0, -2, 1], [0, 0, -1], [0, -2, 1],
    [4, -4, 1], [-4, 4, -1], [4, -4, 1]]),
  ([1, 0, 1], [[0, 2, -1], [-4, 4, -1], [4, -6, 1], [-4, 4, -1], [-4, 4, -1], [4, -6, 1], [-4, 4,
    -1], [-8, 6, -1], [16, -10, 1], [-8, 6, -1]]),
  ([1, 1, 0], [[0, 0, 1], [0, -2, 1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [-4, 4, -1], [0, -2, 1],
    [4, -4, 1], [-4, 4, -1], [4, -4, 1]]),
  ([0], [[0, 1], [-2, 1]]),
  ([3, 0, 1, 1], [[0, 0, 1], [0, 0, -1], [0, -2, 1], [-4, 4, -1], [0, -2, 1], [0, -2, 1], [-4, 4,
    -1], [0, -2, 1], [0, -2, 1], [0, 0, -1], [0, -2, 1], [0, 2, -1], [8, -6, 1], [-8, 6, -1], [0,
    0, 1], [0, 4, -1], [0, -4, 1], [0, 2, -1], [8, -6, 1], [-8, 6, -1], [4, -4, 1], [-4, 4, -1],
    [4, -4, 1], [4, -4, 1], [-4, 4, -1], [4, -4, 1]]),
  ([3, 1, 0, 1], [[0, 2, -1], [0, -2, 1], [-4, 4, -1], [4, -6, 1], [-4, 4, -1], [-4, 4, -1], [4,
    -6, 1], [-4, 4, -1], [-4, 4, -1], [4, -6, 1], [-4, 4, -1], [4, -4, 1], [-12, 8, -1], [12, -8,
    1], [-4, 6, -1], [12, -6, 1], [-12, 6, -1], [4, -4, 1], [-12, 8, -1], [12, -8, 1], [-8, 6,
    -1], [16, -10, 1], [-8, 6, -1], [-8, 6, -1], [16, -10, 1], [-8, 6, -1]]),
  ([3, 1, 1, 0], [[0, 0, 1], [0, 0, -1], [0, -2, 1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [0, 0,
    -1], [0, -2, 1], [0, -2, 1], [-4, 4, -1], [0, -2, 1], [0, 2, -1], [0, -2, 1], [0, 2, -1], [4,
    -4, 1], [-4, 4, -1], [4, -4, 1], [0, 2, -1], [0, -2, 1], [0, 2, -1], [4, -4, 1], [-4, 4, -1],
    [4, -4, 1], [4, -4, 1], [-4, 4, -1], [4, -4, 1]]),
  ([0, 3, 1, 1], [[0, 0, 1], [0, -2, 1], [0, -2, 1], [-4, 4, -1], [0, -2, 1], [0, 0, -1], [0, -2,
    1], [0, 0, -1], [0, -2, 1], [0, 0, -1], [0, -2, 1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [0,
    2, -1], [0, -2, 1], [0, 2, -1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [4, -4, 1], [-4, 4, -1],
    [4, -4, 1], [0, 2, -1], [0, -2, 1], [0, 2, -1]]),
  ([0, 1, 3, 1], [[0, 0, 1], [0, -2, 1], [-4, 4, -1], [-4, 4, -1], [0, -2, 1], [0, -2, 1], [0, -2,
    1], [0, 0, -1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [0, 2, -1], [8, -6, 1], [-8, 6, -1], [4,
    -4, 1], [-4, 4, -1], [4, -4, 1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [-8, 6, -1], [8, -6, 1],
    [0, 2, -1], [0, -4, 1], [0, 4, -1], [0, 0, 1]]),
  ([0, 1, 1, 3], [[0, 0, 1], [0, -2, 1], [-4, 4, -1], [0, -2, 1], [0, -2, 1], [0, -2, 1], [0, 0,
    -1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [0, 0, -1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [4,
    -4, 1], [-4, 4, -1], [4, -4, 1], [0, 2, -1], [0, -2, 1], [0, 2, -1], [4, -4, 1], [-4, 4, -1],
    [4, -4, 1], [0, 2, -1], [0, -2, 1], [0, 2, -1]]),
  ([1, 3, 0, 1], [[0, 2, -1], [-4, 4, -1], [-4, 4, -1], [4, -6, 1], [-4, 4, -1], [0, -2, 1], [-4,
    4, -1], [4, -6, 1], [-4, 4, -1], [4, -6, 1], [-4, 4, -1], [-12, 6, -1], [12, -6, 1], [-4, 6,
    -1], [12, -8, 1], [-12, 8, -1], [4, -4, 1], [-8, 6, -1], [16, -10, 1], [-8, 6, -1], [-8, 6,
    -1], [16, -10, 1], [-8, 6, -1], [4, -4, 1], [-12, 8, -1], [12, -8, 1]]),
  ([1, 3, 1, 0], [[0, 0, 1], [0, -2, 1], [0, -2, 1], [0, 0, -1], [0, -2, 1], [0, 0, -1], [0, -2,
    1], [-4, 4, -1], [0, -2, 1], [-4, 4, -1], [0, -2, 1], [0, -4, 1], [0, 4, -1], [0, 0, 1], [-8,
    6, -1], [8, -6, 1], [0, 2, -1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [4, -4, 1], [-4, 4, -1],
    [4, -4, 1], [0, 2, -1], [8, -6, 1], [-8, 6, -1]]),
  ([1, 0, 3, 1], [[0, 2, -1], [-4, 4, -1], [4, -6, 1], [4, -6, 1], [-4, 4, -1], [-4, 4, -1], [-4,
    4, -1], [4, -6, 1], [0, -2, 1], [-4, 4, -1], [-4, 4, -1], [4, -4, 1], [-12, 8, -1], [12, -8,
    1], [-8, 6, -1], [16, -10, 1], [-8, 6, -1], [-8, 6, -1], [16, -10, 1], [-8, 6, -1], [12, -8,
    1], [-12, 8, -1], [4, -4, 1], [-12, 6, -1], [12, -6, 1], [-4, 6, -1]]),
  ([1, 0, 1, 3], [[0, 2, -1], [-4, 4, -1], [4, -6, 1], [-4, 4, -1], [-4, 4, -1], [-4, 4, -1], [4,
    -6, 1], [4, -6, 1], [-4, 4, -1], [-4, 4, -1], [0, -2, 1], [-8, 6, -1], [16, -10, 1], [-8, 6,
    -1], [-8, 6, -1], [16, -10, 1], [-8, 6, -1], [4, -4, 1], [-12, 8, -1], [12, -8, 1], [-4, 6,
    -1], [12, -6, 1], [-12, 6, -1], [4, -4, 1], [-12, 8, -1], [12, -8, 1]]),
  ([1, 1, 3, 0], [[0, 0, 1], [0, -2, 1], [0, 0, -1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [0, -2,
    1], [-4, 4, -1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [0, 2, -1], [0, -2, 1], [0, 2, -1], [4,
    -4, 1], [-4, 4, -1], [4, -4, 1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [0, 2, -1], [0, -2, 1],
    [0, 2, -1], [4, -4, 1], [-4, 4, -1], [4, -4, 1]]),
  ([1, 1, 0, 3], [[0, 0, 1], [0, -2, 1], [0, 0, -1], [0, -2, 1], [0, -2, 1], [0, -2, 1], [-4, 4,
    -1], [-4, 4, -1], [0, -2, 1], [0, -2, 1], [0, 0, -1], [4, -4, 1], [-4, 4, -1], [4, -4, 1], [4,
    -4, 1], [-4, 4, -1], [4, -4, 1], [0, 2, -1], [8, -6, 1], [-8, 6, -1], [0, 0, 1], [0, 4, -1],
    [0, -4, 1], [0, 2, -1], [8, -6, 1], [-8, 6, -1]]),
  ([3, 0], [[0, 1], [0, -1], [-2, 1], [-2, 1]]),
  ([0, 3], [[0, 1], [-2, 1], [-2, 1], [0, -1]]),
  ([3, 3, 0], [[0, 1], [0, -1], [0, -1], [-2, 1], [0, -1], [-2, 1], [-2, 1], [2, -1], [-2, 1], [2,
    -1]]),
  ([3, 0, 3], [[0, 1], [0, -1], [-2, 1], [-2, 1], [-2, 1], [-2, 1], [0, -1], [0, 1], [4, -1], [-4,
    1]]),
  ([0, 3, 3], [[0, 1], [-2, 1], [-2, 1], [-2, 1], [0, -1], [0, -1], [0, -1], [2, -1], [-2, 1], [2,
    -1]])]

/-- The coefficients and the products in the trace of the word `l`. -/
def traceTable (l : List (Letter n)) : Pairs :=
  ((traceData.lookup (l.map massCode)).getD []).zip (matchingsBelow (l.length + 1))

/-- Minus the table with the factor `v ^ 2 + 1` for the momentum `v` of the line `j`. This is the
table of the derivative of `loopPart` in the parameter of the line `j`. -/
def cutTable (j : Fin 9) (T : Pairs) : Pairs :=
  T.flatMap fun r => [(r.1.map (- ·), r.2), (r.1.map (- ·), r.2 ++ [(j, j)])]

/-! ### Loops -/

/-- The coefficients in the squared external momentum for the rows of the word `l` and the products
in `T`, without the exponential of the line parameters. -/
def pairsCoeff (l : List (Letter n)) (T : Pairs) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) : ℝ :=
  let β := massParam t α
  gU (massRow l) β ^ (-d / 2) * (T.map fun r =>
    polyAt r.1 d * pairCoeff d (cov (massRow l) β) (mean (massRow l) (massExt l) β) r.2 k).sum

/-- The loop with the rows of the word `l` and the products in `T`, without its terms of order zero
and one in the squared external momentum `s`. -/
def loopPart (l : List (Letter n)) (T : Pairs) (t : Fin n → ℝ) (s : ℝ) (α : Fin m → ℝ) : ℝ :=
  Real.exp (-∑ i, α i) * expRest (massRate l t α) (pairsCoeff d l T t α) s

/-- The loop with the rows of a word and any products of scalar products, at given parameters of the
photons and the lines. -/
structure Loop where
  {n m : ℕ}
  word : List (Letter n)
  table : Pairs
  photon : Fin n → ℝ
  line : Fin m → ℝ

/-- The loop of a word. -/
abbrev wordLoop {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) : Loop :=
  ⟨l, traceTable l, t, α⟩

/-- The derivative of a loop in the parameter of the line `j`. -/
abbrev cutLoop (j : Fin 9) (W : Loop) : Loop := { W with table := cutTable j W.table }

/-- The loop without its terms of order zero and one in the squared external momentum `s`. -/
def Loop.part (W : Loop) (s : ℝ) : ℝ := loopPart d W.word W.table W.photon s W.line

/-- Eight times the second derivative of the loop in the squared external momentum `z`. -/
def Loop.second (W : Loop) (z : ℝ) : ℝ := Real.exp (-∑ i, W.line i) *
  (8 * iteratedDeriv 2 (expCurve (massRate W.word W.photon W.line)
    (pairsCoeff d W.word W.table W.photon W.line)) z)

/-- A subtraction term: the sum of the parameters of the photons in the inner loops, and the weights
with their loops, as functions of the photon parameters and of the six electron lines. -/
structure Term where
  inside : ℝ → ℝ → ℝ
  loops : ℝ → ℝ → (Fin 6 → ℝ) → List (ℝ × Loop)

/-- The sum over the loops of a subtraction term, with the values `F` of the loops. -/
def Term.sum (T : Term) (F : Loop → ℝ) (p : (ℝ × ℝ) × (Fin 6 → ℝ)) : ℝ :=
  Real.exp (-T.inside p.1.1 p.1.2) * ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 * F W.2).sum

/-- **Term `k` of the table `S` in the dimension `d` is `T`**: at electron mass one, for all
parameters, and with 8 times the second derivative in the squared external momentum `y ^ 2` on the
right. -/
def TermForm (S : Data) (k : ℕ) (T : Term) : Prop :=
  ∀ p ∈ allParams 6, ∀ y : ℝ, 0 < y →
    ((only S k).dens d (nine p y)).re = T.sum (fun W => W.second d (y ^ 2)) p

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
