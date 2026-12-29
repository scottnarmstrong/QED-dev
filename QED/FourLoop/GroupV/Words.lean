/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient
public import QED.DimReg.FormalTraceMatrix
public import QED.FourLoop.ProperTime.GaussianWick

/-!
# The words of group V in every real dimension

`wickWords` gives the value of each word on the open electron line for every real dimension `d`: an
integral over the lengths of the electron lines, in which the photon momenta are integrated by
Wick's rule. Only definitions; `Agreement` proves that at `d = 4` the values are those of the
momentum integrals.

Conventions (mostly plus metric, electron mass `1`, `p² = -1`):

* A line is `-1/(1 + slash q)`, so a word with `N` lines has the sign `(-1)^N`. A power of a line is
  a line cut by unit points, and the derivative in the momentum transfer is a line cut by a transfer
  point.
* Photon `i` has the weight `exp (-t i k²)`, the measure is `d^d k / π^(d/2)`, and the factor `t i`
  belongs to `d log (t i)`.
* The matrices anticommute to `-2` times the scalar product; `FormalTrace.wordTrace` is the trace,
  with the value `4` for the empty word.
* All vectors that are left after the integration are multiples of `p`; the letter `.vec x` is
  `x p`, with the scalar product `-(x y)`.
* A word is stored from its incoming end; in the trace the outgoing end stands on the left.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.ProperTime (pairings gaussianExponent integral_exp_neg_sum
  integral_gaussian_multilinear)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A point of a word with `n` photons: an end of a photon, the external vertex, a unit point (one
for each additional power of a line), the transfer point. -/
inductive Point (n : ℕ)
  | photon (i : Fin n)
  | external
  | unit
  | transfer
  deriving DecidableEq

section Gauss

variable {n : ℕ} (v : List (Point n))

/-- The number of lines. Line `e` is between the points `e` and `e + 1`. -/
def lineCount : ℕ := v.length - 1

/-- The photons over line `e`: exactly one end is before it. -/
def photonsOver (e : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (v.take (e + 1)).count (.photon i) = 1

/-- The vector of line `e`. -/
def lineVector (e : ℕ) : Fin n → ℝ := fun i => if i ∈ photonsOver v e then 1 else 0

/-- The time of a photon of the word; the other photons get `1` and drop out of the determinant. -/
def photonTime (t : Fin n → ℝ) : Fin n → ℝ := fun i => if Point.photon i ∈ v then t i else 1

/-- The quadratic form of the photon momenta. -/
def gram (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (photonTime v t) + ∑ e, s e • Matrix.vecMulVec (lineVector v e) (lineVector v e)

/-- The linear term, in units of the external momentum. -/
def source (s : Fin (lineCount v) → ℝ) : Fin n → ℝ := ∑ e, s e • lineVector v e

/-- `a . A⁻¹ b`. -/
def gramInv (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ) (a b : Fin n → ℝ) : ℝ :=
  dotProduct a ((gram v t s)⁻¹.mulVec b)

/-- The exponent on the shell. -/
def exponent (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ) : ℝ :=
  gramInv v t s (source v s) (source v s)

/-- The mean of the momentum of line `e`, in units of the external momentum. -/
def lineMean (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ) (e : Fin (lineCount v)) : ℝ :=
  1 - gramInv v t s (lineVector v e) (source v s)

/-- The Gaussian integral of the word without numerators, for the external momentum `z * p`. -/
def gaussianWeight (d : ℝ) (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ) : ℝ :=
  (gram v t s).det ^ (-d / 2) * Real.exp (-((∑ e, s e) * (1 - z ^ 2) + z ^ 2 * exponent v t s))

/-! ### The numerators

`σ` pairs lines (Wick's rule). A line that is not paired has the numerator `1 - slash q`, where `q`
is its mean momentum `lineMean`. Two paired lines have a common summed index. The names of the
indices are `0` for the external vertex, `1` for the transfer, `2 + i` for photon `i`, and
`2 + n + e` for a pair of lines whose first line is `e`. -/

/-- The letters of a point, for given letters of the external vertex and of the transfer. -/
def pointFactors (pr ki : Letter ℝ) : Point n → List (Factor ℝ)
  | .photon i => [.site (.idx (2 + i.val))]
  | .external => [.site pr]
  | .unit => []
  | .transfer => [.site ki]

/-- The numerator of line `e`. -/
def lineNumerator (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (e : Fin (lineCount v)) : Factor ℝ :=
  if σ e = e then .prop (z * lineMean v t s e) else .site (.idx (2 + n + (min e (σ e)).val))

/-- The word of matrices, outgoing end first. -/
def wordFactors (pr ki : Letter ℝ) (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) : List (Factor ℝ) :=
  (List.ofFn fun k : Fin v.length =>
    (if h : k.val < lineCount v then [lineNumerator v t z s σ ⟨k.val, h⟩] else []) ++
      pointFactors pr ki (v.get k)).reverse.flatten

/-- **The Gaussian mean of the trace** of `F` times the word. -/
def traceMoment (d : ℝ) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (t : Fin n → ℝ) (z : ℝ)
    (s : Fin (lineCount v) → ℝ) : ℝ :=
  ∑ σ ∈ pairings (lineCount v),
    (∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) / 2 else 1) *
      wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v pr ki t z s σ)

/-- **The integral of a word** over the lengths of its lines, with `F` as the outer factor in the
trace. -/
def wordIntegral (d : ℝ) (t : Fin n → ℝ) (z : ℝ) (F : List (Factor ℝ)) (pr ki : Letter ℝ) : ℝ :=
  (-1) ^ lineCount v * ∫ s in orth (Fin (lineCount v)), gaussianWeight v d t z s *
    traceMoment v d F pr ki t z s

/-! ### The readings

The matrix `1 - slash p`, written `restFactor`, is twice the projector at rest. The Pauli reading is
`seCovPauliValue` in `d` dimensions: the numbers `9` and `48` there become `(d-1)²` and
`8 (d-1) (d-2)`. -/

/-- Twice the projector at rest. -/
def restFactor : Factor ℝ := .prop 1

/-- The letter of the external vertex. -/
def externalFactor : Factor ℝ := .site (.idx 0)

/-- The sum over the spatial directions of an index that occurs twice: all directions, minus the
direction of `p`. -/
def spatialSum (f : Letter ℝ → ℝ) : ℝ := f (.idx 1) + f (.vec 1)

/-- The part of the Pauli projection at transfer zero, times `8 (d-1) (d-2)`. -/
def pauliRest (d : ℝ) (t : Fin n → ℝ) : ℝ :=
  spatialSum (fun a =>
    (wordIntegral v d t 1 [restFactor, externalFactor, .site a, .site a] (.idx 0) a -
        wordIntegral v d t 1 [restFactor, .site a, externalFactor, .site a] (.idx 0) a -
      wordIntegral v d t 1 [.site a, externalFactor, .site a, restFactor] (.idx 0) a +
          wordIntegral v d t 1 [.site a, .site a, externalFactor, restFactor] (.idx 0) a) / 2) +
    (d - 1) ^ 2 * wordIntegral v d t 1 [restFactor, externalFactor, restFactor] (.idx 0) (.idx 1)

/-- The part of the first order in the transfer, for a word with a transfer point, times
`8 (d-1) (d-2)`. -/
def pauliTransfer (d : ℝ) (t : Fin n → ℝ) : ℝ :=
  spatialSum fun a =>
    wordIntegral v d t 1 [restFactor, .site a, externalFactor, restFactor] (.idx 0) a -
      wordIntegral v d t 1 [restFactor, externalFactor, .site a, restFactor] (.idx 0) a

/-- **The Pauli reading of a word.** The transfer is `-1/2` before the external vertex and `1/2`
behind it. -/
def pauliReading (d : ℝ) (t : Fin n → ℝ) : ℝ :=
  (pauliRest v d t + ∑ g ∈ Finset.range (lineCount v),
    (if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2) *
      pauliTransfer (v.insertIdx (g + 1) .transfer) d t) /
    (8 * (d - 1) * (d - 2))

/-- **The charge reading of a word**: the component along `p` between the projectors. -/
def chargeReading (d : ℝ) (t : Fin n → ℝ) : ℝ :=
  -wordIntegral v d t 1 [restFactor] (.vec 1) (.idx 1) / 4

/-- **The eigenvalue of a self-energy word** at the energy `z`. -/
def massReading (d : ℝ) (t : Fin n → ℝ) (z : ℝ) : ℝ :=
  wordIntegral v d t z [restFactor] (.idx 0) (.idx 1) / 4

end Gauss

/-! ### The family -/

/-- A letter of `mark w p` as a point. -/
def Point.ofMark : Option Photon → Point 4
  | none => .external
  | some i => .photon i

/-- The word with `a i` unit points in the gap behind its point `i`. -/
def insertUnits (v : List (Option Photon)) (a : Fin v.length → Fin 5) : List (Point 4) :=
  (List.ofFn fun i => Point.ofMark (v.get i) :: List.replicate (a i).val .unit).flatten

/-- **The parametric words.** `Reference.massOrders` distributes the mass insertions over the gaps.
-/
def wickWords : WordValues where
  selfEnergyAt d t w j z := (((∏ i ∈ w.toFinset, t i) *
    ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
        massReading (insertUnits (markedWord w none) a) d t z : ℝ) : ℂ)
  vertex mag d t w p j k := (((∏ i ∈ w.toFinset, t i) *
    ∑ a ∈ Reference.massOrders (markedWord w (some p)) p j k,
      if mag then pauliReading (insertUnits (markedWord w (some p)) a) d t
      else chargeReading (insertUnits (markedWord w (some p)) a) d t : ℝ) : ℂ)

end

end QED.FourLoop.GroupV.Word

end
