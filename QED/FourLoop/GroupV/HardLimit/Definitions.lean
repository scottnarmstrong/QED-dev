/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Words
public import QED.FourLoop.GroupV.Scaling
public import QED.DimReg.FormalTraceInner

/-!
# Hard photons of a word: blocks, their numbers and the limit of the integrand

The parameters `t i` of the photons in a set `S` are multiplied by `τ ^ 2`, and `τ` tends to zero.
These photons are called hard, the others slow. A line of a word is hard if a hard photon is over
it. If one cuts a word at the lines that are not hard, it falls into blocks (`hardBlocks`). In the
limit each block leaves a number times a unit point, or times its only point that does not belong to
a hard photon. This file has only definitions:

* `HardNumbers`, `hardNumbers`: the numbers of the hard blocks, as integrals for a word of massless
  lines without external momentum (`IsHardWord`).
* `hardLimitValue`, `hardLimitAtRest`: the value of a word after all its hard blocks are replaced.
* `scaledWord`, `scaledIntegrand`: a word at the scale `τ`, with its hard lines in the unit `τ ^ 2`.
* `limitIntegrand`: the limit of `scaledIntegrand`, in terms of the leading part of the Gaussian
  data (`leadingGram`, `innerPairing`, `outerPairing`, `leadingMean`, `leadingExponent`).
* `limitTerms`: the terms into which the limit of the integrand falls, with one word without hard
  photons for each term.

Line `e` of a word is between its points `e` and `e + 1`.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A word of points with the photons of group V. -/
abbrev PhotonWord := List (Point 4)

/-- The photons that occur in a word. -/
def photonsOf (v : PhotonWord) : Finset Photon := Finset.univ.filter fun i => Point.photon i ∈ v

/-- The word is not empty, it has both ends of each of its photons, and every line is under a
photon. -/
def IsClosedCovered (v : PhotonWord) : Prop :=
  v ≠ [] ∧ (∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) ∧
    ∀ e < lineCount v, (photonsOver v e).Nonempty

/-! ### Blocks -/

/-- The blocks of the rest of a word, cut at the lines that no photon of `S` covers. The first
argument is the list of the points that are already read, the second is the open block. -/
def blocksFrom (S : Finset Photon) : PhotonWord → PhotonWord → PhotonWord → List PhotonWord
  | _, cur, [] => if cur = [] then [] else [cur]
  | done, cur, x :: xs =>
    if ∃ i ∈ S, (done ++ [x]).count (.photon i) = 1 then
      blocksFrom S (done ++ [x]) (cur ++ [x]) xs
    else (cur ++ [x]) :: blocksFrom S (done ++ [x]) [] xs

/-- **The blocks of a word**: it is cut at the lines that no photon of `S` covers. -/
def hardBlocks (S : Finset Photon) (v : PhotonWord) : List PhotonWord := blocksFrom S [] [] v

/-- The point is an end of a photon of `S`. -/
def IsHardPoint (S : Finset Photon) (x : Point 4) : Prop := ∃ i ∈ S, x = .photon i

/-- The points of a block that are not ends of hard photons. -/
def loosePoints (S : Finset Photon) (b : PhotonWord) : PhotonWord :=
  b.filter fun x => ¬ IsHardPoint S x

/-- The points of a block that are ends of hard photons. -/
def hardCore (S : Finset Photon) (b : PhotonWord) : PhotonWord := b.filter fun x => IsHardPoint S x

/-- The line of the core in which the first loose point stands. -/
def loosePosition (S : Finset Photon) (b : PhotonWord) : ℕ :=
  (b.takeWhile fun x => IsHardPoint S x).length - 1

/-! ### The value of a word after its hard blocks are replaced -/

/-- **The numbers of the hard blocks**, for a hard word and one of its lines. -/
structure HardNumbers where
  /-- The coefficient of the slashed momentum. -/
  a : PhotonWord → ℕ → ℝ
  /-- The scalar coefficient. -/
  b : PhotonWord → ℕ → ℝ
  /-- The number of the word with a unit point in the line. -/
  g : PhotonWord → ℕ → ℝ
  /-- The number of the word with the external vertex in the line. -/
  v : PhotonWord → ℕ → ℝ

/-- The sum over the lines of a hard word. -/
def lineTotal (f : PhotonWord → ℕ → ℝ) (c : PhotonWord) : ℝ :=
  ∑ e ∈ Finset.range (lineCount c), f c e

/-- What the block `B` leaves in the word, with the coefficients. A block without loose points
leaves nothing or a unit point; a block with one loose point leaves this point. -/
def replaceHardBlock (D : HardNumbers) (S : Finset Photon) (B : PhotonWord) :
    List (ℝ × PhotonWord) :=
  if B.length = 1 then [(1, B)] else
  match loosePoints S B with
  | [] => [(lineTotal D.a (hardCore S B), []),
      (lineTotal D.a (hardCore S B) + lineTotal D.b (hardCore S B), [.unit])]
  | [.unit] => [(D.g (hardCore S B) (loosePosition S B), [.unit])]
  | [.external] => [(D.v (hardCore S B) (loosePosition S B), [.external])]
  | [x] => [(-D.a (hardCore S B) (loosePosition S B), [x])]
  | _ => []

/-- The words that are left when all blocks of a list are replaced, with their coefficients. -/
def replaceBlocks (D : HardNumbers) (S : Finset Photon) : List PhotonWord → List (ℝ × PhotonWord)
  | [] => [(1, [])]
  | B :: Bs => (replaceHardBlock D S B).flatMap fun x =>
      (replaceBlocks D S Bs).map fun y => (x.1 * y.1, x.2 ++ y.2)

/-- **The hard limit of a word**, for given values `V` of the words without hard photons. -/
def hardLimitValue (D : HardNumbers) (S : Finset Photon) (V : PhotonWord → ℝ) (v : PhotonWord) :
    ℝ :=
  ((replaceBlocks D S (hardBlocks S v)).map fun x => x.1 * V x.2).sum

/-- The hard limit of a self-energy word at rest. If the word is one block, the limit is the number
of this block. -/
def hardLimitAtRest (D : HardNumbers) (S : Finset Photon) (V : PhotonWord → ℝ) (v : PhotonWord) :
    ℝ :=
  if (hardBlocks S v).length = 1 then
    match loosePoints S v with
    | [] => lineTotal D.a (hardCore S v) + lineTotal D.b (hardCore S v)
    | [.unit] => D.g (hardCore S v) (loosePosition S v)
    | _ => 0
  else hardLimitValue D S V v

/-! ### The numbers of a hard word: massless lines without external momentum -/

/-- The pairings in which exactly the lines of `X` have no partner. -/
def pairingsOff (N : ℕ) (X : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  (pairings N).filter fun σ => ∀ e, σ e = e ↔ e ∈ X

/-- The integrand of a word without mass and external momentum, with the outer factor `F`. The lines
of `X` have no partner and the numerator `1`. -/
def masslessIntegrand (v : PhotonWord) (d : ℝ) (F : List (Factor ℝ))
    (X : Finset (Fin (lineCount v))) (t : Times) (s : Fin (lineCount v) → ℝ) : ℝ :=
  (-1) ^ lineCount v * (gram v t s).det ^ (-d / 2) * ∑ σ ∈ pairingsOff (lineCount v) X,
    (∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) / 2 else 1) *
      wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v (.idx 0) (.idx 1) t 0 s σ)

/-- The word with one more point `x` in line `e`. -/
def insertPoint (x : Point 4) (c : PhotonWord) (e : ℕ) : PhotonWord := c.insertIdx (e + 1) x

/-- The lengths of the word with one more point in line `e`: the whole length of the line stands
before the point. -/
def lengthsAfterInsert (c : PhotonWord) (x : Point 4) (e : ℕ) (s : Fin (lineCount c) → ℝ) :
    Fin (lineCount (insertPoint x c e)) → ℝ := fun f =>
  if f.val = e + 1 then 0 else
  if h : (if f.val ≤ e then f.val else f.val - 1) < lineCount c then s ⟨_, h⟩ else 0

/-- The part of a hard word in which line `e` has the matrix `γ_μ` in place of its slashed momentum.
The sign is that of the word `c`, which has one line less than the word with the external vertex. -/
def vectorPart (c : PhotonWord) (d : ℝ) (e : ℕ) (t : Times) (s : Fin (lineCount c) → ℝ) : ℝ :=
  -masslessIntegrand (insertPoint .external c e) d [externalFactor]
    (Finset.univ.filter fun f => f.val = e ∨ f.val = e + 1) t
      (lengthsAfterInsert c .external e s) / (-(4 * d))

/-- **The integrand of the coefficient `a`** of line `e`: with `P` for `vectorPart` it is
`P e - s e * ∑ f, H e f * P f`, where `H` is the pairing of the lines. -/
def vectorCoeff (c : PhotonWord) (d : ℝ) (e : Fin (lineCount c)) (t : Times)
    (s : Fin (lineCount c) → ℝ) : ℝ :=
  vectorPart c d e t s - s e * ∑ f : Fin (lineCount c),
    gramInv c t s (lineVector c e) (lineVector c f) * vectorPart c d f t s

/-- The integrand of the coefficient `b` of line `e`: only this line has no partner. -/
def scalarCoeff (c : PhotonWord) (d : ℝ) (e : Fin (lineCount c)) (t : Times)
    (s : Fin (lineCount c) → ℝ) : ℝ := masslessIntegrand c d [] {e} t s / 4

/-- The integrand of the number of a hard word with the external vertex in line `e`. All lines have
a partner. -/
def vertexCoeff (c : PhotonWord) (d : ℝ) (e : ℕ) (t : Times)
    (s : Fin (lineCount (insertPoint .external c e)) → ℝ) : ℝ :=
  masslessIntegrand (insertPoint .external c e) d [externalFactor] ∅ t s / (-(4 * d))

/-- The integrand of the number of a hard word with a unit point in line `e`. All lines have a
partner. -/
def unitCoeff (c : PhotonWord) (d : ℝ) (e : ℕ) (t : Times)
    (s : Fin (lineCount (insertPoint .unit c e)) → ℝ) : ℝ :=
  masslessIntegrand (insertPoint .unit c e) d [] ∅ t s / 4

/-- **The numbers of the hard words**, as integrals over the lengths of the lines. -/
def hardNumbers (d : ℝ) (t : Times) : HardNumbers where
  a c e := (∏ i ∈ photonsOf c, t i) *
    if h : e < lineCount c then ∫ s in orth (Fin (lineCount c)), vectorCoeff c d ⟨e, h⟩ t s else 0
  b c e := (∏ i ∈ photonsOf c, t i) *
    if h : e < lineCount c then ∫ s in orth (Fin (lineCount c)), scalarCoeff c d ⟨e, h⟩ t s else 0
  g c e := (∏ i ∈ photonsOf c, t i) *
    ∫ s in orth (Fin (lineCount (insertPoint .unit c e))), unitCoeff c d e t s
  v c e := (∏ i ∈ photonsOf c, t i) *
    ∫ s in orth (Fin (lineCount (insertPoint .external c e))), vertexCoeff c d e t s

/-- **A hard word**: it consists only of ends of photons, and every line is under a photon. -/
def IsHardWord (c : PhotonWord) : Prop :=
  IsClosedCovered c ∧ (photonsOf c).Nonempty ∧ ∀ x ∈ c, ∃ i, x = .photon i

/-- **The Ward identity for hard words** with at most `N` lines: the four integrals of the numbers
converge, and `v = -a` for each line. -/
def WardIdentityUpTo (N : ℕ) : Prop :=
  ∀ c, IsHardWord c → lineCount c ≤ N → ∀ d ∈ ProperTime.dimBand, ∀ t ∈ orth Photon,
    ∀ e (h : e < lineCount c),
      IntegrableOn (vectorCoeff c d ⟨e, h⟩ t) (orth (Fin (lineCount c))) ∧
      IntegrableOn (scalarCoeff c d ⟨e, h⟩ t) (orth (Fin (lineCount c))) ∧
      IntegrableOn (vertexCoeff c d e t) (orth (Fin (lineCount (insertPoint .external c e)))) ∧
      IntegrableOn (unitCoeff c d e t) (orth (Fin (lineCount (insertPoint .unit c e)))) ∧
      (hardNumbers d t).v c e = -(hardNumbers d t).a c e

/-! ### One word in the hard scale -/

/-- **A word with the photons of `S` at the scale `τ`**, times its photon parameters and the power
of the scale that `rescaledSeries` removes. -/
def scaledWord (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (τ : ℝ) : ℝ :=
  scaleWeight true d τ S (photonsOf v) * ((∏ i ∈ photonsOf v, rescaledTimes true S τ t i) *
    wordIntegral v d (rescaledTimes true S τ t) 1 F pr ki)

/-- The line is under a photon of `S`. -/
def IsHardLine (S : Finset Photon) (v : PhotonWord) (e : ℕ) : Prop := (photonsOver v e ∩ S).Nonempty

/-- The lengths of the lines from those in the hard scale: a hard line has the unit `τ ^ 2`. -/
def scaledLengths (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (s : Fin (lineCount v) → ℝ) :
    Fin (lineCount v) → ℝ :=
  fun e => if IsHardLine S v e then τ ^ 2 * s e else s e

/-- The integrand of `scaledWord` in the lengths of the hard scale. -/
def scaledIntegrand (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (τ : ℝ) (s : Fin (lineCount v) → ℝ) : ℝ :=
  scaleWeight true d τ S (photonsOf v) * (∏ i ∈ photonsOf v, rescaledTimes true S τ t i) *
    (-1) ^ lineCount v * (∏ e : Fin (lineCount v), if IsHardLine S v e then τ ^ 2 else 1) *
    (gaussianWeight v d (rescaledTimes true S τ t) 1 (scaledLengths S v τ s) *
      traceMoment v d F pr ki (rescaledTimes true S τ t) 1 (scaledLengths S v τ s))

/-- The value of a word without hard photons, times its photon parameters. For the word that is only
the external vertex it is the trace of the outer factor with this vertex. -/
def slowValue (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (w : PhotonWord) : ℝ :=
  (∏ i ∈ photonsOf w, t i) * wordIntegral w d t 1 F pr ki

/-- The outer factors in `pauliRest`. -/
def restOuterFactors (a : Letter ℝ) : List (List (Factor ℝ)) :=
  [[restFactor, externalFactor, .site a, .site a], [restFactor, .site a, externalFactor, .site a],
    [.site a, externalFactor, .site a, restFactor], [.site a, .site a, externalFactor, restFactor],
    [restFactor, externalFactor, restFactor]]

/-- The outer factors in `pauliTransfer`. -/
def transferOuterFactors (a : Letter ℝ) : List (List (Factor ℝ)) :=
  [[restFactor, .site a, externalFactor, restFactor],
    [restFactor, externalFactor, .site a, restFactor]]

/-- The words and the outer factors that occur in the Pauli reading. -/
def IsOuterFactor (v : PhotonWord) (F : List (Factor ℝ)) (a : Letter ℝ) : Prop :=
  (a = .idx 1 ∨ a = .vec 1) ∧ v.count .external = 1 ∧
    ((v.count .transfer = 0 ∧ F ∈ restOuterFactors a) ∨
      (v.count .transfer = 1 ∧ F ∈ transferOuterFactors a))

/-- The hard words of the blocks without the external vertex have at most `N` lines. -/
def HasShortCores (N : ℕ) (S : Finset Photon) (v : PhotonWord) : Prop :=
  ∀ B ∈ hardBlocks S v, B.count .external = 0 → lineCount (hardCore S B) ≤ N

/-- With one more line for each photon that is missing in the word there are at most nine lines. -/
def HasFewLines (v : PhotonWord) : Prop := lineCount v + 4 ≤ (photonsOf v).card + 9

/-! ### The leading part of the Gaussian data -/

section Leading

variable (S : Finset Photon) (v : PhotonWord)

/-- The part of the vector of a line in the hard photons. -/
def hardPart (e : ℕ) : Photon → ℝ := fun i => if i ∈ S then lineVector v e i else 0

/-- The part of the vector of a line in the other photons. -/
def slowPart (e : ℕ) : Photon → ℝ := fun i => if i ∈ S then 0 else lineVector v e i

/-- The quadratic form without the coupling of the hard lines to the other photons. -/
def leadingGram (t : Times) (s : Fin (lineCount v) → ℝ) : Matrix Photon Photon ℝ :=
  Matrix.diagonal (photonTime v t) + ∑ e : Fin (lineCount v), s e •
    if IsHardLine S v e then Matrix.vecMulVec (hardPart S v e) (hardPart S v e)
    else Matrix.vecMulVec (lineVector v e) (lineVector v e)

/-- The scalar product with the inverse of `leadingGram`. -/
def leadingPairing (t : Times) (s : Fin (lineCount v) → ℝ) (a b : Photon → ℝ) : ℝ :=
  dotProduct a ((leadingGram S v t s)⁻¹.mulVec b)

/-- The pairing of two lines through the hard photons. It is zero if one of the lines is not
hard. -/
def innerPairing (t : Times) (s : Fin (lineCount v) → ℝ) (e f : ℕ) : ℝ :=
  leadingPairing S v t s (hardPart S v e) (hardPart S v f)

/-- The vector of a line as the slow photons see it. -/
def slowLine (t : Times) (s : Fin (lineCount v) → ℝ) (e : ℕ) : Photon → ℝ :=
  slowPart S v e - ∑ g : Fin (lineCount v), (s g * innerPairing S v t s e g) • slowPart S v g

/-- The pairing of two lines through the slow photons. -/
def outerPairing (t : Times) (s : Fin (lineCount v) → ℝ) (e f : ℕ) : ℝ :=
  leadingPairing S v t s (slowLine S v t s e) (slowLine S v t s f)

/-- The linear term from the lines that are not hard. -/
def leadingSource (s : Fin (lineCount v) → ℝ) : Photon → ℝ :=
  ∑ g : Fin (lineCount v), if IsHardLine S v g then 0 else s g • lineVector v g

/-- The limit of the mean of a line. -/
def leadingMean (t : Times) (s : Fin (lineCount v) → ℝ) (e : ℕ) : ℝ :=
  1 - (∑ g : Fin (lineCount v), s g * innerPairing S v t s e g) -
    leadingPairing S v t s (slowLine S v t s e) (leadingSource S v s)

/-- The limit of the exponent. -/
def leadingExponent (t : Times) (s : Fin (lineCount v) → ℝ) : ℝ :=
  leadingPairing S v t s (leadingSource S v s) (leadingSource S v s)

/-- The number of hard photons of a word. -/
def hardPhotonCount : ℕ := (S ∩ photonsOf v).card

/-- The number of hard lines of a word. -/
def hardLineCount : ℕ := (Finset.univ.filter fun e : Fin (lineCount v) => IsHardLine S v e).card

end Leading

/-- `wordFactors` for given means of the lines. -/
def wordFactorsWithMeans (v : PhotonWord) (pr ki : Letter ℝ) (m : ℕ → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) : List (Factor ℝ) :=
  (List.ofFn fun k : Fin v.length =>
    (if h : k.val < lineCount v then
      [if σ ⟨k.val, h⟩ = ⟨k.val, h⟩ then .prop (m k.val)
        else .site (.idx (2 + 4 +
          (min (⟨k.val, h⟩ : Fin (lineCount v)) (σ ⟨k.val, h⟩)).val))]
      else []) ++ pointFactors pr ki (v.get k)).reverse.flatten

/-- **The limit of the integrand.** `J` is the set of the pairs that are contracted through the hard
photons; their number is the largest one that is possible. -/
def limitIntegrand (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (s : Fin (lineCount v) → ℝ) : ℝ :=
  (∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v *
      ((leadingGram S v t s).det ^ (-d / 2) * Real.exp (-leadingExponent S v t s)) *
    ∑ σ ∈ pairings (lineCount v),
      ∑ J ∈ (Finset.univ.filter fun e : Fin (lineCount v) => e < σ e).powerset.filter
        (fun J => J.card + hardPhotonCount S v = hardLineCount S v),
      (∏ e ∈ J, innerPairing S v t s e (σ e) / 2) *
        (∏ e ∈ (Finset.univ.filter fun e : Fin (lineCount v) => e < σ e) \ J,
          outerPairing S v t s e (σ e) / 2) *
        wordTrace d (fun x y : ℝ => -(x * y)) 1
          (F ++ wordFactorsWithMeans v pr ki (leadingMean S v t s) σ)

/-- All numbers of the family are nonnegative. -/
def AllNonneg {N : ℕ} (s : Fin N → ℝ) : Prop := ∀ e, 0 ≤ s e

/-- The scalar product of the traces. -/
abbrev traceForm : ℝ → ℝ → ℝ := fun x y => -(x * y)

/-- The outer factor and the letters do not use the names of photons and of pairs of lines, and
every index occurs twice. -/
def HasClosedIndices (F : List (Factor ℝ)) (pr ki : Letter ℝ) (v : PhotonWord) : Prop :=
  (∀ q, 2 ≤ q → countF q F = 0 ∧ pr ≠ .idx q ∧ ki ≠ .idx q) ∧
    PairedF (F ++ v.flatMap (pointFactors pr ki))

/-! ### One hard block of the limit

From here on the lengths of the lines are functions on `ℕ`. -/

/-- The lengths without `k` lines, beginning with line `p`. -/
def removeLines (p k : ℕ) (s : ℕ → ℝ) : ℕ → ℝ := fun e => if e < p then s e else s (e + k)

/-- The lengths with a new line `p` of length zero. -/
def insertZeroLine (p : ℕ) (s : ℕ → ℝ) : ℕ → ℝ :=
  fun e => if e < p then s e else if e = p then 0 else s (e - 1)

/-- The product of the parameters of the photons of a word. -/
def timeProduct (t : Times) (c : PhotonWord) : ℝ := ∏ i ∈ photonsOf c, t i

/-- The coefficient of a hard block with one loose point `x`, before the integration. -/
def onePointCoeff (d : ℝ) (t : Times) (c : PhotonWord) (x : Point 4) (e : ℕ) (s : ℕ → ℝ) : ℝ :=
  timeProduct t c *
    if x = .unit then unitCoeff c d e t (fun f => s f) else vertexCoeff c d e t (fun f => s f)

/-- The coefficient of the slashed momentum for a hard block without loose points, before the
integration. -/
def vectorCoeffSum (d : ℝ) (t : Times) (c : PhotonWord) (s : ℕ → ℝ) : ℝ :=
  timeProduct t c * ∑ e : Fin (lineCount c), vectorCoeff c d e t (fun f => s f)

/-- The scalar coefficient for a hard block without loose points, before the integration. -/
def scalarCoeffSum (d : ℝ) (t : Times) (c : PhotonWord) (s : ℕ → ℝ) : ℝ :=
  timeProduct t c * ∑ e : Fin (lineCount c), scalarCoeff c d e t (fun f => s f)

/-- A block with its loose points replaced by unit points. -/
def unitBlock (S : Finset Photon) (B : PhotonWord) : PhotonWord :=
  B.map fun x => if IsHardPoint S x then x else .unit

/-- The new number of line `f` after `k` lines are inserted at `p`. -/
def lineAfterInsert (p k f : ℕ) : ℕ := if f < p then f else f + k

/-- **A term of the limit of a word**: a function of the hard lengths, a word without hard photons,
and the lines from which this word has its lengths. -/
structure LimitTerm where
  /-- The coefficient, a function of the lengths of the hard lines. -/
  coeff : (ℕ → ℝ) → ℝ
  /-- The word without hard photons. -/
  word : PhotonWord
  /-- For each line of `word` the line of the old word with the same length, or `none` for a line of
  length zero. -/
  lineSource : List (Option ℕ)

/-- The lengths of the word that is left. -/
def LimitTerm.lengths (x : LimitTerm) (s : ℕ → ℝ) : ℕ → ℝ := fun e => match x.lineSource[e]? with
  | some (some k) => s k
  | _ => 0

/-- The terms of the block `B` whose first point has the number `p`. A block without loose points
leaves a unit point, or two unit points with a line of length zero between them. -/
def blockTerms (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) (p : ℕ) :
    List LimitTerm :=
  if B.length = 1 then [⟨fun _ => 1, B, []⟩] else
  match loosePoints S B with
  | [] => [⟨fun s => scalarCoeffSum d t B (fun e => s (p + e)) -
        vectorCoeffSum d t B (fun e => s (p + e)), [.unit], []⟩,
      ⟨fun s => -vectorCoeffSum d t B (fun e => s (p + e)), [.unit, .unit], [none]⟩]
  | [x] => [⟨fun s => onePointCoeff d t (hardCore S B) x (loosePosition S B)
      (fun e => s (p + e)), [x], []⟩]
  | _ => []

/-- **The terms of the limit of a word**, from the list of its blocks. The first point of the first
block has the number `p`. -/
def limitTerms (d : ℝ) (t : Times) (S : Finset Photon) : ℕ → List PhotonWord → List LimitTerm
  | _, [] => [⟨fun _ => 1, [], []⟩]
  | p, B :: Bs => (blockTerms d t S B p).flatMap fun x =>
      (limitTerms d t S (p + B.length) Bs).map fun y =>
        ⟨fun s => x.coeff s * y.coeff s, x.word ++ y.word,
          x.lineSource ++ (if Bs = [] then [] else [some (p + B.length - 1)]) ++ y.lineSource⟩

/-- The integrand of a word at rest: the Gaussian weight times the mean of the trace. -/
def slowIntegrand (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (s : ℕ → ℝ) : ℝ :=
  gaussianWeight v d t 1 (fun e => s e) * traceMoment v d F pr ki t 1 (fun e => s e)

end

end QED.FourLoop.GroupV.Word

end
