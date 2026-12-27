/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronTable
public import QED.FourLoop.SetOneD.ShiftLegs
public import QED.ThreeLoopE.SetEGaussLift
public import QED.ChainProof.SetEThreeFamily

/-!
# The loops with two photons in the parameters of the electron lines

`LoopTensorTwo` is the formula for `loopTensor X 2 0` at fixed photon parameters as an integral over
the six parameters of the electron lines. It is a statement, proved as `loopTensor_two` in
ElectronValue.lean. It is divided into five statements:

* `GaussStatement`: the Gaussian mean of a product of scalar products of lines (`gaussStatement`,
  ElectronMean.lean);
* `TraceStatement`: the traces are given by `traceTable` (`Trace.traceStatement`, TraceProof.lean);
* `SchwingerStatement`: the six electron denominators as an integral over their parameters
  (`schwingerStatement`, ElectronSchwinger.lean);
* `ComponentStatement`: a transverse component is a third of the trace (`Trace.componentStatement`,
  TraceThird.lean);
* `ScalingStatement`: the integral at electron mass `M` in terms of the integral at mass one
  (`scalingStatement`, ElectronValue.lean).

The nine denominators are those of `QED.ThreeLoopE.SetEGauss`: `0` to `5` are the electron lines,
line `i` follows the first `i` vertices of the word, `6` and `7` are the photons, and `8` is not
used. The three loop momenta are the momentum `x` of the closed loop and those of the photons.
-/

@[expose] public section

open MeasureTheory QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Lines -/

/-- `1` while the photon `i` is open after the vertices `l`, otherwise `0`. -/
def openAt (l : List (Letter 2)) (i : Fin 2) : ℤ := if l.count (.light i) = 1 then 1 else 0

/-- The coefficients of the three loop momenta in the nine lines of a word. -/
def lineRow (l : List (Letter 2)) : Fin 9 → Fin 3 → ℤ := fun i =>
  if (i : ℕ) < 6 then ![1, openAt (l.take i) 0, openAt (l.take i) 1]
  else if (i : ℕ) = 6 then ![0, 1, 0] else if (i : ℕ) = 7 then ![0, 0, 1] else 0

/-- The coefficients of the external momentum in the nine lines of a word. -/
def lineExt (l : List (Letter 2)) : Fin 9 → ℤ := fun i =>
  if (i : ℕ) < 6 then (if Letter.leg ∈ l.take i then 0 else 1) else 0

/-- The parameters of the nine lines: those of the electron lines and of the two photons. -/
def lineParam (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) : Fin 9 → ℝ :=
  ![α 0, α 1, α 2, α 3, α 4, α 5, t 0, t 1, 0]

/-- The three loop momenta together. -/
def joined (z : Vec × (Fin 2 → Vec)) : Fin 3 → Vec := ![z.1, z.2 0, z.2 1]

section Lines

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ)

/-- The momentum of the line `i` at the external momentum `(0, κ, 0, 0)`. -/
def lineMom (κ : ℝ) (ℓ : Fin 3 → Vec) (i : Fin 9) : Vec := fun μ =>
  ∑ a, (L i a : ℝ) * ℓ a μ + (e i : ℝ) * (![0, κ, 0, 0] : Vec) μ

/-- The Euclidean scalar product. -/
def dotE (v w : Vec) : ℝ := ∑ μ, v μ * w μ

/-- The product of the scalar products of the pairs of lines in `P`. -/
def pairProduct (v : Fin 9 → Vec) (P : List (Fin 9 × Fin 9)) : ℝ :=
  (P.map fun p => dotE (v p.1) (v p.2)).prod

/-! ### Gaussian means -/

/-- The covariance of the lines `i` and `j`, for each of the four components. -/
def cov (β : Fin 9 → ℝ) (i j : Fin 9) : ℝ := ∑ a, ∑ b, (L i a : ℝ) * L j b * gC L β a b

/-- The mean of the line `i`, as a multiple of the external momentum. -/
def mean (β : Fin 9 → ℝ) (i : Fin 9) : ℝ := (e i : ℝ) - ∑ a, (L i a : ℝ) * gS L e β a

/-- The coefficient of the squared external momentum in the exponent. -/
def rad (β : Fin 9 → ℝ) : ℝ := ∑ i, β i * (e i : ℝ) ^ 2 - gF L e β / gU L β

end Lines

section Means

variable (c : Fin 9 → Fin 9 → ℝ) (m : Fin 9 → ℝ) (z : ℝ)

/-- The mean of the scalar product of a pair of lines. -/
def meanOne (p : Fin 9 × Fin 9) : ℝ := 4 * c p.1 p.2 + z * (m p.1 * m p.2)

/-- The connected part of the mean of two scalar products. -/
def linkTwo (p q : Fin 9 × Fin 9) : ℝ :=
  4 * (c p.1 q.1 * c p.2 q.2 + c p.1 q.2 * c p.2 q.1) +
    z * (c p.1 q.1 * (m p.2 * m q.2) + c p.1 q.2 * (m p.2 * m q.1) +
      c p.2 q.1 * (m p.1 * m q.2) + c p.2 q.2 * (m p.1 * m q.1))

/-- The part of the mean of three scalar products in which `q` is linked to `p` and to `r`, and the
two remaining lines are at their means: 8 terms. -/
def chain (p q r : Fin 9 × Fin 9) : ℝ :=
  (c p.1 q.1 * m p.2 + c p.2 q.1 * m p.1) * (c q.2 r.1 * m r.2 + c q.2 r.2 * m r.1) +
    (c p.1 q.2 * m p.2 + c p.2 q.2 * m p.1) * (c q.1 r.1 * m r.2 + c q.1 r.2 * m r.1)

/-- The part of the mean of three scalar products in which the pairs are linked in a circle:
8 terms. -/
def circle (p q r : Fin 9 × Fin 9) : ℝ :=
  c p.1 q.1 * (c q.2 r.1 * c r.2 p.2 + c q.2 r.2 * c r.1 p.2) +
    c p.1 q.2 * (c q.1 r.1 * c r.2 p.2 + c q.1 r.2 * c r.1 p.2) +
    c p.2 q.1 * (c q.2 r.1 * c r.2 p.1 + c q.2 r.2 * c r.1 p.1) +
    c p.2 q.2 * (c q.1 r.1 * c r.2 p.1 + c q.1 r.2 * c r.1 p.1)

/-- The mean of a product of at most three scalar products of lines with covariances `c` and means
`m` times a vector of squared length `z`, in four dimensions; `0` for longer products. -/
def pairMean : List (Fin 9 × Fin 9) → ℝ
  | [] => 1
  | [p] => meanOne c m z p
  | [p, q] => meanOne c m z p * meanOne c m z q + linkTwo c m z p q
  | [p, q, r] => meanOne c m z p * meanOne c m z q * meanOne c m z r +
      linkTwo c m z p q * meanOne c m z r + linkTwo c m z p r * meanOne c m z q +
      linkTwo c m z q r * meanOne c m z p + 4 * circle c p q r +
      z * (chain c m p q r + chain c m q p r + chain c m p r q)
  | _ => 0

end Means

/-! ### The formula -/

/-- The combination of the trace table of the word `l`, with the value `F P` for the product `P`. -/
def tableSum (l : List (Letter 2)) (F : List (Fin 9 × Fin 9) → ℝ) : ℝ :=
  ((traceTable l).map fun r => (r.1 : ℝ) * F r.2).sum

/-- The integrand of the word `l` in the parameters of the electron lines, at electron mass one. -/
def wordDensity (l : List (Letter 2)) (t : Fin 2 → ℝ) (κ : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  let L := lineRow l
  let e := lineExt l
  let β := lineParam t α
  (gU L β)⁻¹ ^ 2 * Real.exp (-(∑ i, α i) - κ ^ 2 * rad L e β) *
    tableSum l (pairMean (cov L β) (mean L e β) (κ ^ 2))

/-- The sum over all words with two photons, at electron mass one. -/
def wordSum (t : Fin 2 → ℝ) (κ : ℝ) : ℝ :=
  1 / 96 * ∑ l ∈ loopWords 2 0, ∫ α in posT 6, wordDensity l t κ α

/-- **The loops with two photons in the parameters of the electron lines**, as a statement. It is
proved as `loopTensor_two` in ElectronValue.lean. -/
def LoopTensorTwo : Prop :=
  ∀ X : Params, Regulated X → ∀ t : Fin 2 → ℝ, (∀ i, 0 < t i) → ∀ κ : ℝ, κ ≠ 0 →
    (∀ f, ∀ l ∈ loopWords 2 0, IntegrableOn
      (wordDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f)) (posT 6)) ∧
    loopTensor X 2 0 t κ = ∑ f, (flavors X).coeff f * relMass X f ^ 6 *
      wordSum (fun i => relMass X f ^ 2 * t i) (κ / relMass X f)

/-! ### The five parts -/

/-- **Gaussian mean of a product of scalar products of lines**, at a real external momentum, as a
statement. It is proved as `gaussStatement` in ElectronMean.lean. -/
def GaussStatement : Prop :=
  ∀ (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ), (gMat L β).PosDef → ∀ (κ : ℝ)
    (P : List (Fin 9 × Fin 9)), P.length ≤ 3 →
    Integrable (fun ℓ : Fin 3 → Vec => pairProduct (lineMom L e κ ℓ) P *
      Real.exp (-∑ i, β i * dotE (lineMom L e κ ℓ i) (lineMom L e κ ℓ i))) ∧
    ∫ ℓ : Fin 3 → Vec, pairProduct (lineMom L e κ ℓ) P *
      Real.exp (-∑ i, β i * dotE (lineMom L e κ ℓ i) (lineMom L e κ ℓ i)) =
        Real.pi ^ 6 * ((gU L β)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * rad L e β))) *
          pairMean (cov L β) (mean L e β) (κ ^ 2) P

/-- **The traces of the words with two photons**, contracted over all polarizations, at electron
mass one, as a statement. It is proved as `Trace.traceStatement` in TraceProof.lean. -/
def TraceStatement : Prop :=
  ∀ l ∈ loopWords 2 0, ∀ (x : Vec) (q : Fin 2 → Vec) (κ : ℝ),
    ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 x ![0, κ, 0, 0] q l =
      ((-4 * tableSum l (pairProduct (lineMom (lineRow l) (lineExt l) κ (joined (x, q)))) *
        ∏ i : Fin 9 with i < 6, (dotE (lineMom (lineRow l) (lineExt l) κ (joined (x, q)) i)
          (lineMom (lineRow l) (lineExt l) κ (joined (x, q)) i) + 1)⁻¹ : ℝ) : ℂ)

/-- **The six electron denominators as an integral over their parameters**, for a numerator that
grows at most linearly in the momentum of every electron line, as a statement. It is proved as
`schwingerStatement` in ElectronSchwinger.lean. -/
def SchwingerStatement : Prop :=
  ∀ l ∈ loopWords 2 0, ∀ t : Fin 2 → ℝ, (∀ i, 0 < t i) → ∀ (κ : ℝ) (N : (Fin 3 → Vec) → ℝ),
    Continuous N →
    let v := lineMom (lineRow l) (lineExt l) κ
    (∃ C, ∀ ℓ, |N ℓ| ≤ C * ∏ i : Fin 9 with i < 6, √(dotE (v ℓ i) (v ℓ i) + 1)) →
    let f := fun z : Vec × (Fin 2 → Vec) => Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) *
      (N (joined z) * ∏ i : Fin 9 with i < 6, (dotE (v (joined z) i) (v (joined z) i) + 1)⁻¹)
    let g := fun α : Fin 6 → ℝ => Real.exp (-∑ i, α i) * ∫ ℓ : Fin 3 → Vec,
      N ℓ * Real.exp (-∑ i, lineParam t α i * dotE (v ℓ i) (v ℓ i))
    Integrable f ∧ IntegrableOn g (posT 6) ∧ ∫ z, f z = ∫ α in posT 6, g α

/-- **A component orthogonal to the external momentum is a third of the trace**, as a statement. It
is proved as `Trace.componentStatement` in TraceThird.lean. -/
def ComponentStatement : Prop :=
  ∀ X : Params, Regulated X → ∀ n r : ℕ, (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)] →
    ∀ t : Fin n → ℝ, (∀ i, 0 < t i) → ∀ κ : ℝ, κ ≠ 0 → loopTensorAt 2 X n r t κ =
      1 / 3 * ∑ a, Minkowski.metric a a * loopTensorAt a X n r t κ

/-- **Scaling to electron mass one**, as a statement. It is proved as `scalingStatement` in
ElectronValue.lean. -/
def ScalingStatement : Prop :=
  ∀ (a : Fin 4), ∀ l ∈ loopWords 2 0, ∀ (t : Fin 2 → ℝ) (M κ : ℝ), 0 < M →
    ∫ z : Vec × (Fin 2 → Vec), (Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℂ) *
      wordTraceAt a M z.1 ![0, κ, 0, 0] z.2 l =
    (M : ℂ) ^ 6 * ∫ z : Vec × (Fin 2 → Vec),
      (Real.exp (-∑ i, M ^ 2 * t i * ∑ j, z.2 i j ^ 2) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ / M, 0, 0] z.2 l

end

end QED.FourLoop.QuenchedLoop.Electron
end
