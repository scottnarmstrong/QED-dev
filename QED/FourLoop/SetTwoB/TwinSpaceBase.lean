/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsLimit
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two Euclidean photon momenta and one fixed direction

The electron is on shell with mass one, so its momentum is `i n` for a unit vector `n`.
All integrands depend on five letters: the squares of the two photon momenta, twice their inner
product, and `2 i k . n` for each of them. The same letters are evaluated on pairs of vectors in
four dimensions and, at fixed squares `s, t`, on three angles.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section

/-- Euclidean momentum space. -/
abbrev Vec4 := EuclideanSpace ℝ (Fin 4)

/-- The five letters `k², l², 2 k.l, 2 i k.n, 2 i l.n`. -/
abbrev Letters := Fin 5 → ℂ

/-- The letters of a pair of momenta; the fixed direction is the first basis vector. -/
def letters (k : Vec4 × Vec4) : Letters :=
  ![((‖k.1‖^2 : ℝ) : ℂ), ((‖k.2‖^2 : ℝ) : ℂ), ((2 * inner ℝ k.1 k.2 : ℝ) : ℂ),
    2 * Complex.I * ((k.1 0 : ℝ) : ℂ), 2 * Complex.I * ((k.2 0 : ℝ) : ℂ)]

/-- The first electron line `k² + 2 i k.n`. -/
def lineA (x : Letters) : ℂ := x 0 + x 3
/-- The second electron line `l² + 2 i l.n`. -/
def lineB (x : Letters) : ℂ := x 1 + x 4
/-- The common electron line `(k + l)² + 2 i (k + l).n`. -/
def lineC (x : Letters) : ℂ := x 0 + x 1 + x 2 + x 3 + x 4

/-- The product `A⁻ⁱ B⁻ʲ C⁻ᵏ` with integer exponents. -/
def power (i j k : ℤ) (x : Letters) : ℂ :=
  lineA x ^ (-i) * lineB x ^ (-j) * lineC x ^ (-k)

/-! ### Averages over the directions at fixed squares -/

/-- The two polar angles with respect to `n` and the relative azimuth. -/
def angles : Set (ℝ × ℝ × ℝ) := Icc 0 π ×ˢ (Icc 0 π ×ˢ Icc 0 π)

/-- The unnormalized density of the angles. -/
def jacobian (w : ℝ × ℝ × ℝ) : ℝ := sin w.1 ^ 2 * sin w.2.1 ^ 2 * sin w.2.2

/-- The letters at fixed squares and angles. -/
def point (s t : ℝ) (w : ℝ × ℝ × ℝ) : Letters :=
  ![(s : ℂ), (t : ℂ),
    ((2 * (√s * √t) * (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2) : ℝ) : ℂ),
    2 * Complex.I * ((√s * cos w.1 : ℝ) : ℂ), 2 * Complex.I * ((√t * cos w.2.1 : ℝ) : ℂ)]

/-- The normalized average over the directions of the two momenta. -/
def mean (F : Letters → ℂ) (s t : ℝ) : ℂ :=
  ((2 / π ^ 2 : ℝ) : ℂ) * ∫ w in angles, (jacobian w : ℂ) * F (point s t w)

/-- The average of `A⁻ⁱ B⁻ʲ C⁻ᵏ`. -/
def average (i j k : ℤ) (s t : ℝ) : ℝ := (mean (power i j k) s t).re

/-- The average of `2 k.l / C`. -/
def tilted (s t : ℝ) : ℝ := (mean (fun x => x 2 / lineC x) s t).re

/-! ### Numerators -/

/-- A product of letters. -/
def mono (l : List (Fin 5)) (x : Letters) : ℂ := (l.map x).prod

/-- A numerator over `Aⁱ Bʲ Cᵏ`: rational coefficients times products of letters. -/
structure Term where
  i : ℕ
  j : ℕ
  k : ℕ
  rows : List (ℚ × List (Fin 5))

/-- The denominator of a term. -/
def Term.den (T : Term) (x : Letters) : ℂ := lineA x ^ T.i * lineB x ^ T.j * lineC x ^ T.k

/-- The integrand of a list of terms. -/
def amp (G : List Term) (x : Letters) : ℂ :=
  (G.map fun T => (T.rows.map fun r => (r.1 : ℂ) * (mono r.2 x / T.den x)).sum).sum

/-! ### Rational coefficients and certificates -/

/-- An integer polynomial in `s, t` over `den` times powers of
`s, t, s+4, t+4, s+t+4, s-t, s+2`. -/
structure Ratio where
  top : List (ℤ × ℕ × ℕ)
  den : ℕ
  pows : Fin 7 → ℕ

/-- The value of a rational coefficient. -/
def Ratio.eval {K : Type*} [Field K] (q : Ratio) (s t : K) : K :=
  (q.top.map fun r => (r.1 : K) * s ^ r.2.1 * t ^ r.2.2).sum /
    ((q.den : K) * (s ^ q.pows 0 * t ^ q.pows 1 * (s + 4) ^ q.pows 2 * (t + 4) ^ q.pows 3 *
      (s + t + 4) ^ q.pows 4 * (s - t) ^ q.pows 5 * (s + 2) ^ q.pows 6))

/-- One use of a total derivative: the operator, the exponents and the multiplier. -/
structure Row where
  op : Fin 6
  i : ℤ
  j : ℤ
  k : ℤ
  q : Ratio

/-- The six infinitesimal rotations of one momentum, applied to `A⁻ⁱ B⁻ʲ C⁻ᵏ`. The first three
rotate `k` in the planes spanned by `(n, l)`, `(n, k)`, `(k, l)`; the others rotate `l`. -/
def rot (o : Fin 6) (i j k : ℤ) (x : Letters) : ℂ :=
  let f := power i j k x
  let fC := -(k : ℂ) * power i j (k + 1) x
  let fX := -(i : ℂ) * power (i + 1) j k x + fC
  let fY := -(j : ℂ) * power i (j + 1) k x + fC
  ![(2 * x 2 + x 3 * x 4) * fX - (x 4 * x 2 - 2 * x 1 * x 3) * fC,
    (4 * x 0 + x 3 ^ 2) * fX - (2 * x 0 * x 4 - x 3 * x 2) * fC + 3 * x 3 * f,
    (2 * x 0 * x 4 - x 3 * x 2) * fX + (4 * x 0 * x 1 - x 2 ^ 2) * fC - 3 * x 2 * f,
    (2 * x 2 + x 3 * x 4) * fY - (x 3 * x 2 - 2 * x 0 * x 4) * fC,
    (4 * x 1 + x 4 ^ 2) * fY - (2 * x 1 * x 3 - x 4 * x 2) * fC + 3 * x 4 * f,
    (2 * x 1 * x 3 - x 4 * x 2) * fY + (4 * x 0 * x 1 - x 2 ^ 2) * fC - 3 * x 2 * f] o

/-- The combination of averages given by a list of coefficients. -/
def reduced (L : List ((ℤ × ℤ × ℤ) × Ratio)) (V : ℤ → ℤ → ℤ → ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  (L.map fun r => r.2.eval s t * V r.1.1 r.1.2.1 r.1.2.2 s t).sum

/-! ### Elementary functions of one square -/

/-- `√(s² + 4s)`. -/
def disc (s : ℝ) : ℝ := √(s ^ 2 + 4 * s)
/-- The average of `1/A`. -/
def phi (s : ℝ) : ℝ := 2 / (s + disc s)
/-- The average of `1/A²`. -/
def phi₂ (s : ℝ) : ℝ := phi s / disc s
/-- The average of `1/A³`. -/
def phi₃ (s : ℝ) : ℝ := 1 / disc s ^ 3

/-- The density of the one-loop charge reading. -/
def locF (s : ℝ) : ℝ :=
  2 * s * (2 * s + 5) / 3 * phi₂ s - 2 * (4 * s + 3) / 3 * phi s + 4 / 3
/-- The density of the shell slope. -/
def locX (s : ℝ) : ℝ := -(s - 2) * (s + 2) * phi₂ s + 2 * (s - 1) * phi s - 1
/-- The density of the shell value. -/
def locM (s : ℝ) : ℝ := (s - 2) * phi s - 1
/-- The density of the mass insertion in the charge reading. -/
def locN (s : ℝ) : ℝ :=
  -(8 * s * (2 * s + 5) / 3) * phi₃ s + 20 * s / 3 * phi₂ s - 4 / 3 * phi s

/-- The local part of the density, symmetric in the two photons. -/
def local₂ (s t : ℝ) : ℝ :=
  locF s * locX t + locX s * locF t + locN s * locM t + locM s * locN t

/-! ### Photon differences -/

/-- The resolvent difference `1/(s+a) - 1/(s+x)`. -/
def gap (a x s : ℝ) : ℝ := 1 / (s + a) - 1 / (s + x)
/-- Its Laplace density `e^{-au} - e^{-xu}`. -/
def drop (a x u : ℝ) : ℝ := exp (-(a * u)) - exp (-(x * u))

/-- The quadrant of the two squares. -/
abbrev quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
end
end QED.ChainPilot.Twin.Space
end
