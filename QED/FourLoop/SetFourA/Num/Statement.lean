/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.TableData
public import QED.TotalProof.LblSetIVa
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The coefficient of group IV(a) as one weighted integral: definitions and statements

The three photon lengths are ordered as `r M`, `M`, `(1 + r w) M` with `M = exp x`, `0 < r < 1` and
`0 < w < 1`; this box is the set of all ordered triangles.

* `weighted x r w`: the sum over the six assignments of the lengths to the three photons, with the
  vacuum polarization in each photon, and with the measure `dx dr dw`. It is written with the
  original kernels and loop integrals, so it can be continued to complex arguments;
* `closed x r w`: the same number in terms of six factors of the electron line, one function
  of dilogarithm type, logarithms and the integer table of `TableData`;
* `ratioIntegral`, `scaleIntegral`: the integrals over `w` and over `r` and `w`;
* `Grid`, `gridSum`: the trapezoid rule in `x` with rules of Gauss type in `r`, `log r` and
  `√(1 - w)`.

The propositions `WeightedIntegral`, `ClosedForm`, `AnalyticBounds`, `RuleError`, `NodeSum` are the
statements that together give the decimals (`decimals`). They are definitions of what has to be
proved, not theorems. All constants are parameters.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl (kernel loopFun a1EightSetIVa)
open QED.ThreeLoop (piHatTwo)

namespace QED.FourLoop.SetFourA.Num

/-! ### The weighted integrand -/

/-- The three ratios of the ordered lengths to the middle one. -/
noncomputable def ratioLen (r w : ℝ) : Fin 3 → ℝ := ![r, 1, 1 + r * w]

/-- The three ordered lengths at the logarithmic scale `x`. -/
noncomputable def sideLen (x r w : ℝ) (i : Fin 3) : ℝ := Real.exp x * ratioLen r w i

/-- The cosine `t` for which `Q₁² + 2 Q₁ Q₂ t + Q₂² = Q₃²`. -/
noncomputable def outerCos (Q₁ Q₂ Q₃ : ℝ) : ℝ := (Q₃ ^ 2 - Q₁ ^ 2 - Q₂ ^ 2) / (2 * Q₁ * Q₂)

/-- The sum of the twelve products of a kernel and a loop function, electron mass `1`, as a function
of the three lengths. -/
noncomputable def orderTerm (Q₁ Q₂ Q₃ : ℝ) : ℝ :=
  ∑ i, kernel Q₁ Q₂ (outerCos Q₁ Q₂ Q₃) 1 i * loopFun Q₁ Q₂ (outerCos Q₁ Q₂ Q₃) i

/-- The sum over the six assignments of three lengths to the three photons. -/
noncomputable def sixSum (Q : Fin 3 → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), orderTerm (Q (σ 0)) (Q (σ 1)) (Q (σ 2))

/-- The factor `δ` of the area: twice the area of the triangle is `M² r √δ / 2`. -/
def areaFactor (r w : ℝ) : ℝ := (1 - w ^ 2) * ((2 + r * w) ^ 2 - r ^ 2)

/-- The density of the measure `dx dr dw`, with the factor `1 / (24 π)` of the coefficient. -/
noncomputable def jacobian (x r w : ℝ) : ℝ :=
  r ^ 3 * Real.exp x ^ 8 * (1 + r * w) * √(areaFactor r w) / (48 * Real.pi)

/-- The sum of the vacuum polarizations in the three photons. -/
noncomputable def photonWeight (x r w : ℝ) : ℝ := ∑ i, piHatTwo (sideLen x r w i ^ 2)

/-- **The weighted integrand** with respect to `dx dr dw`. -/
noncomputable def weighted (x r w : ℝ) : ℝ :=
  jacobian x r w * sixSum (sideLen x r w) * photonWeight x r w

/-- The domain `x ∈ ℝ`, `0 < r < 1`, `0 < w < 1`. -/
def box : Set (ℝ × ℝ × ℝ) := univ ×ˢ Ioo 0 1 ×ˢ Ioo 0 1

/-- The integral over the angular variable `w`. -/
noncomputable def ratioIntegral (x r : ℝ) : ℝ := ∫ w in Ioo (0 : ℝ) 1, weighted x r w

/-- The integral over the shapes at a fixed scale. -/
noncomputable def scaleIntegral (x : ℝ) : ℝ := ∫ r in Ioo (0 : ℝ) 1, ratioIntegral x r

/-- **The coefficient is the integral of `weighted`**, which converges absolutely. -/
def WeightedIntegral : Prop :=
  IntegrableOn (fun p : ℝ × ℝ × ℝ => weighted p.1 p.2.1 p.2.2) box ∧
    a1EightSetIVa = ∫ p in box, weighted p.1 p.2.1 p.2.2 ∧
    Integrable scaleIntegral ∧ a1EightSetIVa = ∫ x, scaleIntegral x

/-- The integrand is measurable, for the integrals over slices. -/
def WeightedMeasurable : Prop :=
  Measurable fun p : ℝ × ℝ × ℝ => weighted p.1 p.2.1 p.2.2

/-! ### The closed form -/

/-- The function `Im Li₂ z + log |z| arg (1 - z)` at `z = v exp (i θ)`, `0 < v ≤ 1`, as an integral
along the ray. The angle is not restricted to `(0, π)`. -/
noncomputable def dilogAngle (v θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..v, -Real.log s * Real.sin θ / (1 - 2 * s * Real.cos θ + s ^ 2)

/-- The exponential `exp (-asinh (Q / 2))`. -/
noncomputable def decay (Q : ℝ) : ℝ := 2 / (Q + √(Q ^ 2 + 4))

/-- The bubble `∫₀¹ du / (1 + Q² u (1 - u))`. -/
noncomputable def bubble (Q : ℝ) : ℝ := -4 * Real.log (decay Q) / (Q * √(Q ^ 2 + 4))

/-- The vacuum polarization at `Q²`. -/
noncomputable def photonClosed (Q : ℝ) : ℝ :=
  -5 / 9 + 4 / (3 * Q ^ 2) + (Q ^ 2 + 4) * (Q ^ 2 - 2) * bubble Q / (6 * Q ^ 2)

/-- The cosine of the angle of the triangle opposite to the side `i`. -/
noncomputable def shapeCos (r w : ℝ) (i : Fin 3) : ℝ :=
  (ratioLen r w (i + 1) ^ 2 + ratioLen r w (i + 2) ^ 2 - ratioLen r w i ^ 2) /
    (2 * ratioLen r w (i + 1) * ratioLen r w (i + 2))

/-- The angle of the triangle opposite to the side `i`. -/
noncomputable def shapeAngle (r w : ℝ) (i : Fin 3) : ℝ := Real.arccos (shapeCos r w i)

/-- Twice the area of the triangle at the logarithmic scale `x`. -/
noncomputable def doubleArea (x r w : ℝ) : ℝ := Real.exp x ^ 2 * r * √(areaFactor r w) / 2

/-- The scalar triangle `∫ 1 / D` over `x, y > 0`, `x + y < 1`. -/
noncomputable def triangleClosed (x r w : ℝ) : ℝ :=
  (∑ i, (dilogAngle 1 (2 * shapeAngle r w i) -
    dilogAngle (decay (sideLen x r w i) ^ 2) (2 * shapeAngle r w i))) / doubleArea x r w

/-- The angle term of the two photons other than `i`. -/
noncomputable def angleClosed (x r w : ℝ) (i : Fin 3) : ℝ :=
  let z := decay (sideLen x r w (i + 1)) * decay (sideLen x r w (i + 2))
  Real.arctan (z * √(1 - shapeCos r w i ^ 2) / (1 + z * shapeCos r w i)) / doubleArea x r w

/-- The six factors of the electron line: `√(1 + 4 / Q_i²) - 1` and the three angle terms. -/
noncomputable def electronClosed (x r w : ℝ) : Fin 6 → ℝ :=
  ![2 * decay (sideLen x r w 0) / sideLen x r w 0, 2 * decay (sideLen x r w 1) / sideLen x r w 1,
    2 * decay (sideLen x r w 2) / sideLen x r w 2, angleClosed x r w 0, angleClosed x r w 1,
    angleClosed x r w 2]

/-- The five functions of the loop, without common powers of the scale. The rational term of the
last three rows has one more power of `M²`. -/
noncomputable def loopClosed (x r w : ℝ) (i : Fin 6) : Fin 5 → ℝ :=
  ![triangleClosed x r w, bubble (sideLen x r w 0) / r ^ 2, bubble (sideLen x r w 1),
    bubble (sideLen x r w 2) / (1 + r * w) ^ 2,
    (if (i : ℕ) < 3 then 1 else Real.exp x ^ 2) / (r * (1 + r * w)) ^ 2]

/-- The value of a list of terms. -/
def evalTerms (p : Terms) (r h : ℝ) : ℝ :=
  (p.map fun t => (t.2.2 : ℝ) * r ^ t.1 * h ^ t.2.1).sum

/-- The value of an entry of the table: a polynomial in `s = M²`. -/
def evalEntry (p : List Terms) (r h s : ℝ) : ℝ := p.foldr (fun c v => evalTerms c r h + s * v) 0

/-- The table between the electron line and the loop. -/
noncomputable def tableSum (x r w : ℝ) : ℝ :=
  ∑ i, ∑ j, electronClosed x r w i *
    evalEntry (table i j) r (w * (2 + r * w)) (Real.exp x ^ 2) * loopClosed x r w i j

/-- The factor of the table. -/
noncomputable def tableFactor (x r w : ℝ) : ℝ :=
  Real.exp x ^ 2 / (48 * Real.pi * r * (1 + r * w) * areaFactor r w * √(areaFactor r w) *
    (areaFactor r w + (Real.exp x * (1 + r * w)) ^ 2) ^ 2)

/-- **The closed form of the integrand.** -/
noncomputable def closed (x r w : ℝ) : ℝ :=
  tableFactor x r w * tableSum x r w * ∑ i, photonClosed (sideLen x r w i)

/-- **The integrand is equal to its closed form.** -/
def ClosedForm : Prop :=
  ∀ x r w : ℝ, r ∈ Ioo 0 1 → w ∈ Ioo 0 1 → weighted x r w = closed x r w

/-! ### The bounds -/

/-- The integrand in the angular variable `y = √(1 - w)`, with respect to `dx dr dy`. -/
noncomputable def edge (x r y : ℝ) : ℝ := 2 * y * weighted x r (1 - y ^ 2)

/-- One plus the positive part of the logarithm of the scale. -/
noncomputable def logGrowth (x : ℝ) : ℝ := 1 + max 0 x

/-- The closed ellipse with foci `a, b` and parameter `ρ > 1`: the image of the circle of radius `ρ`
under the Joukowski map of the interval, with its interior. -/
def ellipse (a b ρ : ℝ) : Set ℂ := {z | ‖z - a‖ + ‖z - b‖ ≤ (b - a) * (ρ + ρ⁻¹) / 2}

/-- The function `f` on the set `S` of real numbers has a continuation to the closed set `U`,
analytic inside and bounded by `C`. -/
def ContinuesTo (f : ℝ → ℝ) (S : Set ℝ) (U : Set ℂ) (C : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (interior U) ∧ (∀ t ∈ S, F t = (f t : ℂ)) ∧ ∀ z ∈ U, ‖F z‖ ≤ C

/-- The constants of the error bounds. -/
structure BoundData where
  /-- The half width of the strip in `x = log M`. -/
  stripWidth : ℝ
  /-- The constant of the bound in the strip. -/
  stripConst : ℝ
  /-- The parameter of the ellipse for the interval `[0, a]` of the ratio `r`. -/
  coreEllipse : ℝ
  /-- The constant of the bound on this ellipse. -/
  coreConst : ℝ
  /-- The small semiaxis of the ellipses in `-log r`. -/
  longWidth : ℝ
  /-- The constant of the bound on these ellipses. -/
  longConst : ℝ
  /-- The parameter of the ellipse for `y ∈ [-1, 1]`. -/
  fullEllipse : ℝ
  /-- The parameter of the ellipses for the short intervals of `y`. -/
  panelEllipse : ℝ
  /-- The constant of the bounds in `y`. -/
  edgeConst : ℝ
  /-- The largest `x` for which the bound at small scales is used. -/
  lowEnd : ℝ
  /-- The exponent of the bound at small scales. -/
  lowRate : ℝ
  /-- The constant of the bound at small scales. -/
  lowConst : ℝ
  /-- The smallest `x` for which the bound at large scales is used. -/
  highEnd : ℝ
  /-- The constant of the bound at large scales. -/
  highConst : ℝ
  /-- The constant of the bound of the integrand itself. -/
  realConst : ℝ

variable (c : BoundData)

/-- A bound of the integrand on the box, for the integrability of the slices. -/
def RealBound : Prop :=
  ∀ x r w : ℝ, r ∈ Ioo 0 1 → w ∈ Ioo 0 1 → |weighted x r w| ≤
    c.realConst * logGrowth x ^ 2 * min (Real.exp (2 * x)) (1 / (1 + r ^ 2 * Real.exp (2 * x)))

/-- The continuation in `x = log M` to a strip, after the integration over the shapes. -/
def StripBound : Prop :=
  ∃ G : ℂ → ℂ, DiffContOnCl ℂ G {z | |z.im| < c.stripWidth} ∧
    (∀ x : ℝ, G x = (scaleIntegral x : ℂ)) ∧ ∀ z : ℂ, |z.im| ≤ c.stripWidth →
      ‖G z‖ ≤ c.stripConst * logGrowth z.re ^ 2 *
        min (Real.exp (2 * z.re)) (2 * Real.exp (-z.re))

/-- The continuation in the ratio near `r = 0`, after the integration over `w`. -/
def CoreBound : Prop :=
  ∀ x a : ℝ, 0 < a → a ≤ 1 → a * Real.exp x ≤ 1 →
    ContinuesTo (ratioIntegral x) (Ioo 0 a) (ellipse 0 a c.coreEllipse)
      (c.coreConst * logGrowth x ^ 2)

/-- The continuation in `u = -log r` on `[0, B]`, after the integration over `w`. The parameter
`ρ` belongs to the ellipse with the small semiaxis `longWidth`. -/
def LongBound : Prop :=
  ∀ x B : ℝ, 0 ≤ x → 6 ≤ B →
    ContinuesTo (fun u => Real.exp (-u) * ratioIntegral x (Real.exp (-u))) (Ioo 0 B)
      (ellipse 0 B (Real.exp (Real.arsinh (2 * c.longWidth / B))))
      (c.longConst * logGrowth x ^ 2 * Real.exp (-x))

/-- The bound in `y` on an interval with the upper end `t`. -/
noncomputable def edgeMajorant (x r t : ℝ) : ℝ :=
  c.edgeConst * logGrowth x ^ 2 * min 1 (Real.exp x) ^ 4 * t ^ 2 / (1 + r ^ 2 * Real.exp (2 * x))

/-- The three continuations in `y = √(1 - w)` at real scale and ratio: on `[-1, 1]` as an even
function for `M ≥ 4`; on `[t / 5, t]`; on `[0, t]` for `t ≤ 4 M / 5`. -/
def EdgeBound : Prop :=
  ∀ x r : ℝ, r ∈ Ioo 0 1 →
    (4 ≤ Real.exp x → ContinuesTo (fun y => edge x r |y|) (Ioo (-1) 1)
      (ellipse (-1) 1 c.fullEllipse) (edgeMajorant c x r 1)) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuesTo (edge x r) (Ioo (t / 5) t) (ellipse (t / 5) t c.panelEllipse)
        (edgeMajorant c x r t) ∧
      (5 * t ≤ 4 * Real.exp x → ContinuesTo (edge x r) (Ioo 0 t) (ellipse 0 t c.panelEllipse)
        (edgeMajorant c x r t))

/-- The two bounds at real scales. -/
def TailBound : Prop :=
  (∀ x ≤ c.lowEnd, |scaleIntegral x| ≤ c.lowConst * Real.exp (c.lowRate * x)) ∧
    ∀ x ≥ c.highEnd, |scaleIntegral x| ≤ c.highConst * (1 + x) ^ 3 * Real.exp (-2 * x)

/-- **All bounds of the integrand** which the error of the rule needs. -/
structure AnalyticBounds : Prop where
  /-- The integrand itself. -/
  real : RealBound c
  /-- The strip in the logarithm of the scale. -/
  strip : StripBound c
  /-- The ellipse in the ratio near zero. -/
  core : CoreBound c
  /-- The ellipses in the logarithm of the ratio. -/
  long : LongBound c
  /-- The ellipses in the angular variable. -/
  edge : EdgeBound c
  /-- The tails. -/
  tail : TailBound c

/-! ### The rule -/

/-- A rule on `[-1, 1]` for the order `n`: positive weights, and the Chebyshev polynomials of degree
less than `2 n` are integrated with an error of at most `defect`. The number of nodes is free. An
exact Gauss rule has defect `0`; a rule with rational nodes and weights has a small one. -/
structure IsRule (n : ℕ) {m : ℕ} (node weight : Fin m → ℝ) (defect : ℝ) : Prop where
  /-- The nodes are inside of the interval. -/
  mem : ∀ i, node i ∈ Ioo (-1) 1
  /-- The weights are positive. -/
  pos : ∀ i, 0 < weight i
  /-- The defect. -/
  near : ∀ k < 2 * n, |∑ i, weight i * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (node i) -
    ∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t| ≤ defect

/-- Nodes and weights on `[-1, 1]` for each order, as data. -/
structure RuleFamily where
  /-- The number of nodes for an order. -/
  size : ℕ → ℕ
  /-- The nodes. -/
  node : ∀ n, Fin (size n) → ℝ
  /-- The weights. -/
  weight : ∀ n, Fin (size n) → ℝ

/-- The rule of order `n` on the interval `[a, b]`. -/
noncomputable def RuleFamily.apply (R : RuleFamily) (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, (b - a) / 2 * R.weight n i * f (a + (b - a) / 2 * (1 + R.node n i))

/-- An interval of the variable `y`. -/
inductive Panel where
  /-- The interval `[0, 1]`, by the positive half of the rule on `[-1, 1]`. -/
  | full
  /-- The interval `[5⁻ᵖ⁻¹, 5⁻ᵖ]`. -/
  | step (p : ℕ)
  /-- The interval `[0, 5⁻ᵖ]`. -/
  | last (p : ℕ)
deriving DecidableEq

/-- The rule in the shapes at one scale: order `core` for `0 < r < exp (-cut)`, order `long` for
`0 < -log r < cut`, and an order for each interval of `y`; on `[-1, 1]` twice this order is used. -/
structure ShapeRule where
  /-- The logarithm of the smallest ratio of the logarithmic part. -/
  cut : ℕ
  /-- The order in the ratio near zero. -/
  core : ℕ
  /-- The order in the logarithm of the ratio. -/
  long : ℕ
  /-- The intervals of the angular variable, each with its order. -/
  panels : List (Panel × ℕ)

/-- The grid: scales `x = k h` for `-K ≤ k ≤ J` and a rule in the shapes for each of them. -/
structure Grid where
  /-- The step in `x = log M`. -/
  step : ℚ
  /-- The number of steps to the left. -/
  left : ℕ
  /-- The number of steps to the right. -/
  right : ℕ
  /-- The rule in the shapes. -/
  shape : ℤ → ShapeRule

/-- The orders which a rule in the shapes uses. -/
def ShapeRule.orders (s : ShapeRule) : List ℕ :=
  s.core :: s.long :: s.panels.map fun p => if p.1 = .full then 2 * p.2 else p.2

/-- The rules for all orders of the grid have at most this defect. -/
def RuleFamily.Fits (R : RuleFamily) (g : Grid) (defect : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc (-(g.left : ℤ)) g.right, ∀ n ∈ (g.shape k).orders,
    IsRule n (R.node n) (R.weight n) defect

/-- The sum over the nodes of one interval of `y`. -/
noncomputable def panelSum (R : RuleFamily) (n : ℕ) (x r : ℝ) : Panel → ℝ
  | .full => R.apply (2 * n) (-1) 1 (fun y => edge x r |y|) / 2
  | .step p => R.apply n ((1 / 5) ^ (p + 1)) ((1 / 5) ^ p) (edge x r)
  | .last p => R.apply n 0 ((1 / 5) ^ p) (edge x r)

/-- The sum over the nodes in the angular variable. -/
noncomputable def angularSum (R : RuleFamily) (s : ShapeRule) (x r : ℝ) : ℝ :=
  (s.panels.map fun p => panelSum R p.2 x r p.1).sum

/-- The sum over the shapes at one scale. -/
noncomputable def shapeSum (R : RuleFamily) (s : ShapeRule) (x : ℝ) : ℝ :=
  R.apply s.core 0 (Real.exp (-s.cut)) (angularSum R s x) +
    R.apply s.long 0 s.cut fun u => Real.exp (-u) * angularSum R s x (Real.exp (-u))

/-- **The finite sum.** -/
noncomputable def gridSum (R : RuleFamily) (g : Grid) : ℝ :=
  g.step * ∑ k ∈ Finset.Icc (-(g.left : ℤ)) g.right, shapeSum R (g.shape k) (k * g.step)

/-! ### The conclusion -/

/-- The error of the rule is at most `ε`. -/
def RuleError (R : RuleFamily) (g : Grid) (ε : ℝ) : Prop := |a1EightSetIVa - gridSum R g| ≤ ε

/-- The finite sum is within `ε` of `v`. -/
def NodeSum (R : RuleFamily) (g : Grid) (v ε : ℝ) : Prop := |gridSum R g - v| ≤ ε

/-- The decimals from the error of the rule and the value of the finite sum. -/
theorem decimals {R : RuleFamily} {g : Grid} {v ε₁ ε₂ : ℝ} (h₁ : RuleError R g ε₁)
    (h₂ : NodeSum R g v ε₂) : |a1EightSetIVa - v| ≤ ε₁ + ε₂ :=
  (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end QED.FourLoop.SetFourA.Num

end
