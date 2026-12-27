/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.PathBound

/-!
# Group IV(b): the products of powers that bound the integrand

Each product of the subtracted loop is bounded by products of functions of the single lines, with
few different exponents.

* `ElecWeight`: the properties of the bound of an electron propagator, which hold for real momenta
  and on the path;
* `model`: the product of the bounds of the lines, with a small additional growth `slack`;
* `outerPows`: the powers of the two outer photon momenta in the numerator; `loopPows`,
  `massPows`: the powers of the lines of the closed loop and of the additional line;
* `LineBounds`: what has to be known about the single lines.

These are definitions only.
-/

@[expose] public section

open MeasureTheory QED.DimReg

namespace QED.FourLoop.LoopB.Link

/-- The exponent above which a power of the photon and the electron with the same momentum is
integrable at zero, if the numerator has the power `n`. -/
noncomputable def need (n : ℕ) : ℝ := max ((3 - n) / 4) ((4 - n) / 5)

/-- **The properties of the bound of an electron propagator** as a function of the momentum of the
photon. -/
structure ElecWeight (e : (Fin 4 → ℝ) → ℝ) : Prop where
  measurable : Measurable e
  nonneg : ∀ v, 0 ≤ e v
  large : ∃ C, ∀ v, 1 ≤ ‖v‖ → e v ≤ C * ‖v‖ ^ (-2 : ℤ)
  small : ∀ n : ℕ, n ≤ 3 → ∀ θ, need n < θ →
    IntegrableOn (fun v : Fin 4 → ℝ => (‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * e v) ^ θ⁻¹) {v | ‖v‖ < 1}

/-- The additional growth of each line. -/
noncomputable def slack : ℝ := 1 / 100

/-- The factor of an outer photon and the electron with the same momentum, with the power `n` in
the numerator. -/
noncomputable def outerFac (e : (Fin 4 → ℝ) → ℝ) (n : ℕ) (v : Fin 4 → ℝ) : ℝ :=
  ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * e v * (1 + ‖v‖) ^ slack

/-- The factor of a massive line with the power `u`. -/
noncomputable def loopFac (u : ℕ) (v : Fin 4 → ℝ) : ℝ :=
  if u = 0 then 1 else (1 + ‖v‖) ^ (slack - u)

/-- **The product of the bounds of the lines** for the powers `a`, `b` of the outer momenta in the
numerator and the powers `u` of the lines `6, …, 11`. The inner photon, line `3`, is there if `ph`
holds. -/
noncomputable def model (e : (Fin 4 → ℝ) → ℝ) (E : Fin 3) (a b : ℕ) (ph : Bool) (u : Fin 6 → ℕ)
    (k : Fin 4 → Fin 4 → ℝ) : ℝ :=
  outerFac e a (lineMom E 0 k) * ‖lineMom E 1 k‖ ^ (-2 : ℤ) * outerFac e b (lineMom E 2 k) *
    (if ph then ‖lineMom E 3 k‖ ^ (-2 : ℤ) * (1 + ‖lineMom E 3 k‖) ^ slack else 1) *
      ∏ i : Fin 6, loopFac (u i) (lineMom E (Fin.natAdd 6 i) k)

/-! ### The powers that occur -/

/-- The powers of the outer momenta `k₀`, `k₁` in the numerators, for the arrangement `E`. -/
def outerPows : Fin 3 → List (ℕ × ℕ)
  | 0 => [(0, 1), (1, 0), (1, 1), (2, 0)]
  | 1 => [(0, 1), (1, 0), (1, 1), (2, 0)]
  | 2 => [(0, 1), (0, 2), (1, 0), (1, 1)]

/-- The powers of the lines `6, …, 11` in the products of the subtracted loop. -/
def loopPows : Fin 3 → List (Fin 6 → ℕ)
  | 0 =>
      [![0, 1, 0, 1, 3, 2], ![0, 1, 0, 2, 2, 2], ![0, 1, 0, 3, 1, 2], ![0, 1, 1, 1, 3, 1],
      ![0, 1, 1, 2, 2, 1], ![0, 1, 1, 3, 1, 1], ![1, 0, 1, 0, 3, 2], ![1, 0, 1, 1, 2, 2],
      ![1, 0, 1, 2, 1, 2], ![1, 1, 0, 1, 2, 2], ![1, 1, 0, 2, 1, 2], ![1, 1, 1, 1, 2, 1],
      ![1, 1, 1, 2, 1, 1], ![1, 1, 2, 1, 2, 0], ![1, 1, 2, 2, 1, 0], ![1, 1, 3, 1, 1, 0],
      ![1, 2, 0, 1, 2, 1], ![1, 2, 0, 2, 1, 1], ![1, 2, 1, 1, 2, 0], ![1, 2, 1, 2, 1, 0],
      ![1, 2, 2, 1, 1, 0], ![1, 3, 1, 1, 1, 0], ![2, 0, 1, 0, 2, 2], ![2, 0, 1, 1, 1, 2],
      ![2, 1, 0, 1, 1, 2], ![2, 1, 1, 1, 1, 1], ![2, 1, 2, 1, 1, 0], ![2, 2, 0, 1, 1, 1],
      ![2, 2, 1, 1, 1, 0], ![2, 3, 0, 1, 1, 0], ![3, 0, 1, 0, 1, 2]]
  | 1 =>
      [![1, 0, 1, 0, 3, 2], ![1, 0, 1, 1, 3, 1], ![1, 1, 0, 1, 2, 2], ![1, 1, 1, 0, 2, 2],
      ![1, 1, 1, 1, 2, 1], ![1, 1, 1, 2, 2, 0], ![1, 1, 1, 3, 1, 0], ![1, 1, 2, 0, 2, 1],
      ![1, 1, 2, 1, 2, 0], ![1, 1, 2, 2, 1, 0], ![1, 1, 3, 1, 1, 0], ![1, 2, 0, 1, 1, 2],
      ![1, 2, 1, 0, 1, 2], ![1, 2, 1, 1, 1, 1], ![1, 2, 1, 2, 1, 0], ![1, 2, 2, 0, 1, 1],
      ![1, 2, 2, 1, 1, 0], ![1, 2, 3, 0, 1, 0], ![1, 3, 0, 1, 0, 2], ![2, 0, 1, 0, 2, 2],
      ![2, 0, 1, 1, 2, 1], ![2, 1, 0, 1, 1, 2], ![2, 1, 1, 0, 1, 2], ![2, 1, 1, 1, 1, 1],
      ![2, 1, 1, 2, 1, 0], ![2, 1, 2, 0, 1, 1], ![2, 1, 2, 1, 1, 0], ![2, 2, 0, 1, 0, 2],
      ![3, 0, 1, 0, 1, 2], ![3, 0, 1, 1, 1, 1], ![3, 1, 0, 1, 0, 2]]
  | 2 =>
      [![0, 1, 0, 1, 3, 2], ![0, 1, 0, 2, 2, 2], ![0, 1, 0, 3, 1, 2], ![1, 0, 1, 0, 3, 2],
      ![1, 0, 1, 1, 2, 2], ![1, 0, 1, 2, 1, 2], ![1, 0, 2, 1, 2, 1], ![1, 0, 2, 2, 1, 1],
      ![1, 0, 3, 2, 1, 0], ![1, 1, 0, 1, 2, 2], ![1, 1, 0, 2, 1, 2], ![1, 1, 1, 0, 3, 1],
      ![1, 1, 1, 1, 2, 1], ![1, 1, 1, 2, 1, 1], ![1, 1, 2, 1, 2, 0], ![1, 1, 2, 2, 1, 0],
      ![1, 1, 3, 1, 1, 0], ![1, 2, 1, 1, 2, 0], ![1, 2, 1, 2, 1, 0], ![1, 2, 2, 1, 1, 0],
      ![1, 3, 1, 1, 1, 0], ![2, 0, 1, 0, 2, 2], ![2, 0, 1, 1, 1, 2], ![2, 0, 2, 1, 1, 1],
      ![2, 1, 0, 1, 1, 2], ![2, 1, 1, 0, 2, 1], ![2, 1, 1, 1, 1, 1], ![2, 1, 2, 1, 1, 0],
      ![2, 2, 1, 1, 1, 0], ![3, 0, 1, 0, 1, 2], ![3, 1, 1, 0, 1, 1]]

/-- The powers of the lines `6, …, 11` in the loop with a mass insertion, for the arrangement
`0`. -/
def massPows : List (Fin 6 → ℕ) :=
  [![1, 0, 0, 1, 4, 6], ![1, 0, 0, 2, 3, 6], ![1, 0, 0, 3, 2, 6], ![1, 0, 0, 4, 1, 6],
  ![2, 0, 0, 1, 3, 6], ![2, 0, 0, 2, 2, 6], ![2, 0, 0, 3, 1, 6], ![3, 0, 0, 1, 2, 6],
  ![3, 0, 0, 2, 1, 6], ![4, 0, 0, 1, 1, 6]]

/-- The powers that occur. -/
def IsPattern (E : Fin 3) (a b : ℕ) (ph : Bool) (u : Fin 6 → ℕ) : Prop :=
  (a, b) ∈ outerPows E ∧ if ph then u ∈ loopPows E else E = 0 ∧ u ∈ massPows

/-! ### The bounds of the single lines -/

/-- The square of the length of the momentum of the line `h`, with the additional component. -/
noncomputable def lineSq (E : Fin 3) (h : Fin 12) (x : Point) : ℝ :=
  ∑ μ, lineMom E h x.1 μ ^ 2 + (lineCoef E h 2 * x.2) ^ 2

/-- **The bounds of the single lines** by `C`, for the loop mass `M`: `R h x` is a lower bound of
the line `h`, `e` the bound of the electrons, and the energies are moved by `σ`. -/
structure LineBounds (C : ℝ) (E : Fin 3) (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ)
    (e : (Fin 4 → ℝ) → ℝ) (R : Fin 12 → Point → ℝ) (x : Point) : Prop where
  photon : ∀ h : Fin 12, h.val < 4 → lineSq E h x ≤ C * R h x
  electron : (R 4 x)⁻¹ ≤ C * e (lineMom E 0 x.1) ∧ (R 5 x)⁻¹ ≤ C * e (lineMom E 2 x.1)
  loop : ∀ h : Fin 12, 6 ≤ h.val → 1 + lineSq E h x ≤ C * R h x
  pos : ∀ h, 0 < R h x
  outer : ∀ h : Fin 12, h.val < 4 → ∑ μ, ‖lineVal σ E h x μ‖ ^ 2 ≤ C * lineSq E h x
  inner : ∀ h : Fin 12, 6 ≤ h.val → ∑ μ, ‖lineVal σ E h x μ‖ ^ 2 ≤ C * (1 + lineSq E h x)

end QED.FourLoop.LoopB.Link

end
