/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRedStatements
public import QED.TotalProof.LblTriBasic

/-!
# The parts of the certificate for the 12-term formula

With `s₁ = Q₁²`, `s₂ = Q₂²`, `g = -Q₁ Q₂ t`, `s₃ = s₁ + s₂ - 2 g`:

* `LoopStdForm`: every loop function is the triangle integral of an integrand with the single
  denominator `denA s₃ s₁ s₂ x y`;
* `KernelSplit`: every electron kernel is a combination of the four functions `angleTerm`, `partA`,
  `partB`, `partO`, with coefficients that do not contain the electron mass;
* `StartSplit`: the same for the averaged integrand `startAvg`;
* `CertZero`: the three combinations of the coefficients integrate to zero over the triangle.

These are definitions only.
-/

@[expose] public section

open MeasureTheory

namespace QED.TotalProof.Lbl

/-! ### The four functions of the electron line -/

/-- `((σ₁ - 1) - 2 Q₂² X) / m²`. -/
noncomputable def partA (Q₁ Q₂ t m : ℝ) : ℝ :=
  ((root Q₁ m - 1) - 2 * Q₂ ^ 2 * angleTerm Q₁ Q₂ t m) / m ^ 2

/-- `((σ₂ - 1) - 2 Q₁² X) / m²`. -/
noncomputable def partB (Q₁ Q₂ t m : ℝ) : ℝ :=
  ((root Q₂ m - 1) - 2 * Q₁ ^ 2 * angleTerm Q₁ Q₂ t m) / m ^ 2

/-- `1 - Q₁² Q₂² X / m²`. -/
noncomputable def partO (Q₁ Q₂ t m : ℝ) : ℝ :=
  1 - Q₁ ^ 2 * Q₂ ^ 2 * angleTerm Q₁ Q₂ t m / m ^ 2

/-! ### Loop integrands and coefficients (generated) -/

/-- The twelve loop integrands with the single denominator `denA s₃ s₁ s₂ x y`. -/
noncomputable def loopStd (s₁ s₂ s₃ x y : ℝ) : Fin 12 → ℝ :=
  ![
    -16 * x * y / denA s₃ s₁ s₂ x y ^ 2 + -16 * x * (1 - 2 * x) / (s₂ * denA s₃ s₁ s₂ x y),
    -16 * (1 - x - y) * y / denA s₃ s₁ s₂ x y ^ 2 + -16 * x * (1 - 2 * x) / (s₂ * denA s₃ s₁ s₂
      x y),
    -32 * x * y * (1 - 2 * x) * (x + y) * (1 - x - y) ^ 2 * (s₁ - s₂ + s₃) / denA s₃ s₁ s₂ x y ^
      3 + -32 * (1 - x) * x * (x + y) * (1 - x - y) / denA s₃ s₁ s₂ x y ^ 2 + -32 * y * (1 - 2 *
      y) / (s₁ * denA s₃ s₁ s₂ x y),
    -32 * (1 - x - y) * y * (1 - 2 * (1 - x - y)) * ((1 - x - y) + y) * x ^ 2 * (s₁ - s₃ + s₂) /
      denA s₃ s₁ s₂ x y ^ 3 + -32 * (1 - (1 - x - y)) * (1 - x - y) * ((1 - x - y) + y) * x /
      denA s₃ s₁ s₂ x y ^ 2 + -32 * y * (1 - 2 * y) / (s₁ * denA s₃ s₁ s₂ x y),
    -64 * x * (1 - x - y) ^ 2 * y * (1 - 2 * x) * (1 - (1 - x - y)) / denA s₃ s₁ s₂ x y ^ 3,
    -64 * y * x ^ 2 * (1 - x - y) * (1 - 2 * y) * (1 - x) / denA s₃ s₁ s₂ x y ^ 3,
    -64 * (1 - x - y) * x ^ 2 * y * (1 - 2 * (1 - x - y)) * (1 - x) / denA s₃ s₁ s₂ x y ^ 3,
    -32 * (1 - x - y) * x ^ 2 * (1 - 2 * x) / (s₂ * denA s₃ s₁ s₂ x y ^ 2),
    -32 * x * y ^ 2 * (1 - 2 * y) / (s₁ * denA s₃ s₁ s₂ x y ^ 2),
    64 * x * (1 - x - y) * y * ((2 * x - 1) * (1 - x - y) ^ 2 + x * (1 - x - y) * (2 * x - 3) +
      x * (1 - x) + (1 - x - y)) / denA s₃ s₁ s₂ x y ^ 3,
    16 * y * x * ((1 - x - y) - y) * (1 - 2 * y) / (s₁ * denA s₃ s₁ s₂ x y ^ 2) + 16 * y * (1 -
      2 * y) / (s₁ * s₁ * denA s₃ s₁ s₂ x y),
    -16 * y * (1 - x - y) * (x - y) * (1 - 2 * y) / (s₁ * denA s₃ s₁ s₂ x y ^ 2) + -16 * x * (1
      - 2 * x) / (s₁ * s₂ * denA s₃ s₁ s₂ x y)]

/-- The coefficients of `angleTerm` in the twelve kernels; `g = -Q₁ Q₂ t`. -/
noncomputable def certX (s₁ s₂ g : ℝ) : Fin 12 → ℝ :=
  ![
    (8 * (g ^ 2 - s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (16 * (g ^ 2 - s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (8 * g) / (s₁ * s₂),
    (-16 * (g - s₁)) / (s₁ * (s₁ + s₂ - 2 * g)),
    (-8 * g * (g ^ 2 - 4 * g * s₁ + 2 * s₁ ^ 2 + s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (8 * (g - s₁) * (g ^ 2 - 4 * g * s₂ + s₁ * s₂ + 2 * s₂ ^ 2)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (8 * (g - s₁) * (g ^ 2 + s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (-16 * g * (g - s₁)) / (s₂ * (s₁ + s₂ - 2 * g)),
    (8 * (g - s₁) * (g - s₂)) / (s₁ * s₂),
    (8 * (g ^ 2 - s₁ * s₂) * (g - s₁ - s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (8 * (2 * g - s₂) * (g ^ 2 - 4 * g * s₁ + 2 * s₁ ^ 2 + s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 *
      g)),
    (-4 * (g ^ 2 + s₁ * s₂) * (s₁ - s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g))]

/-- The coefficients of `partA` in the twelve kernels; `g = -Q₁ Q₂ t`. -/
noncomputable def certA (s₁ s₂ g : ℝ) : Fin 12 → ℝ :=
  ![
    (-2 * (g - s₂)) / (s₂ * (s₁ + s₂ - 2 * g)),
    (4 * (g ^ 2 - s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (3 * g - s₁ - 2 * s₂) / (s₂ * (s₁ + s₂ - 2 * g)),
    (2 * g * (2 * g - 3 * s₁)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (g ^ 2 - 4 * g * s₁ - g * s₂ + 2 * s₁ ^ 2 + 2 * s₁ * s₂) / (s₂ * (s₁ + s₂ - 2 * g)),
    ((g - s₂) * (4 * g ^ 2 - 11 * g * s₁ + 5 * s₁ ^ 2 + 2 * s₁ * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2
      * g)),
    (-5 * g ^ 2 + 5 * g * s₁ + g * s₂ + s₁ * s₂) / (s₂ * (s₁ + s₂ - 2 * g)),
    (-2 * (2 * g ^ 2 - 3 * g * s₁ + s₁ ^ 2 + s₁ * s₂)) / (s₂ * (s₁ + s₂ - 2 * g)),
    (-2 * g + s₁ + s₂) / (s₂),
    (-(g - s₂) * (g - s₁ - s₂)) / (s₂ * (s₁ + s₂ - 2 * g)),
    (4 * g ^ 3 - 12 * g ^ 2 * s₁ + 14 * g * s₁ ^ 2 + 3 * g * s₁ * s₂ - 4 * s₁ ^ 3 - 4 * s₁ ^ 2 *
      s₂ - s₁ * s₂ ^ 2) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (4 * g ^ 3 - 2 * g ^ 2 * s₁ + 3 * g * s₁ ^ 2 - 5 * g * s₁ * s₂ + 3 * s₁ ^ 2 * s₂ + s₁ * s₂ ^
      2) / (2 * s₁ * s₂ * (s₁ + s₂ - 2 * g))]

/-- The coefficients of `partB` in the twelve kernels; `g = -Q₁ Q₂ t`. -/
noncomputable def certB (s₁ s₂ g : ℝ) : Fin 12 → ℝ :=
  ![
    (-2 * (g - s₁)) / (s₁ * (s₁ + s₂ - 2 * g)),
    0,
    (3 * g - 2 * s₁ - s₂) / (s₁ * (s₁ + s₂ - 2 * g)),
    (-2 * (2 * g - 2 * s₁ - s₂)) / (s₁ * (s₁ + s₂ - 2 * g)),
    ((g - s₁) * (3 * g - 2 * s₁)) / (s₁ * (s₁ + s₂ - 2 * g)),
    (6 * g ^ 3 - 4 * g ^ 2 * s₁ - 13 * g ^ 2 * s₂ + 6 * g * s₁ * s₂ + 10 * g * s₂ ^ 2 + s₁ ^ 2 *
      s₂ - 4 * s₁ * s₂ ^ 2 - 2 * s₂ ^ 3) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (6 * g ^ 3 - 4 * g ^ 2 * s₁ - 3 * g ^ 2 * s₂ - 2 * g * s₁ * s₂ + s₁ ^ 2 * s₂) / (s₁ * s₂ *
      (s₁ + s₂ - 2 * g)),
    (2 * (2 * g ^ 3 - 2 * g ^ 2 * s₁ + 2 * g * s₁ * s₂ - s₁ ^ 2 * s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2
      * g)),
    (-2 * g + s₁ + s₂) / (s₁),
    (-(g - s₁) * (g - s₁ - s₂)) / (s₁ * (s₁ + s₂ - 2 * g)),
    ((g - s₁) * (4 * g ^ 2 - 10 * g * s₂ + 4 * s₁ * s₂ + 3 * s₂ ^ 2)) / (s₁ * s₂ * (s₁ + s₂ - 2
      * g)),
    (-4 * g ^ 3 + 2 * g ^ 2 * s₂ + 5 * g * s₁ * s₂ - 3 * g * s₂ ^ 2 - s₁ ^ 2 * s₂ - 3 * s₁ * s₂
      ^ 2) / (2 * s₁ * s₂ * (s₁ + s₂ - 2 * g))]

/-- The coefficients of `partO` in the twelve kernels; `g = -Q₁ Q₂ t`. -/
noncomputable def certO (s₁ s₂ g : ℝ) : Fin 12 → ℝ :=
  ![
    0,
    0,
    (2) / (s₁ * s₂),
    (4 * (g - s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (-4 * (g - s₁) ^ 2) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (-4 * (g - s₂) ^ 3) / (s₁ * s₂ ^ 2 * (s₁ + s₂ - 2 * g)),
    (-4 * g ^ 2 * (g - s₂)) / (s₁ * s₂ ^ 2 * (s₁ + s₂ - 2 * g)),
    (-4 * (g - s₁)) / (s₂ * (s₁ + s₂ - 2 * g)),
    (2 * (2 * g - s₁ - s₂)) / (s₁ * s₂),
    0,
    (4 * (g - s₁) * (3 * g - 2 * s₁ - s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g)),
    (-2 * g * (s₁ - s₂)) / (s₁ * s₂ * (s₁ + s₂ - 2 * g))]

/-! ### The averaged integrand -/

/-- The coefficient of `τ₁ ^ i τ₃ ^ j` in the contracted integrand. The coefficient of degree zero is
divided by `m²`; the others do not contain the mass. -/
noncomputable def startCoef (i j : ℕ) (s₁ s₂ g x y : ℝ) : ℝ :=
  startSum (fun a b => if a = i ∧ b = j then 1 else 0) ![s₁, s₂, g, 1, x, y]
    (denA (s₁ + s₂ - 2 * g) s₁ s₂ x y)

/-- The coefficient of `partA` in the averaged integrand. -/
noncomputable def startA (s₁ s₂ g x y : ℝ) : ℝ :=
  startCoef 0 1 s₁ s₂ g x y / 4 - (g + s₂) * startCoef 0 2 s₁ s₂ g x y / 8 -
    s₁ * startCoef 1 1 s₁ s₂ g x y / 8

/-- The coefficient of `partB` in the averaged integrand. -/
noncomputable def startB (s₁ s₂ g x y : ℝ) : ℝ :=
  startCoef 1 0 s₁ s₂ g x y / 4 - (g + s₁) * startCoef 2 0 s₁ s₂ g x y / 8 -
    s₂ * startCoef 1 1 s₁ s₂ g x y / 8

/-- The coefficient of `partO` in the averaged integrand. -/
noncomputable def startO (s₁ s₂ g x y : ℝ) : ℝ :=
  g * startCoef 2 0 s₁ s₂ g x y / (4 * s₂) + g * startCoef 0 2 s₁ s₂ g x y / (4 * s₁) +
    startCoef 1 1 s₁ s₂ g x y / 4

/-- `16 Q₁² Q₂² Q₃²` times the sum of the coefficients `c` with the loop integrands. -/
noncomputable def stdSum (c : ℝ → ℝ → ℝ → Fin 12 → ℝ) (s₁ s₂ g x y : ℝ) : ℝ :=
  16 * (s₁ * s₂ * (s₁ + s₂ - 2 * g)) *
    ∑ i, c s₁ s₂ g i * loopStd s₁ s₂ (s₁ + s₂ - 2 * g) x y i

/-! ### The statements -/

/-- The loop functions with a single denominator. -/
def LoopStdForm : Prop :=
  ∀ Q₁ Q₂ t : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → ∀ i,
    loopFun Q₁ Q₂ t i =
      ∫ p in tri, loopStd (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i

/-- The twelve kernels in terms of four functions. -/
def KernelSplit : Prop :=
  ∀ Q₁ Q₂ t m : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < m → ∀ i,
    kernel Q₁ Q₂ t m i =
      certX (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i * angleTerm Q₁ Q₂ t m +
      certA (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i * partA Q₁ Q₂ t m +
      certB (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i * partB Q₁ Q₂ t m +
      certO (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i * partO Q₁ Q₂ t m

/-- The averaged integrand in terms of the same four functions. -/
def StartSplit : Prop :=
  ∀ Q₁ Q₂ t m x y : ℝ, 0 < Q₁ → 0 < Q₂ → 0 < m →
    startAvg Q₁ Q₂ t m x y =
      startCoef 0 0 (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) x y * angleTerm Q₁ Q₂ t m +
      startA (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) x y * partA Q₁ Q₂ t m +
      startB (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) x y * partB Q₁ Q₂ t m +
      startO (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) x y * partO Q₁ Q₂ t m

/-- One combination `f - stdSum c` at `(s₁, s₂; x, y)` plus the partner `f' - stdSum c'` at
`(s₂, s₁; y, x)` integrates to zero. -/
def PairZero (f f' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (c c' : ℝ → ℝ → ℝ → Fin 12 → ℝ) : Prop :=
  ∀ s₁ s₂ g : ℝ, 0 < s₁ → 0 < s₂ → 0 < s₁ + s₂ - 2 * g →
    ∫ p in tri, ((f s₁ s₂ g p.1 p.2 - stdSum c s₁ s₂ g p.1 p.2) +
      (f' s₂ s₁ g p.2 p.1 - stdSum c' s₂ s₁ g p.2 p.1)) = 0

/-- The three certificates. -/
def CertZero : Prop :=
  PairZero (startCoef 0 0) (startCoef 0 0) certX certX ∧ PairZero startA startB certA certB ∧
    PairZero startO startO certO certO

/-- The assembly. -/
def CertAssembly : Prop := LoopStdForm → KernelSplit → StartSplit → CertZero → CertForm

end QED.TotalProof.Lbl

end
