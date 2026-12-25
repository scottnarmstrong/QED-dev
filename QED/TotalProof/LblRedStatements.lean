/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblStartPoly
public import QED.TotalProof.LblAvgDir
public import QED.TotalProof.LblEuclid

/-!
# The two algebraic statements between the Euclidean form and the 12-term formula

* `TraceForm`: the electron line contracted with the closed loop at fixed Feynman parameters is an
  explicit integer polynomial over powers of the Feynman denominator;
* `CertForm`: its direction average, integrated over the Feynman triangle and symmetrized in the two
  lengths, is `16 Q₁² Q₂² Q₃²` times the symmetrized sum of the twelve products of a kernel and a
  loop function.

The first momentum of the pair is `k₁`, the second one is `-k₃`. So `s₁ = Q₁²`, `s₃ = Q₂²`,
`k₁ · k₃ = -Q₁ Q₂ t`, `(k₃ - k₁)² = thirdSq Q₁ Q₂ t`, and the components along the axis are
`(k₁)₀ = u`, `(k₃)₀ = -v`.

These are definitions only.
-/

@[expose] public section

open MeasureTheory Complex
open QED.ChainProof.SetDModel (DomPoly domDigit)

namespace QED.TotalProof.Lbl

/-! ### Evaluation of the packed polynomials -/

/-- The value of one packed term. The powers of the first two variables are replaced by the numbers
`M i j`; the other six variables take the values `v`. -/
def startTerm {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (v : Fin 6 → R) (s : ℕ × ℤ) : R :=
  (s.2 : R) * M (domDigit 0 s.1) (domDigit 1 s.1) * ∏ k : Fin 6, v k ^ domDigit (k + 2) s.1

/-- The value of a packed polynomial. For `M i j = τ₁ ^ i * τ₃ ^ j` this is the evaluation. -/
def startEval {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (v : Fin 6 → R) (p : DomPoly) : R :=
  (p.map (startTerm M v)).sum

/-- The values of the last six variables `s₁, s₃, g, e, x, y`. -/
def startPoint (s₁ s₃ g m x y : ℝ) : Fin 6 → ℝ := ![s₁, s₃, g, m ^ 2, x, y]

/-- The three polynomials over the powers of the Feynman denominator `D`. -/
def startSum {R : Type*} [Field R] (M : ℕ → ℕ → R) (v : Fin 6 → R) (D : R) : R :=
  startEval M v startPoly₀ / D ^ 3 + startEval M v startPoly₁ / D ^ 2 +
    startEval M v startPoly₂ / D

/-! ### The trace -/

/-- The products `(i m (k₁)₀) ^ i (i m (k₃)₀) ^ j`. -/
noncomputable def axisPow (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (i j : ℕ) : ℂ :=
  (I * m * k₁ 0) ^ i * (I * m * k₃ 0) ^ j

/-- The electron line contracted with the closed loop, at fixed Feynman parameters. -/
def TraceForm : Prop :=
  ∀ (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ),
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
        electronLine m k₁ k₃ a u ρ * loopParam k₁ k₃ x y a u ρ =
      -(m : ℂ) * startSum (axisPow m k₁ k₃)
        (fun k => (startPoint (sqE k₁) (sqE k₃) (∑ μ, k₁ μ * k₃ μ) m x y k : ℂ))
        (loopDen k₁ k₃ x y : ℂ) / (electronDen m k₁ * electronDen m k₃)

/-! ### The direction average and the triangle -/

/-- The direction averages of `(i m u) ^ i (-(i m v)) ^ j / (D₁ D₂)` for `i + j ≤ 2`, in terms of
`A = ⟨1/D₁⟩`, `B = ⟨1/D₂⟩` and `C = ⟨1/(D₁ D₂)⟩`. -/
noncomputable def startMoment (Q₁ Q₂ t m : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => avgTwo Q₁ Q₂ t m
  | 1, 0 => (avgOne Q₂ m - Q₁ ^ 2 * avgTwo Q₁ Q₂ t m) / 2
  | 0, 1 => (avgOne Q₁ m - Q₂ ^ 2 * avgTwo Q₁ Q₂ t m) / 2
  | 2, 0 => (-(Q₁ * Q₂ * t / Q₂ ^ 2) * ((1 - Q₂ ^ 2 * avgOne Q₂ m) / 2) -
      Q₁ ^ 2 * ((avgOne Q₂ m - Q₁ ^ 2 * avgTwo Q₁ Q₂ t m) / 2)) / 2
  | 0, 2 => (Q₂ ^ 2 * ((Q₂ ^ 2 * avgTwo Q₁ Q₂ t m - avgOne Q₁ m) / 2) -
      Q₁ * Q₂ * t / Q₁ ^ 2 * ((1 - Q₁ ^ 2 * avgOne Q₁ m) / 2)) / 2
  | 1, 1 => (1 - Q₁ ^ 2 * avgOne Q₁ m - Q₂ ^ 2 * avgOne Q₂ m +
      Q₁ ^ 2 * Q₂ ^ 2 * avgTwo Q₁ Q₂ t m) / 4
  | _, _ => 0

/-- The direction average of the contracted integrand at fixed Feynman parameters. -/
noncomputable def startAvg (Q₁ Q₂ t m x y : ℝ) : ℝ :=
  startSum (startMoment Q₁ Q₂ t m) (startPoint (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) m x y)
    (denA (thirdSq Q₁ Q₂ t) (Q₁ ^ 2) (Q₂ ^ 2) x y)

/-- The integral of the direction average over the Feynman triangle. -/
noncomputable def startLoop (Q₁ Q₂ t m : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), startAvg Q₁ Q₂ t m x y

/-- The sum of the twelve products of a kernel and a loop function. -/
noncomputable def masterSum (Q₁ Q₂ t m : ℝ) : ℝ :=
  ∑ i, kernel Q₁ Q₂ t m i * loopFun Q₁ Q₂ t i

/-- The averaged and integrated polynomial is the 12-term formula, after symmetrization. -/
def CertForm : Prop :=
  ∀ Q₁ Q₂ t m : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < m →
    startLoop Q₁ Q₂ t m + startLoop Q₂ Q₁ t m =
      16 * (Q₁ ^ 2 * Q₂ ^ 2 * thirdSq Q₁ Q₂ t) * (masterSum Q₁ Q₂ t m + masterSum Q₂ Q₁ t m)

end QED.TotalProof.Lbl

end
