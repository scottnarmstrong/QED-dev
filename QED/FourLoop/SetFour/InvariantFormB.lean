/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopInnerB
public import QED.TotalProof.LblAvgDir

/-!
# Group IV(b) as an integral over the invariants

The electron line, averaged over the direction of the rest momentum, is a combination of nineteen
monomials up to terms that vanish by the Ward identities of the three photons.

* `softMono`: the nineteen monomials in the momenta and the unit matrix;
* `lineCoeff`: the coefficients of the averaged line, rational functions of `k₁²`, `k₁ · k₃`, `k₃²`
  in front of `1` and of the averages of `1/D₁`, `1/D₃` and `1/(D₁ D₃)`;
* `lineValue`: the coefficients at the lengths `Q₁`, `Q₂` and `k₁ · k₃ = -Q₁ Q₂ t`;
* `loopPairing`: the renormalized two-loop tensor contracted with a monomial;
* `invariantIntegrand`: the integrand over `Q₁`, `Q₂`, `t`.

These are definitions only.
-/

@[expose] public section

open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

/-- The unit matrix with real entries. -/
def dlt (μ ν : Fin 4) : ℝ := if μ = ν then 1 else 0

/-- Nineteen monomials in two momenta and the unit matrix. The indices are those of the three
photons, of the external photon and of the derivative. -/
def softMono (l : Fin 19) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℝ :=
  ![k₃ (a 0) * k₁ (a 1) * k₁ (a 2) * k₁ u * k₃ ρ,
    dlt (a 0) (a 1) * k₁ (a 2) * k₁ u * k₃ ρ,
    dlt (a 0) (a 2) * k₁ (a 1) * k₁ u * k₃ ρ,
    k₃ (a 0) * dlt (a 1) (a 2) * k₁ u * k₃ ρ,
    dlt (a 0) u * k₁ (a 1) * k₁ (a 2) * k₁ ρ,
    k₃ (a 0) * dlt (a 1) u * k₁ (a 2) * k₁ ρ,
    k₃ (a 0) * k₁ (a 1) * dlt (a 2) u * k₁ ρ,
    dlt (a 0) u * k₁ (a 1) * k₁ (a 2) * k₃ ρ,
    k₃ (a 0) * dlt (a 1) u * k₁ (a 2) * k₃ ρ,
    k₃ (a 0) * k₁ (a 1) * dlt (a 2) u * k₃ ρ,
    dlt (a 0) (a 1) * dlt (a 2) u * k₁ ρ,
    dlt (a 0) (a 2) * dlt (a 1) u * k₁ ρ,
    dlt (a 0) u * dlt (a 1) (a 2) * k₁ ρ,
    dlt (a 0) (a 1) * dlt (a 2) u * k₃ ρ,
    dlt (a 0) (a 2) * dlt (a 1) u * k₃ ρ,
    dlt (a 0) u * dlt (a 1) (a 2) * k₃ ρ,
    dlt (a 0) u * dlt (a 1) ρ * k₁ (a 2),
    dlt (a 0) u * k₁ (a 1) * dlt (a 2) ρ,
    k₃ (a 0) * dlt (a 1) u * dlt (a 2) ρ] l

/-- The coefficients of the averaged electron line at `a = k₁²`, `g = k₁ · k₃`, `c = k₃²`, in front
of `1`, `⟨1/D₁⟩`, `⟨1/D₃⟩` and `⟨1/(D₁ D₃)⟩`. The electron has the mass `1`. -/
noncomputable def lineCoeff (a g c : ℝ) : Fin 19 → Fin 4 → ℝ :=
  let D := a * c - g ^ 2
  ![![0, 0, 0, 0],
    ![0, 16 * g / D, -16 * c / D, 16 * c * (a - g) / D],
    ![0, 16 * (a - g) / D, 16 * (c - g) / D, -16 * (-g * a - g * c + 2 * a * c) / D],
    ![0, -16 * a / D, 16 * g / D, 16 * a * (c - g) / D],
    ![16 * (a - g) / (a * D),
      -8 * (g ^ 2 * a + 2 * g ^ 2 * c - 6 * g * a * c + 2 * a ^ 2 * c + a * c ^ 2) / D ^ 2,
      -24 * c * (a - g) * (c - g) / D ^ 2,
      8 * (c - g) * (2 * g ^ 2 * c - 4 * g ^ 2 - 6 * g * a * c + 3 * a ^ 2 * c + a * c ^ 2 +
        4 * a * c) / D ^ 2],
    ![-16 / D,
      8 * (-2 * g ^ 3 + g ^ 2 * a - g * a * c + 2 * a ^ 2 * c) / D ^ 2,
      -24 * g * c * (a - g) / D ^ 2,
      8 * g * (2 * g ^ 2 * c - 4 * g ^ 2 - 6 * g * a * c + 3 * a ^ 2 * c + a * c ^ 2 +
        4 * a * c) / D ^ 2],
    ![0, -16 * g / D, 16 * c / D, -16 * c * (a - g) / D],
    ![0, -16 * a / D, 16 * g / D, 16 * a * (c - g) / D],
    ![16 / D,
      24 * g * a * (c - g) / D ^ 2,
      -8 * (-2 * g ^ 3 + g ^ 2 * c - g * a * c + 2 * a * c ^ 2) / D ^ 2,
      -8 * g * (2 * g ^ 2 * a - 4 * g ^ 2 - 6 * g * a * c + a ^ 2 * c + 3 * a * c ^ 2 +
        4 * a * c) / D ^ 2],
    ![-16 * (c - g) / (c * D),
      24 * a * (a - g) * (c - g) / D ^ 2,
      8 * (2 * g ^ 2 * a + g ^ 2 * c - 6 * g * a * c + a ^ 2 * c + 2 * a * c ^ 2) / D ^ 2,
      -8 * (a - g) * (2 * g ^ 2 * a - 4 * g ^ 2 - 6 * g * a * c + a ^ 2 * c + 3 * a * c ^ 2 +
        4 * a * c) / D ^ 2],
    ![0, -16, 0, 16 * c],
    ![0,
      8 * (-2 * g ^ 2 + g * a + a * c) / D,
      -8 * c * (a - g) / D,
      8 * (2 * g ^ 2 * c - 4 * g ^ 2 - 2 * g * a * c + a ^ 2 * c - a * c ^ 2 + 4 * a * c) / D],
    ![0,
      -8 * (-2 * g ^ 2 + g * a + a * c) / D,
      8 * c * (a - g) / D,
      -8 * (2 * g ^ 2 * c - 4 * g ^ 2 - 2 * g * a * c + a ^ 2 * c - a * c ^ 2 + 4 * a * c) / D],
    ![0,
      -8 * a * (c - g) / D,
      8 * (-2 * g ^ 2 + g * c + a * c) / D,
      -8 * (-2 * g ^ 2 * a + 4 * g ^ 2 + 2 * g * a * c + a ^ 2 * c - a * c ^ 2 - 4 * a * c) / D],
    ![0,
      8 * a * (c - g) / D,
      -8 * (-2 * g ^ 2 + g * c + a * c) / D,
      8 * (-2 * g ^ 2 * a + 4 * g ^ 2 + 2 * g * a * c + a ^ 2 * c - a * c ^ 2 - 4 * a * c) / D],
    ![0, 0, 16, -16 * a],
    ![0, 16 * a * (c - g) / D, 16 * c * (a - g) / D, -16 * a * c * (-2 * g + a + c) / D],
    ![0, -16 * a * (c - g) / D, -16 * c * (a - g) / D, 16 * a * c * (-2 * g + a + c) / D],
    ![0, 16 * a * (c - g) / D, 16 * c * (a - g) / D, -16 * a * c * (-2 * g + a + c) / D]]

/-- The coefficient of a monomial in the averaged electron line at the lengths `Q₁`, `Q₂` and the
cosine `t`, with `k₁ · k₃ = -Q₁ Q₂ t`. -/
noncomputable def lineValue (q : ℝ × ℝ × ℝ) (l : Fin 19) : ℝ :=
  let e := lineCoeff (q.1 ^ 2) (-(q.1 * q.2.1 * q.2.2)) (q.2.1 ^ 2) l
  e 0 + e 1 * avgOne q.1 1 + e 2 * avgOne q.2.1 1 + e 3 * avgTwo q.1 q.2.1 q.2.2 1

/-- The first momentum of the reference pair. -/
def refOne (Q₁ : ℝ) : E4 := ![Q₁, 0, 0, 0]

/-- The second momentum of the reference pair. -/
noncomputable def refThree (Q₂ t : ℝ) : E4 := ![-(Q₂ * t), Q₂ * √(1 - t ^ 2), 0, 0]

/-- A tensor contracted with a monomial. -/
noncomputable def monoPairing (k₁ k₃ : E4) (W : SoftTensor) (l : Fin 19) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u, ∑ ρ, (softMono l k₁ k₃ a u ρ : ℂ) * W a u ρ

/-- **The loop integrals of group IV(b)**: the antisymmetric part of the renormalized two-loop
tensor at the reference pair, contracted with the nineteen monomials. -/
noncomputable def loopPairing (q : ℝ × ℝ × ℝ) (l : Fin 19) : ℝ :=
  (monoPairing (refOne q.1) (refThree q.2.1 q.2.2)
    (antisym (renTensor (refOne q.1) (refThree q.2.1 q.2.2))) l).re

/-- The integrand of group IV(b) over the invariants. -/
noncomputable def invariantIntegrand (q : ℝ × ℝ × ℝ) : ℝ :=
  weight q.1 q.2.1 q.2.2 * ((q.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 * q.2.1 ^ 2)⁻¹ *
    ∑ l, lineValue q l * loopPairing q l)

end QED.FourLoop.LoopB

end
