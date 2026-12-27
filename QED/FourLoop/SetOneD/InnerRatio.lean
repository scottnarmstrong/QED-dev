/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The part of the two-loop mass term that is singular in both photons, from the inner loops

The subtraction terms in which an inner loop contains both photons are a weight, which depends on
the photon parameters and on the parameters of the inner lines, times a loop without photons. For
the loop with one mass insertion the weights are those of the two self-energies of second order,
with crossed photons (`crossedWeight`) and with nested photons (`nestedWeight`), and of their own
subtraction terms.

* `tableRatio`: the function of the ratio of the photon parameters that comes from these weights and
  from the terms with one inner loop for each photon;
* `CrossedStatement`, `NestedStatement`: the integrals of the weights in closed form. They are
  statements, proved as `crossedStatement` and `nestedStatement` in InnerRatioIntegral.lean;
* `tableRatio_eq`: they give `tableRatio = massRatio`.
-/

@[expose] public section

open MeasureTheory Set
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The weights -/

/-- The determinant of the self-energy with crossed photons: the photons `a`, `b` run along the
lines `x 0`, `x 1` and `x 1`, `x 2`. -/
def crossedDet (a b : ℝ) (x : Fin 3 → ℝ) : ℝ := (a + x 0 + x 1) * (b + x 1 + x 2) - x 1 ^ 2

/-- The weight of the self-energy with crossed photons in front of the loop with one mass insertion:
the part with the mass and the part with the momentum. -/
def crossedWeight (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  8 * (a + b + x 0 + x 2 - x 1) / crossedDet a b x ^ 3 -
    4 * (6 * x 0 * x 1 * x 2 + (a + b) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
      a ^ 2 * (x 1 + x 2) + b ^ 2 * (x 0 + x 1) + a * b * (x 0 + x 2 - 4 * x 1) +
      a * b * (a + b)) / crossedDet a b x ^ 4

/-- The determinant of the self-energy with nested photons: the photon `a` runs along all three
lines, the photon `b` along the line `x 1` in the middle. -/
def nestedDet (a b : ℝ) (x : Fin 3 → ℝ) : ℝ := (a + x 0 + x 1 + x 2) * (b + x 1) - x 1 ^ 2

/-- The weight of the self-energy with nested photons in front of the loop with one mass
insertion. -/
def nestedWeight (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  32 * x 1 / nestedDet a b x ^ 3 + 12 * a * b * (b + x 1) / nestedDet a b x ^ 4

/-- **The ratio from the subtraction terms.** The constant collects the terms in which the inner
loops can be integrated one after the other. -/
def tableRatio (r : ℝ) : ℝ :=
  3 / 4 - r / 32 * ∫ x in posT 3,
    (2 * crossedWeight r 1 x + nestedWeight r 1 x + nestedWeight 1 r x)

/-! ### The integrals -/

/-- The integral of the weight with crossed photons, as a statement. It is proved as
`crossedStatement` in InnerRatioIntegral.lean. -/
def CrossedStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → IntegrableOn (crossedWeight a b) (posT 3) ∧
    ∫ x in posT 3, crossedWeight a b x = 2 * (a + b) ^ 2 / (a ^ 2 * b ^ 2) -
      2 * (a + b) * (Real.log (1 + b / a) / b ^ 3 + Real.log (1 + a / b) / a ^ 3)

/-- The integral of the weight with nested photons, as a statement. It is proved as
`nestedStatement` in InnerRatioIntegral.lean. -/
def NestedStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → IntegrableOn (nestedWeight a b) (posT 3) ∧
    ∫ x in posT 3, nestedWeight a b x =
      18 / b ^ 2 - 18 * a / b ^ 3 * Real.log (1 + b / a)

/-- **The ratio from the subtraction terms is the one of the mass term**, given the two
integrals. -/
theorem tableRatio_eq (hc : CrossedStatement) (hn : NestedStatement) {r : ℝ} (hr : 0 < r) :
    tableRatio r = massRatio r := by
  obtain ⟨i1, e1⟩ := hc r 1 hr one_pos
  obtain ⟨i2, e2⟩ := hn r 1 hr one_pos
  obtain ⟨i3, e3⟩ := hn 1 r one_pos hr
  have h := integral_add (((i1.const_mul 2).add i2)) i3
  have h' := integral_add (i1.const_mul 2) i2
  simp only [Pi.add_apply] at h
  rw [tableRatio, massRatio, h, h', integral_const_mul, e1, e2, e3]
  have l1 : Real.log (1 + 1 / r) = Real.log (1 + r) - Real.log r := by
    rw [← Real.log_div (by positivity) hr.ne']
    congr 1
    field_simp
    ring
  simp only [l1, div_one, one_pow, mul_one]
  field_simp
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
