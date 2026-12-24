/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hRepairData
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two repairs of family `f3h`: exact terms and cancellations at `d = 4`

Notation of `SetEF3hRepairData.lean`. The forest of `f3h` (`docs/campaign/SETE-RESIDUAL.md`,
sections 8 and 9b.2) is `{1, A, B, AB} · {1, C₂, D, E} ∪ {DC₂, ADC₂, EC₂, BEC₂}`, with `A` and `B`
the self-energy blocks (on-shell mass), `C₂` the two-order soft term of photon `0`, and `D`, `E` the
two-photon soft terms. Its 20 terms merge into the eleven terms of `f3hSub`. The factor
`exp (-a₃ D₃)` is common to all eleven; `e₁`, `e₂` stand for `exp (-δ₁ D₃)`, `exp (-δ₂ D₃)`.

## Main statements

Orders: along `C`, `D₀` counts two and `D₃` one. Along `D`, also `w₁` counts two, `x₁` one and `δ₁`
minus one.

* `f3h_C_order_one`: the coefficient of order one along `C` cancels identically once the on-shell
  mass term is in `A` and `B`. `f3hNum` has no term of order zero (`f3hNum_zero`).
* `f3h_C_order_two`: what remains at order two is `D₃ ^ 2 * f3hK`, with no `D₀` term.
* `f3hSub_C`: an exact formula for `f3hSub` in which every summand has order at least three
  along `C`.
* `f3hNum_D`, `f3hTA_num_D`: orders zero and one along `D` vanish; `f3h_D_lead`, `f3h_AD_lead`: the
  order two part is the closed form `f3hD`, `f3hAD`; `f3hK_D`: the matching statement for `f3hK`.
* `f3hSub_D`: an exact formula for `f3hSub` in which every summand has order at least three
  along `D`. `f3hSub_swap` and `f3hSub_E` give the same along `E`.
* `f3h_A_cancel`, `f3h_B_cancel`: the ultraviolet cancellation in the blocks.
* `f3hTaylor_nonneg`, `f3hTaylor_le`: `0 ≤ r ≤ t ^ 2 / 2` for the remainders `r` of `f3hSub_C` and
  `f3hSub_D`.

**What these statements are not.** They are identities between polynomials. They give no majorant,
no integrability and no value of a face integral. That margin one on every ray follows from them is
not proved; it was checked offline. The numerator itself is generated data, not linked in Lean to
`f3hTarget`. Everything is at `d = 4`.
-/

@[expose] public noncomputable section

namespace QED.ThreeLoopE.F3hRepair

/-! ### The terms -/

/-- The on-shell label `(1, 1)` of the inner loop: `2 w + 2 x - x ^ 2`. -/
def f3hM (w x : ℝ) : ℝ := 2 * w + 2 * x - x ^ 2

/-- The hard factor of the inner self-energy block in the two-photon soft terms. -/
def f3hPhi (x : ℝ) : ℝ := 1536 * x * (2 - x ^ 2)

/-- The two-photon soft term `D`, at `b = a₃ + δ₁`. The term `E` is the same with the blocks
exchanged. -/
def f3hD (D₃ w₁ x₁ x₂ : ℝ) : ℝ :=
  f3hPhi x₂ * D₃ * ((1 - x₁) ^ 2 * D₃ + f3hM w₁ x₁)

/-- The on-shell mass part `AD` of the term `D`, at `b = a₃`. -/
def f3hAD (D₃ w₁ x₁ x₂ : ℝ) : ℝ := f3hPhi x₂ * D₃ * f3hM w₁ x₁

/-- The nested term `C₂D`, at `b = a₃`, without its factor `D₃ ^ 2`. -/
def f3hC2D (w₁ x₁ x₂ δ₁ : ℝ) : ℝ := f3hPhi x₂ * ((1 - x₁) ^ 2 - δ₁ * f3hM w₁ x₁)

/-- The polynomial `K` of the two-order soft term `C₂ = D₃ ^ 2 * K`, at `b = a₃`
(25 terms). -/
def f3hK (x₁ x₂ δ₁ δ₂ : ℝ) : ℝ :=
    -1536 * x₁ ^ 3 * x₂ ^ 3 * δ₁ - 1536 * x₁ ^ 3 * x₂ ^ 3 * δ₂ - 15104 * x₁ ^ 3 * x₂ ^ 3 + 1536 *
    x₁ ^ 3 * x₂ ^ 2 * δ₂ + 8704 * x₁ ^ 3 * x₂ ^ 2 + 3072 * x₁ ^ 3 * x₂ * δ₁ + 3072 * x₁ ^ 3 * x₂ *
    δ₂ + 16384 * x₁ ^ 3 * x₂ - 1536 * x₁ ^ 3 + 1536 * x₁ ^ 2 * x₂ ^ 3 * δ₁ + 8704 * x₁ ^ 2 * x₂ ^ 3
    - 3072 * x₁ ^ 2 * x₂ ^ 2 - 3072 * x₁ ^ 2 * x₂ * δ₁ - 14336 * x₁ ^ 2 * x₂ + 3072 * x₁ * x₂ ^ 3 *
    δ₁ + 3072 * x₁ * x₂ ^ 3 * δ₂ + 16384 * x₁ * x₂ ^ 3 - 3072 * x₁ * x₂ ^ 2 * δ₂ - 14336 * x₁ * x₂
    ^ 2 - 6144 * x₁ * x₂ * δ₁ - 6144 * x₁ * x₂ * δ₂ - 8192 * x₁ * x₂ + 3072 * x₁ - 1536 * x₂ ^ 3 +
    3072 * x₂

/-- The subtracted numerator of `f3h`: the bare term, the self-energy terms `A`, `B`, `AB` with
on-shell mass, `D`, `AD`, `E`, `BE`, and `C₂`, `C₂D`, `C₂E`. The common factor `exp (-a₃ D₃)` is
left out, and `e₁`, `e₂` stand for `exp (-δ₁ D₃)`, `exp (-δ₂ D₃)`. -/
def f3hSub (e₁ e₂ δ₁ δ₂ D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
  e₁ * e₂ * f3hNum D₀ D₃ w₁ x₁ w₂ x₂ - e₂ * f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂
    - e₁ * f3hTB (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ + f3hTA (f3hTB (f3hNum D₀ D₃)) w₁ x₁ w₂ x₂
    - e₁ * f3hD D₃ w₁ x₁ x₂ + f3hAD D₃ w₁ x₁ x₂
    - e₂ * f3hD D₃ w₂ x₂ x₁ + f3hAD D₃ w₂ x₂ x₁
    - D₃ ^ 2 * f3hK x₁ x₂ δ₁ δ₂ + D₃ ^ 2 * f3hC2D w₁ x₁ x₂ δ₁ + D₃ ^ 2 * f3hC2D w₂ x₂ x₁ δ₂

/-! ### The self-energy blocks -/

/-- The term `A` is the leading ultraviolet coefficient times `w₁`, plus the on-shell mass term. -/
theorem f3hTA_num (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ =
      w₁ * (f3hMass (fun w x => f3hNum D₀ D₃ w x w₂ x₂) * (1 + 3 * x₁) +
        f3hContact (fun w x => f3hNum D₀ D₃ w x w₂ x₂) * (3 * x₁ - 2)) +
      f3hMass (fun w x => f3hNum D₀ D₃ w x w₂ x₂) * (x₁ * (1 + x₁) * (2 - x₁)) := by
  have h := f3hNum_split w₂ x₂ D₀ D₃ 1 x₁
  simp only [f3hTA, f3hShell] at h ⊢
  linear_combination w₁ * h

/-- **Ultraviolet cancellation in `A`.** In `e₁ N - A` the part linear in `w₁` carries the factor
`e₁ - 1`; the rest does not contain `w₁`. -/
theorem f3h_A_cancel (e₁ D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    e₁ * f3hNum D₀ D₃ w₁ x₁ w₂ x₂ - f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ =
      (e₁ - 1) * f3hNum D₀ D₃ w₁ x₁ w₂ x₂ + (f3hNum D₀ D₃ 0 x₁ w₂ x₂ -
        f3hMass (fun w x => f3hNum D₀ D₃ w x w₂ x₂) * (x₁ * (1 + x₁) * (2 - x₁))) := by
  have h := f3hNum_split w₂ x₂ D₀ D₃ w₁ x₁
  rw [f3hTA_num]
  linear_combination h

theorem f3hTA_TB_comm (F : ℝ → ℝ → ℝ → ℝ → ℝ) (w₁ x₁ w₂ x₂ : ℝ) :
    f3hTB (f3hTA F) w₁ x₁ w₂ x₂ = f3hTA (f3hTB F) w₁ x₁ w₂ x₂ := by
  simp only [f3hTA, f3hTB, f3hShell, f3hMass]; ring

/-- The exchange of the blocks carries the term `A` to the term `B`. -/
theorem f3hTB_num_eq (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTB (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ = f3hTA (f3hNum D₀ D₃) w₂ x₂ w₁ x₁ := by
  simp only [f3hTA, f3hTB, f3hShell, f3hMass, f3hNum_swap D₀ D₃ _ _ w₁ x₁]

/-- **Ultraviolet cancellation in `B`.** -/
theorem f3h_B_cancel (e₂ D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    e₂ * f3hNum D₀ D₃ w₁ x₁ w₂ x₂ - f3hTB (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ =
      (e₂ - 1) * f3hNum D₀ D₃ w₁ x₁ w₂ x₂ + (f3hNum D₀ D₃ w₁ x₁ 0 x₂ -
        f3hMass (fun w x => f3hNum D₀ D₃ w x w₁ x₁) * (x₂ * (1 + x₂) * (2 - x₂))) := by
  rw [f3hTB_num_eq, ← f3hNum_swap D₀ D₃ w₁ x₁ w₂ x₂, ← f3hNum_swap D₀ D₃ w₁ x₁ 0 x₂]
  exact f3h_A_cancel e₂ D₀ D₃ w₂ x₂ w₁ x₁

/-! ### The two-order soft term `C₂` -/

/-- There is no term of order zero along `C`. -/
theorem f3hNum_zero (w₁ x₁ w₂ x₂ : ℝ) : f3hNum 0 0 w₁ x₁ w₂ x₂ = 0 := by
  simp only [f3hNum, f3hTwo, f3hHigh]; ring

/-- **The on-shell mass cancels the most singular coefficient.** The order one coefficient along `C`
of `N - A - B + AB` is the zero polynomial. -/
theorem f3h_C_order_one (w₁ x₁ w₂ x₂ : ℝ) :
    f3hC01 w₁ x₁ w₂ x₂ - f3hTA f3hC01 w₁ x₁ w₂ x₂ - f3hTB f3hC01 w₁ x₁ w₂ x₂
      + f3hTA (f3hTB f3hC01) w₁ x₁ w₂ x₂ = 0 := by
  simp only [f3hTA, f3hTB, f3hShell, f3hMass, f3hC01]; ring

/-- The coefficient of `D₀` is fixed by the block operation in either block. -/
theorem f3hTA_C10 (w₁ x₁ w₂ x₂ : ℝ) : f3hTA f3hC10 w₁ x₁ w₂ x₂ = f3hC10 w₁ x₁ w₂ x₂ := by
  simp only [f3hTA, f3hShell, f3hMass, f3hC10]; ring

theorem f3hTB_C10 (w₁ x₁ w₂ x₂ : ℝ) : f3hTB f3hC10 w₁ x₁ w₂ x₂ = f3hC10 w₁ x₁ w₂ x₂ := by
  simp only [f3hTB, f3hShell, f3hMass, f3hC10]; ring

/-- The block operations are linear in the powers of `D₀` and `D₃`. -/
theorem f3hTA_num_lin (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ = D₃ * f3hTA f3hC01 w₁ x₁ w₂ x₂ +
      (D₃ ^ 2 * f3hTA f3hC02 w₁ x₁ w₂ x₂ + D₀ * f3hC10 w₁ x₁ w₂ x₂) +
      f3hTA (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ := by
  rw [← f3hTA_C10]
  simp only [f3hTA, f3hShell, f3hMass, f3hNum, f3hTwo]; ring

theorem f3hTB_num_lin (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTB (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ = D₃ * f3hTB f3hC01 w₁ x₁ w₂ x₂ +
      (D₃ ^ 2 * f3hTB f3hC02 w₁ x₁ w₂ x₂ + D₀ * f3hC10 w₁ x₁ w₂ x₂) +
      f3hTB (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ := by
  rw [← f3hTB_C10]
  simp only [f3hTB, f3hShell, f3hMass, f3hNum, f3hTwo]; ring

theorem f3hTAB_num_lin (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hTB (f3hNum D₀ D₃)) w₁ x₁ w₂ x₂ = D₃ * f3hTA (f3hTB f3hC01) w₁ x₁ w₂ x₂ +
      (D₃ ^ 2 * f3hTA (f3hTB f3hC02) w₁ x₁ w₂ x₂ + D₀ * f3hC10 w₁ x₁ w₂ x₂) +
      f3hTA (f3hTB (f3hHigh D₀ D₃)) w₁ x₁ w₂ x₂ := by
  rw [← f3hTA_C10]
  simp only [f3hTA, f3hShell, f3hMass, f3hTB_num_lin]; ring

/-- The part of order at least three keeps its explicit factors under the term `A`. -/
theorem f3hTA_high (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ = D₃ ^ 3 * f3hTA (f3hHighA D₃) w₁ x₁ w₂ x₂ +
      D₀ * D₃ * f3hTA (f3hHighB D₃) w₁ x₁ w₂ x₂ + D₀ ^ 2 * f3hTA (f3hHighC D₃) w₁ x₁ w₂ x₂ := by
  simp only [f3hTA, f3hShell, f3hMass, f3hHigh]; ring

theorem f3hTB_high (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTB (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ = D₃ ^ 3 * f3hTB (f3hHighA D₃) w₁ x₁ w₂ x₂ +
      D₀ * D₃ * f3hTB (f3hHighB D₃) w₁ x₁ w₂ x₂ + D₀ ^ 2 * f3hTB (f3hHighC D₃) w₁ x₁ w₂ x₂ := by
  simp only [f3hTB, f3hShell, f3hMass, f3hHigh]; ring

theorem f3hTAB_high (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hTB (f3hHigh D₀ D₃)) w₁ x₁ w₂ x₂ =
      D₃ ^ 3 * f3hTA (f3hTB (f3hHighA D₃)) w₁ x₁ w₂ x₂ +
      D₀ * D₃ * f3hTA (f3hTB (f3hHighB D₃)) w₁ x₁ w₂ x₂ +
      D₀ ^ 2 * f3hTA (f3hTB (f3hHighC D₃)) w₁ x₁ w₂ x₂ := by
  simp only [f3hTA, f3hShell, f3hMass, f3hTB_high]; ring

/-- **The coefficient subtracted by `C₂`.** The order two coefficient along `C` of
`N - A - B + AB`, with the first-order parts of `exp (-δ₁ D₃)` and `exp (-δ₂ D₃)`, is
`D₃ ^ 2 * f3hK`. The coefficient of `D₀` cancels by `f3hTA_C10` and `f3hTB_C10`. -/
theorem f3h_C_order_two {w₁ x₁ w₂ x₂ δ₁ δ₂ : ℝ} (h₁ : w₁ * δ₁ = x₁ * (1 - x₁))
    (h₂ : w₂ * δ₂ = x₂ * (1 - x₂)) :
    f3hC02 w₁ x₁ w₂ x₂ - f3hTA f3hC02 w₁ x₁ w₂ x₂ - f3hTB f3hC02 w₁ x₁ w₂ x₂
      + f3hTA (f3hTB f3hC02) w₁ x₁ w₂ x₂ - (δ₁ + δ₂) * f3hC01 w₁ x₁ w₂ x₂
      + δ₂ * f3hTA f3hC01 w₁ x₁ w₂ x₂ + δ₁ * f3hTB f3hC01 w₁ x₁ w₂ x₂ =
      f3hK x₁ x₂ δ₁ δ₂ := by
  simp only [f3hTA, f3hTB, f3hShell, f3hMass, f3hC01, f3hC02, f3hK]
  linear_combination
    (4608 * x₁ * x₂ ^ 3 - 9216 * x₁ * x₂ + 1536 * x₂ ^ 3 - 3072 * x₂) * h₁ + (4608 * x₁ ^ 3 * x₂ +
    1536 * x₁ ^ 3 - 9216 * x₁ * x₂ - 3072 * x₁) * h₂

/-- **`f3hSub` along `C`.** With `e₁ = 1 + u₁`, `u₁ = r₁ - δ₁ D₃`, and the same in block `2`, every
summand has order at least three along `C` when `r₁`, `r₂` have order two. -/
theorem f3hSub_C {w₁ x₁ w₂ x₂ δ₁ δ₂ : ℝ} (h₁ : w₁ * δ₁ = x₁ * (1 - x₁))
    (h₂ : w₂ * δ₂ = x₂ * (1 - x₂)) (r₁ r₂ D₀ D₃ : ℝ) :
    f3hSub (1 + (r₁ - δ₁ * D₃)) (1 + (r₂ - δ₂ * D₃)) δ₁ δ₂ D₀ D₃ w₁ x₁ w₂ x₂ =
      D₃ * ((r₁ + r₂ + (r₁ - δ₁ * D₃) * (r₂ - δ₂ * D₃)) * f3hC01 w₁ x₁ w₂ x₂
        - r₂ * f3hTA f3hC01 w₁ x₁ w₂ x₂ - r₁ * f3hTB f3hC01 w₁ x₁ w₂ x₂)
      + D₃ ^ 2 * (((1 + (r₁ - δ₁ * D₃)) * (1 + (r₂ - δ₂ * D₃)) - 1) * f3hC02 w₁ x₁ w₂ x₂
        - (r₂ - δ₂ * D₃) * f3hTA f3hC02 w₁ x₁ w₂ x₂ - (r₁ - δ₁ * D₃) * f3hTB f3hC02 w₁ x₁ w₂ x₂)
      + D₀ * ((r₁ - δ₁ * D₃) * (r₂ - δ₂ * D₃) * f3hC10 w₁ x₁ w₂ x₂)
      + ((1 + (r₁ - δ₁ * D₃)) * (1 + (r₂ - δ₂ * D₃)) * f3hHigh D₀ D₃ w₁ x₁ w₂ x₂
        - (1 + (r₂ - δ₂ * D₃)) * f3hTA (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂
        - (1 + (r₁ - δ₁ * D₃)) * f3hTB (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂
        + f3hTA (f3hTB (f3hHigh D₀ D₃)) w₁ x₁ w₂ x₂)
      - f3hPhi x₂ * D₃ * ((1 - x₁) ^ 2 * D₃ * (r₁ - δ₁ * D₃) + f3hM w₁ x₁ * r₁)
      - f3hPhi x₁ * D₃ * ((1 - x₂) ^ 2 * D₃ * (r₂ - δ₂ * D₃) + f3hM w₂ x₂ * r₂) := by
  have k₁ := f3h_C_order_one w₁ x₁ w₂ x₂
  have k₂ := f3h_C_order_two h₁ h₂
  simp only [f3hSub, f3hTA_num_lin, f3hTB_num_lin, f3hTAB_num_lin, f3hNum, f3hTwo, f3hD, f3hAD,
    f3hC2D]
  linear_combination D₃ * k₁ + D₃ ^ 2 * k₂

/-! ### The two-photon soft terms `D` and `E` -/

/-- Coefficient of `w₁` in `f3hC01` and in its term `A` (generated). -/
def f3hR1 (x₁ w₂ x₂ : ℝ) : ℝ :=
    13824 * x₁ * w₂ * x₂ - 9216 * x₁ * w₂ - 4608 * x₁ * x₂ ^ 3 + 9216 * x₁ * x₂ - 9216 * w₂ * x₂ -
    7680 * w₂ + 3072 * x₂ ^ 3 - 4608 * x₂ ^ 2 - 6144 * x₂

/-- Coefficient of `x₁` in the part of `f3hC01` without `w₁` (generated). -/
def f3hR2 (x₁ w₂ x₂ : ℝ) : ℝ :=
    -4608 * x₁ ^ 2 * w₂ * x₂ + 3072 * x₁ ^ 2 * w₂ + 1536 * x₁ ^ 2 * x₂ ^ 3 - 3072 * x₁ ^ 2 * x₂ -
    4608 * x₁ * w₂ - 1536 * x₁ * x₂ ^ 2 + 9216 * w₂ * x₂ - 6144 * w₂ - 3072 * x₂ ^ 3 + 6144 * x₂

/-- Coefficient of `x₁` in the part of the term `A` of `f3hC01` without `w₁` (generated). -/
def f3hR3 (x₁ w₂ x₂ : ℝ) : ℝ :=
    4608 * x₁ ^ 2 * w₂ + 1536 * x₁ ^ 2 * x₂ ^ 2 - 4608 * x₁ * w₂ - 1536 * x₁ * x₂ ^ 2 - 9216 * w₂ -
    3072 * x₂ ^ 2

/-- Coefficient of `w₁` in `f3h_D_two` and `f3h_AD_two` (generated). -/
def f3hR4 (x₁ x₂ : ℝ) : ℝ :=
    14592 * x₁ * x₂ ^ 3 - 9984 * x₁ * x₂ ^ 2 - 17664 * x₁ * x₂ + 4608 * x₁ - 8192 * x₂ ^ 3 + 13568
    * x₂ ^ 2 + 1792 * x₂ - 3072

/-- Coefficient of `x₁` in `f3h_D_two` (generated). -/
def f3hR5 (x₁ x₂ : ℝ) : ℝ :=
    -6400 * x₁ ^ 2 * x₂ ^ 3 + 3328 * x₁ ^ 2 * x₂ ^ 2 + 8960 * x₁ ^ 2 * x₂ - 1536 * x₁ ^ 2 + 7680 *
    x₁ * x₂ ^ 3 - 768 * x₁ * x₂ ^ 2 - 14592 * x₁ * x₂ + 3584 * x₂ ^ 3 - 3584 * x₂ ^ 2 - 2560 * x₂ +
    3072

/-- Coefficient of `x₁` in `f3h_AD_two` (generated). -/
def f3hR6 (x₁ x₂ : ℝ) : ℝ :=
    -512 * x₁ ^ 2 * x₂ ^ 3 - 2304 * x₁ ^ 2 * x₂ ^ 2 + 3328 * x₁ ^ 2 * x₂ + 512 * x₁ * x₂ ^ 3 + 2304
    * x₁ * x₂ ^ 2 - 3328 * x₁ * x₂ + 1024 * x₂ ^ 3 + 4608 * x₂ ^ 2 - 6656 * x₂

/-- Coefficient of `x₁` in `f3hK_D` (generated). -/
def f3hR7 (x₁ x₂ δ₂ : ℝ) : ℝ :=
    -1536 * x₁ ^ 2 * x₂ ^ 3 * δ₂ - 15104 * x₁ ^ 2 * x₂ ^ 3 + 3072 * x₁ ^ 2 * x₂ ^ 2 * δ₂ + 13312 *
    x₁ ^ 2 * x₂ ^ 2 + 10240 * x₁ ^ 2 * x₂ + 13312 * x₁ * x₂ ^ 3 - 3072 * x₁ * x₂ ^ 2 - 23552 * x₁ *
    x₂ + 3072 * x₂ ^ 3 * δ₂ + 10240 * x₂ ^ 3 - 6144 * x₂ ^ 2 * δ₂ - 23552 * x₂ ^ 2 + 16384 * x₂

theorem f3hC01_D (w₁ x₁ w₂ x₂ : ℝ) :
    f3hC01 w₁ x₁ w₂ x₂ = w₁ * f3hR1 x₁ w₂ x₂ + x₁ * f3hR2 x₁ w₂ x₂ := by
  simp only [f3hC01, f3hR1, f3hR2]; ring

theorem f3hTA_C01_D (w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA f3hC01 w₁ x₁ w₂ x₂ = w₁ * f3hR1 x₁ w₂ x₂ + x₁ * f3hR3 x₁ w₂ x₂ := by
  simp only [f3hTA, f3hShell, f3hMass, f3hC01, f3hR1, f3hR3]; ring

/-- **Orders zero and one along `D` vanish** in `f3hNum`: every summand has order at least two. -/
theorem f3hNum_D (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hNum D₀ D₃ w₁ x₁ w₂ x₂ = D₃ * (w₁ * f3hR1 x₁ w₂ x₂ + x₁ * f3hR2 x₁ w₂ x₂) +
      (D₃ ^ 2 * f3hC02 w₁ x₁ w₂ x₂ + D₀ * f3hC10 w₁ x₁ w₂ x₂) + f3hHigh D₀ D₃ w₁ x₁ w₂ x₂ := by
  rw [← f3hC01_D, f3hNum, f3hTwo]

/-- **Orders zero and one along `D` vanish** in the term `A`. -/
theorem f3hTA_num_D (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ = D₃ * (w₁ * f3hR1 x₁ w₂ x₂ + x₁ * f3hR3 x₁ w₂ x₂) +
      (D₃ ^ 2 * f3hTA f3hC02 w₁ x₁ w₂ x₂ + D₀ * f3hC10 w₁ x₁ w₂ x₂) +
      f3hTA (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ := by
  rw [← f3hTA_C01_D, f3hTA_num_lin]

theorem f3h_D_one (w₁ x₁ w₂ x₂ : ℝ) :
    f3hC01 w₁ x₁ w₂ x₂ - f3hTB f3hC01 w₁ x₁ w₂ x₂ =
      f3hPhi x₂ * (f3hM w₁ x₁ + (w₁ * (3 * x₁ - 1) - x₁ ^ 2 * (x₁ - 2))) := by
  simp only [f3hTB, f3hShell, f3hMass, f3hC01, f3hPhi, f3hM]; ring

theorem f3h_D_two (w₁ x₁ w₂ x₂ : ℝ) :
    f3hC02 w₁ x₁ w₂ x₂ - f3hTB f3hC02 w₁ x₁ w₂ x₂ =
      f3hPhi x₂ * (1 - x₁) ^ 2 + (w₁ * f3hR4 x₁ x₂ + x₁ * f3hR5 x₁ x₂) := by
  simp only [f3hTB, f3hShell, f3hMass, f3hC02, f3hPhi, f3hR4, f3hR5]; ring

theorem f3h_AD_one (w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA f3hC01 w₁ x₁ w₂ x₂ - f3hTA (f3hTB f3hC01) w₁ x₁ w₂ x₂ =
      f3hPhi x₂ * (f3hM w₁ x₁ + (w₁ * (3 * x₁ - 1) - x₁ ^ 2 * (x₁ - 2))) := by
  simp only [f3hTA, f3hTB, f3hShell, f3hMass, f3hC01, f3hPhi, f3hM]; ring

theorem f3h_AD_two (w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA f3hC02 w₁ x₁ w₂ x₂ - f3hTA (f3hTB f3hC02) w₁ x₁ w₂ x₂ =
      w₁ * f3hR4 x₁ x₂ + x₁ * f3hR6 x₁ x₂ := by
  simp only [f3hTA, f3hTB, f3hShell, f3hMass, f3hC02, f3hR4, f3hR6]; ring

/-- **The leading coefficient along `D`.** `N - B` equals the closed form `f3hD` up to summands of
order at least three. -/
theorem f3h_D_lead (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hNum D₀ D₃ w₁ x₁ w₂ x₂ - f3hTB (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ - f3hD D₃ w₁ x₁ x₂ =
      D₃ * (f3hPhi x₂ * (w₁ * (3 * x₁ - 1) - x₁ ^ 2 * (x₁ - 2)))
      + D₃ ^ 2 * (w₁ * f3hR4 x₁ x₂ + x₁ * f3hR5 x₁ x₂)
      + (f3hHigh D₀ D₃ w₁ x₁ w₂ x₂ - f3hTB (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂) := by
  rw [f3hTB_num_lin, f3hNum, f3hTwo, f3hD]
  linear_combination D₃ * f3h_D_one w₁ x₁ w₂ x₂ + D₃ ^ 2 * f3h_D_two w₁ x₁ w₂ x₂

/-- **The leading coefficient along `D` after the subtraction in `A`.** `A - AB` equals
`f3hAD` up to summands of order at least three. -/
theorem f3h_AD_lead (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂ - f3hTA (f3hTB (f3hNum D₀ D₃)) w₁ x₁ w₂ x₂
        - f3hAD D₃ w₁ x₁ x₂ =
      D₃ * (f3hPhi x₂ * (w₁ * (3 * x₁ - 1) - x₁ ^ 2 * (x₁ - 2)))
      + D₃ ^ 2 * (w₁ * f3hR4 x₁ x₂ + x₁ * f3hR6 x₁ x₂)
      + (f3hTA (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ - f3hTA (f3hTB (f3hHigh D₀ D₃)) w₁ x₁ w₂ x₂) := by
  rw [f3hTA_num_lin, f3hTAB_num_lin, f3hAD]
  linear_combination D₃ * f3h_AD_one w₁ x₁ w₂ x₂ + D₃ ^ 2 * f3h_AD_two w₁ x₁ w₂ x₂

/-- **The leading coefficient of `C₂` along `D`.** `K - C₂D - C₂E` has order at least one. -/
theorem f3hK_D {w₁ x₁ w₂ x₂ δ₁ δ₂ : ℝ} (h₁ : w₁ * δ₁ = x₁ * (1 - x₁))
    (h₂ : w₂ * δ₂ = x₂ * (1 - x₂)) :
    f3hK x₁ x₂ δ₁ δ₂ - f3hC2D w₁ x₁ x₂ δ₁ - f3hC2D w₂ x₂ x₁ δ₂ =
      δ₁ * x₁ ^ 2 * (f3hPhi x₂ * (x₁ - 2)) + x₁ * f3hR7 x₁ x₂ δ₂ := by
  simp only [f3hK, f3hC2D, f3hM, f3hPhi, f3hR7]
  linear_combination 2 * (1536 * x₂ * (2 - x₂ ^ 2)) * h₁ + 2 * (1536 * x₁ * (2 - x₁ ^ 2)) * h₂

/-- **`f3hSub` along `D`.** With `e₂ = 1 + (r₂ - δ₂ D₃)` and `e₁` arbitrary (it has order zero along
`D`), every summand has order at least three along `D` when `r₂` has order two. The orders of
`N` and of the term `A` are those of `f3hNum_D` and `f3hTA_num_D`. -/
theorem f3hSub_D {w₁ x₁ w₂ x₂ δ₁ δ₂ : ℝ} (h₁ : w₁ * δ₁ = x₁ * (1 - x₁))
    (h₂ : w₂ * δ₂ = x₂ * (1 - x₂)) (e₁ r₂ D₀ D₃ : ℝ) :
    f3hSub e₁ (1 + (r₂ - δ₂ * D₃)) δ₁ δ₂ D₀ D₃ w₁ x₁ w₂ x₂ =
      e₁ * ((r₂ - δ₂ * D₃) * f3hNum D₀ D₃ w₁ x₁ w₂ x₂
        + D₃ * (f3hPhi x₂ * (w₁ * (3 * x₁ - 1) - x₁ ^ 2 * (x₁ - 2)))
        + D₃ ^ 2 * (w₁ * f3hR4 x₁ x₂ + x₁ * f3hR5 x₁ x₂)
        + (f3hHigh D₀ D₃ w₁ x₁ w₂ x₂ - f3hTB (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂))
      - ((r₂ - δ₂ * D₃) * f3hTA (f3hNum D₀ D₃) w₁ x₁ w₂ x₂
        + D₃ * (f3hPhi x₂ * (w₁ * (3 * x₁ - 1) - x₁ ^ 2 * (x₁ - 2)))
        + D₃ ^ 2 * (w₁ * f3hR4 x₁ x₂ + x₁ * f3hR6 x₁ x₂)
        + (f3hTA (f3hHigh D₀ D₃) w₁ x₁ w₂ x₂ - f3hTA (f3hTB (f3hHigh D₀ D₃)) w₁ x₁ w₂ x₂))
      - f3hPhi x₁ * D₃ * ((1 - x₂) ^ 2 * D₃ * (1 + (r₂ - δ₂ * D₃)) + f3hM w₂ x₂ * (r₂ - δ₂ * D₃))
      - D₃ ^ 2 * (δ₁ * x₁ ^ 2 * (f3hPhi x₂ * (x₁ - 2)) + x₁ * f3hR7 x₁ x₂ δ₂) := by
  have k₁ := f3h_D_lead D₀ D₃ w₁ x₁ w₂ x₂
  have k₂ := f3h_AD_lead D₀ D₃ w₁ x₁ w₂ x₂
  have k₃ := f3hK_D h₁ h₂
  have k₄ : f3hD D₃ w₂ x₂ x₁ = f3hPhi x₁ * D₃ * ((1 - x₂) ^ 2 * D₃ + f3hM w₂ x₂) := rfl
  have k₅ : f3hAD D₃ w₂ x₂ x₁ = f3hPhi x₁ * D₃ * f3hM w₂ x₂ := rfl
  rw [f3hSub, k₄, k₅]
  linear_combination e₁ * k₁ - k₂ - D₃ ^ 2 * k₃

theorem f3hK_swap (x₁ x₂ δ₁ δ₂ : ℝ) : f3hK x₂ x₁ δ₂ δ₁ = f3hK x₁ x₂ δ₁ δ₂ := by
  simp only [f3hK]; ring

/-- `f3hSub` is symmetric under the exchange of the two self-energy blocks. -/
theorem f3hSub_swap (e₁ e₂ δ₁ δ₂ D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hSub e₂ e₁ δ₂ δ₁ D₀ D₃ w₂ x₂ w₁ x₁ = f3hSub e₁ e₂ δ₁ δ₂ D₀ D₃ w₁ x₁ w₂ x₂ := by
  have k : f3hTA (f3hTB (f3hNum D₀ D₃)) w₂ x₂ w₁ x₁ =
      f3hTA (f3hTB (f3hNum D₀ D₃)) w₁ x₁ w₂ x₂ := by
    have hs : (fun a b c d => f3hNum D₀ D₃ c d a b) = f3hNum D₀ D₃ := by
      funext a b c d
      exact f3hNum_swap D₀ D₃ a b c d
    have hc : f3hTA (f3hTB (f3hNum D₀ D₃)) w₂ x₂ w₁ x₁ =
        f3hTB (f3hTA fun a b c d => f3hNum D₀ D₃ c d a b) w₁ x₁ w₂ x₂ := rfl
    rw [hc, hs, f3hTA_TB_comm]
  simp only [f3hSub, k, f3hNum_swap D₀ D₃ w₁ x₁ w₂ x₂, f3hK_swap x₁ x₂, f3hTB_num_eq]
  ring

/-- **`f3hSub` along `E`:** `f3hSub_D` with the two blocks exchanged. -/
theorem f3hSub_E {w₁ x₁ w₂ x₂ δ₁ δ₂ : ℝ} (h₁ : w₁ * δ₁ = x₁ * (1 - x₁))
    (h₂ : w₂ * δ₂ = x₂ * (1 - x₂)) (e₂ r₁ D₀ D₃ : ℝ) :
    f3hSub (1 + (r₁ - δ₁ * D₃)) e₂ δ₁ δ₂ D₀ D₃ w₁ x₁ w₂ x₂ =
      e₂ * ((r₁ - δ₁ * D₃) * f3hNum D₀ D₃ w₂ x₂ w₁ x₁
        + D₃ * (f3hPhi x₁ * (w₂ * (3 * x₂ - 1) - x₂ ^ 2 * (x₂ - 2)))
        + D₃ ^ 2 * (w₂ * f3hR4 x₂ x₁ + x₂ * f3hR5 x₂ x₁)
        + (f3hHigh D₀ D₃ w₂ x₂ w₁ x₁ - f3hTB (f3hHigh D₀ D₃) w₂ x₂ w₁ x₁))
      - ((r₁ - δ₁ * D₃) * f3hTA (f3hNum D₀ D₃) w₂ x₂ w₁ x₁
        + D₃ * (f3hPhi x₁ * (w₂ * (3 * x₂ - 1) - x₂ ^ 2 * (x₂ - 2)))
        + D₃ ^ 2 * (w₂ * f3hR4 x₂ x₁ + x₂ * f3hR6 x₂ x₁)
        + (f3hTA (f3hHigh D₀ D₃) w₂ x₂ w₁ x₁ - f3hTA (f3hTB (f3hHigh D₀ D₃)) w₂ x₂ w₁ x₁))
      - f3hPhi x₂ * D₃ * ((1 - x₁) ^ 2 * D₃ * (1 + (r₁ - δ₁ * D₃)) + f3hM w₁ x₁ * (r₁ - δ₁ * D₃))
      - D₃ ^ 2 * (δ₂ * x₂ ^ 2 * (f3hPhi x₁ * (x₂ - 2)) + x₂ * f3hR7 x₂ x₁ δ₁) := by
  rw [← f3hSub_swap]
  exact f3hSub_D h₂ h₁ e₂ r₁ D₀ D₃

/-! ### The exponential remainders -/

/-- The remainder `r` of `exp (-t) = 1 + (r - t)`, to be used with `t = δ D₃`. -/
def f3hTaylor (t : ℝ) : ℝ := Real.exp (-t) - 1 + t

theorem f3hTaylor_eq (t : ℝ) : Real.exp (-t) = 1 + (f3hTaylor t - t) := by
  rw [f3hTaylor]; ring

theorem f3hTaylor_nonneg (t : ℝ) : 0 ≤ f3hTaylor t := by
  have h := Real.add_one_le_exp (-t)
  rw [f3hTaylor]; linarith

theorem f3hTaylor_le {t : ℝ} (ht : 0 ≤ t) : f3hTaylor t ≤ t ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg ht
  have h₁ : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h₂ : 0 ≤ (1 - t + t ^ 2 / 2) * (Real.exp t - (1 + t + t ^ 2 / 2)) :=
    mul_nonneg (by nlinarith [sq_nonneg (t - 1)]) (by linarith)
  have h₃ : Real.exp (-t) * Real.exp t ≤ (1 - t + t ^ 2 / 2) * Real.exp t := by
    nlinarith [sq_nonneg (t ^ 2)]
  have h₄ := le_of_mul_le_mul_right h₃ (Real.exp_pos t)
  rw [f3hTaylor]; linarith

end QED.ThreeLoopE.F3hRepair
