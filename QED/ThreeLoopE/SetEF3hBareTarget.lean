/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hBareVal
public import QED.ThreeLoopE.SetEF3hTarget
public import QED.ThreeLoopE.SetEF3hValLabels

/-! # The value of the unsubtracted density of `f3h` in the physical masters, for `d > 4` -/

public section

open Complex Filter MeasureTheory QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- **The density of `f3h`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational. -/
theorem hasVal_fhRho_masters : ∀ᶠ ε in irrNearNeg,
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 3), SetEF3h.fhBare (4 - 2 * ε) (Fin.append a y))
      (6 * (Gamma (1 + ε) ^ 3 * (f3hCoeff 0 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + f3hCoeff 1 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - f3hCoeff 2 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        - f3hCoeff 3 (4 - 2 * ε) * setEPhysicalMasters.I18 ε))) := by
  have h1 : ∀ᶠ ε in irrNearNeg, ∃ e : ℝ, e < 0 ∧ (e : ℂ) = ε :=
    eventually_map.2 (eventually_mem_nhdsWithin.mono fun e he => ⟨e, he.1, rfl⟩)
  filter_upwards [f3hVal_target_irrNearNeg, h1, irrNearNeg_le_irrNear eventually_irrNear]
    with ε h2 ⟨e, he, hε⟩ hd
  have h3 : ((4 - 2 * e : ℝ) : ℂ) = 4 - 2 * ε := by rw [← hε]; push_cast; ring
  rw [← h2, ← f3hVal_labels hd, ← h3]
  exact hasVal_fhRho (h3 ▸ hd) (by linarith)

end QED.ThreeLoopE
