/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cBasic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The f3c density with sharp damping

`cSharp` is the density of f3c with the forest `{1, P, Q}` and the damping of ruling D-70: the
subtraction term of a block is its leading coefficient, with the exact power of the block, times the
exponential of minus the sum of the photon parameters of the block. The photons of `P` are `1, 2`,
those of `Q` are `0, 1`. Compared with `cSub` only the factor `exp (-F_P / U_P)` changes; the
exponential of the reduced graph `{0, 3}` is kept.

The density is measurable in the parameters and continuous in the dimension.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3c

open QED.Algebra.IBPCert

/-- **The subtraction term of the block `P`, with sharp damping** `exp (-(α₁ + α₂))`. -/
noncomputable def cTermSharpP (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (cNu i - 1)) * ((cUP α * (α 0 + α 3) : ℝ) : ℂ) ^ (-d / 2) *
    (Real.exp (-(α 1 + α 2 + α 3 ^ 2 / (α 0 + α 3))) : ℂ) * cMeanP d α

/-- **The subtraction term of the block `Q`, with sharp damping**, the mirror image of
`cTermSharpP`. Its damping is `exp (-(α₁ + α₀))`. -/
noncomputable def cTermSharpQ (d : ℂ) (α : Fin 8 → ℝ) : ℂ := cTermSharpP d (cSwap α)

/-- **The subtracted density of f3c with sharp damping**, with the forest `{1, P, Q}`. -/
noncomputable def cSharp (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  cBare d α - cTermSharpP d α - cTermSharpQ d α

variable {α : Fin 8 → ℝ}

/-- The sharp density is the pilot density plus the change of the two subtraction terms. -/
theorem cSharp_eq (d : ℂ) (α : Fin 8 → ℝ) : cSharp d α = cSub d α +
    ((cTermP d α - cTermSharpP d α) + (cTermP d (cSwap α) - cTermSharpP d (cSwap α))) := by
  unfold cSharp cSub cTermSharpQ cTermQ; ring

theorem measurable_cTermSharpP (d : ℂ) : Measurable (cTermSharpP d) := by
  have := measurable_cUP; have := measurable_cMeanP d
  unfold cTermSharpP; fun_prop

theorem measurable_cTermSharpQ (d : ℂ) : Measurable (cTermSharpQ d) :=
  (measurable_cTermSharpP d).comp measurable_cSwap

/-- **The sharp density is measurable in the parameters.** -/
theorem measurable_cSharp (d : ℂ) : Measurable (cSharp d) :=
  ((measurable_cBare d).sub (measurable_cTermSharpP d)).sub (measurable_cTermSharpQ d)

theorem continuous_cTermSharpP (hU : cUP α * (α 0 + α 3) ≠ 0) :
    Continuous fun d => cTermSharpP d α := by
  have : Continuous fun d : ℂ => ((cUP α * (α 0 + α 3) : ℝ) : ℂ) ^ (-d / 2) :=
    (by fun_prop : Continuous fun d : ℂ => -d / 2).const_cpow (Or.inl (by exact_mod_cast hU))
  have := continuous_cG (cP22 α) (cP23 α) (cP33 α)
  unfold cTermSharpP cMeanP; fun_prop

/-- **The sharp density is continuous in the dimension at every positive parameter point.** -/
theorem continuous_cSharp (h : ∀ i, 0 < α i) : Continuous fun d => cSharp d α := by
  have hs := cSwap_pos h
  exact ((continuous_cBare (cU_pos h).ne').sub
    (continuous_cTermSharpP (mul_pos (cUP_pos h) (add_pos (h 0) (h 3))).ne')).sub
    (continuous_cTermSharpP (mul_pos (cUP_pos hs) (add_pos (hs 0) (hs 3))).ne')

end QED.ThreeLoopE.SetEF3c
