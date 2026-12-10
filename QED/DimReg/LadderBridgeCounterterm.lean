/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.OneLoopBridge
public import QED.DimReg.TwoLoopSEVal
public import QED.DimReg.LadderBridgeNumerator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The one-loop on-shell counterterm of the ladder bridge

The DR Ward convention identifies the vertex counterterm with the
one-loop wave-function counterterm. At (m=1), the Dirac projection
is ((d-1)Gamma(2-d/2)/(4(d-3))) in units of (alpha/pi) before
the measure conversion of `QED/DimReg/OneLoopBridge.lean`. The
counterterm uses its negative.

The formula is given in terms of the one-loop tadpole, with the pole
and finite Laurent coefficients expressed after extracting the common
analytic factor `(4π)^ε * Γ(1 + ε)`.
-/

public section

namespace QED.DimReg.LadderBridge

open Complex Filter Topology
open QED.DimReg.OneLoopBridge (val_zero_one)
open QED.DimReg.TwoLoopSESector (Irr)

/-- The on-shell DR vertex counterterm in units of `α/π`. -/
@[expose] noncomputable def delta1DR (d : ℂ) : ℂ :=
  -((4 * Real.pi : ℂ) ^ ladderEpsilon d) * ((d - 1) / (4 * (d - 3))) *
    Gamma (ladderEpsilon d)

/-- The one-loop counterterm as a multiple of the continued tadpole label. -/
theorem delta1DR_eq_tadpole {d : ℂ} (hd : Irr d) :
    delta1DR d = -((4 * Real.pi : ℂ) ^ ladderEpsilon d) *
      ((d - 2) * (d - 1) / (8 * (d - 3))) *
      QED.DimReg.OneLoopSchwinger.val ![0, 1] d := by
  have hdZ (n : ℤ) : d ≠ n := by
    exact_mod_cast hd (n : ℚ)
  have he : 1 - d / 2 ≠ 0 := by
    intro he
    apply hdZ 2
    push_cast
    linear_combination -2 * he
  rw [delta1DR, val_zero_one hdZ, ladderEpsilon,
    show (2 - d / 2) = (1 - d / 2) + 1 by ring, Gamma_add_one _ he]
  have h3 : d - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdZ 3)
  field_simp
  ring

/-- Exact pole subtraction in the measure and Gamma normalization of the one-loop bridge. -/
theorem delta1DR_laurent {d : ℂ} (h4 : d ≠ 4) (h3 : d ≠ 3) :
    delta1DR d = (4 * Real.pi : ℂ) ^ ladderEpsilon d * Gamma (1 + ladderEpsilon d) *
      (-(3 : ℂ) / (4 * ladderEpsilon d) - 1 / (d - 3)) := by
  have he : ladderEpsilon d ≠ 0 := by
    unfold ladderEpsilon
    intro h
    apply h4
    linear_combination -2 * h
  have hd : d - 3 ≠ 0 := sub_ne_zero.mpr h3
  rw [delta1DR, add_comm 1 (ladderEpsilon d), Gamma_add_one _ he]
  field_simp
  unfold ladderEpsilon
  ring

/-- The regular term after pole subtraction has value `-1` at four dimensions. -/
theorem tendsto_delta1DR_regular :
    Tendsto (fun d : ℂ => -1 / (d - 3)) (𝓝 4) (𝓝 (-1)) := by
  have hc : ContinuousAt (fun d : ℂ => -1 / (d - 3)) 4 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  have h : (-1 : ℂ) / (4 - 3) = -1 := by norm_num
  simpa only [h] using hc.tendsto

end QED.DimReg.LadderBridge
