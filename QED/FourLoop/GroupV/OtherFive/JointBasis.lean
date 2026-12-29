/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointSelection
public import QED.FourLoop.GroupV.OtherFive.FunctionLabels

/-!
# The actual 857 functions of the joint path

The generated path is already in closed order. This module identifies
its normalized functions with the combinations of host labels used
by the Laurent reduction.
-/

open Filter Topology
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- The specified 857 functions, in the same normalization as both endpoint tables. -/
noncomputable def G (t : ℝ) (i : Fin 857) : ℝ := OtherFive.fnT i t

/-- All host labels of the generated functions have the required seed digits. -/
theorem seeds (i : Fin 857) :
    (OtherFive.hostTerms i).all (fun u => seedTest u.1) = true := by
  have h := OtherFive.isSeedLabel_hostCombination i i.isLt
  rw [OtherFive.hostCombination, List.all_map] at h
  exact h

/-- The concrete functions, with the degree read from the checked layout. -/
def model : Family 857 where
  terms i := OtherFive.hostTerms i
  power := degree
  tests := seeds

/-- The divisor from the index agrees with the one from the generated function. -/
theorem denominators : ∀ i : Fin 857, divisor i = OtherFive.hostDenominator i := by decide +kernel

/-- Equality with the denominators in the generated host sums. -/
theorem den_eq (i : Fin 857) : model.den i = OtherFive.hostDenominator i := denominators i

/-- The combinations used in the path tables. -/
theorem side_eq (i : Fin 857) : model.side i = OtherFive.hostCombination i := rfl

/-- The rational coefficients on the shell are exactly the ones in the generated file. -/
theorem q_eq (i : Fin 857) (y : ℕ) : model.q i y = OtherFive.shellCoefficient i y := by
  rw [Family.q, den_eq]
  rfl

/-- The extension is already proved on every path row. -/
theorem regular (i : Fin 857) : Regular (model.side i) :=
  fun _ hz => OtherFive.ext_of_extTest (OtherFive.extTest_hostCombination i i.isLt)
    le_rfl toFour_irr_real hz

/-- The exact path selected from the system of 857 equations. -/
def select (P : Equations model) : Selection P := .direct P fun _ => rfl

/-- All places used by the readout are convergent, including the exceptional identifier 109398. -/
theorem final_converges : ∀ k : Fin 283, OtherFive.fnConv (shellSlot k) = true := by decide +kernel

/-- The limit of the normalized combination on using a raw label limit. -/
theorem normalized (i : Fin 857) {z L : ℝ} (hz : z ≤ 1)
    (h : Tendsto (fun d => OtherFive.probAll.packVal 14 d z (OtherFive.fnKey i))
      toFour (𝓝 (L : ℂ))) :
    Tendsto (fun d => Path.sideVal (model.side i) d z / model.den i)
      toFour (𝓝 ((OtherFive.half i * L : ℝ) : ℂ)) := by
  rw [den_eq, side_eq, Complex.ofReal_mul]
  refine (h.const_mul (OtherFive.half i : ℂ)).congr' ?_
  filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d hd hd'
  exact (OtherFive.sideVal_hostCombination i.isLt hd hd' hz).symm

/-- The path value is the generated real function wherever the raw limit exists. -/
theorem value_of_limit (i : Fin 857) {t L : ℝ} (ht : 0 ≤ t)
    (h : Tendsto (fun d => OtherFive.probAll.packVal 14 d (1 - t) (OtherFive.fnKey i))
      toFour (𝓝 (L : ℂ))) : model.value t i = OtherFive.fnT i t := by
  rw [OtherFive.fnT_eq h]
  apply Tendsto.limUnder_eq
  have h1 := (Complex.continuous_re.tendsto _).comp (normalized i (sub_le_self _ ht) h)
  simpa only [Function.comp_def, Complex.div_natCast_re, Complex.ofReal_re] using h1

end QED.FourLoop.GroupV.OtherFive.Basis
