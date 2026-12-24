/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterV1a
public import QED.ChainProof.SetECtV1NA
public import QED.ThreeLoopE.SetEPackSplit
import Mathlib.Tactic.Ring

/-!
# The numerator of the counterterm function and that of the mass row of f2a

The numerator `v1aN` of `ctTwoA 3 (f2aV1pTarget ++ ctF2aV1pRem)` is `-128 (d - 1) (d - 2)` times
the numerator `V1a.uN` of the mass insertions of f3b and f3g, as a polynomial in the atoms.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj.V1a

/-- `-128 (d - 1) (d - 2)` in the atom `d / 2`. -/
def fac : CPoly :=
  [([], -256), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 768),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], -512)]

/-- The parameters of the comparison. -/
def linkPar : Pack.Par :=
  ⟨[3, 3, 3, 1, 1, 6, 6, 11, 11, 7, 13], [2, 2, 2, 0, 0, 5, 5, 10, 10, 6, 10], 1001, 40⟩

private theorem link0 : Pack.mulEq linkPar fac [(6, 6), (7, 11)] (Pack.part 5 0 v1aN)
    (Pack.part 5 0 uN) = true := by decide +kernel

private theorem link1 : Pack.mulEq linkPar fac [(6, 6), (7, 11)] (Pack.part 5 1 v1aN)
    (Pack.part 5 1 uN) = true := by decide +kernel

private theorem link2 : Pack.mulEq linkPar fac [(6, 6), (7, 11)] (Pack.part 5 2 v1aN)
    (Pack.part 5 2 uN) = true := by decide +kernel

private theorem link3 : Pack.mulEq linkPar fac [(6, 6), (7, 11)] (Pack.part 5 3 v1aN)
    (Pack.part 5 3 uN) = true := by decide +kernel

private theorem link4 : Pack.mulEq linkPar fac [(6, 6), (7, 11)] (Pack.part 5 4 v1aN)
    (Pack.part 5 4 uN) = true := by decide +kernel

private theorem link5 : Pack.mulEq linkPar fac [(6, 6), (7, 11)] (Pack.part 5 5 v1aN)
    (Pack.part 5 5 uN) = true := by decide +kernel

private theorem link_deg : (v1aN.all (fun t => Nat.blt (t.1.getD 5 0) 6) &&
    uN.all fun t => Nat.blt (t.1.getD 5 0) 6) = true := by decide +kernel

/-- **The numerator of the counterterm function** is a multiple of `uN`. The kernel compares the
parts with the powers `0, .., 5` of `R₀₀` one after the other, to use less memory. -/
theorem v1aN_uN : Pack.mulEq linkPar fac [(5, 6), (6, 6), (7, 11)] v1aN uN = true := by
  have h := link_deg
  rw [Bool.and_eq_true] at h
  rw [Pack.mulEq, h.1, h.2, Bool.true_and, Bool.true_and, List.all_eq_true]
  intro k hk
  have hk := List.mem_range.1 hk
  match k, hk with
  | 0, _ => exact link0
  | 1, _ => exact link1
  | 2, _ => exact link2
  | 3, _ => exact link3
  | 4, _ => exact link4
  | 5, _ => exact link5

/-- **Control**: with the constant part of the factor alone the comparison fails, already for the
highest power of `R₀₀`. -/
theorem v1aN_uN_control : Pack.mulEq linkPar [([], -256)] [(6, 6), (7, 11)] (Pack.part 5 5 v1aN)
    (Pack.part 5 5 uN) = false := by
  decide +kernel

/-- The value of the numerator of the counterterm function. -/
theorem massVal_v1aN {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal crossMom v1aN d a b = -128 * (d - 1) * (d - 2) * massVal crossMom uN d a b := by
  rw [massVal_comb (by decide) (N := v1aN) (P₁ := uN) (P₂ := []) (c₁ := fac) (c₂ := [])
    (fun v => by rw [Pack.eval_of_mulEq _ v1aN_uN]; simp [CPoly.eval_nil])
    (by decide) (by decide) hd ha hb]
  simp [fac, CPoly.eval, Mono.eval]
  ring

end QED.ChainProof.SetECrossMaj.V1a
