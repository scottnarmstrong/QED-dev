/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeValues
public import QED.ThreeLoopE.SetEF3iMasters
public import QED.ThreeLoopE.SetEF3iNum
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEF3cJBridge
import QED.ThreeLoopE.SetEF3cJMasters
import QED.ThreeLoopE.SetEFamilyKit
import QED.ThreeLoopE.SetEI4Families
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The bridge of `f3i`

* `f3cLRI11_of_num2`: `∫ k₂² / (D₃ D₄ D₅ D₇)` of `f3c` is `I₁₁`, from one relation between the
  numerators (`f3cJ_num2`), the reduction `f3cX` and the corner symmetries.
* `f3iVal_I11`: the numerator master of `f3i` is the physical value of `I₁₁`.
* `f3iVal_bridge`: the target value of `f3i` is the certified combination of values `J` of `f3c`
  which have the physical values at the masters of `f3i`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- `(d - 2)² (d - 3)`, a twelfth of `f3cXDen`. -/
private def s : Poly := [-12, 16, -7, 1]

/-- The numerator `D₂` over `D₃ D₄ D₅ D₇` in the numerators `D₈`, `D₉` and the corners. -/
private def num2 : LinComb :=
  [([0, -1, 1, 1, 1, 0, 1, 0, 0], [6]), ([0, 0, 0, 1, 1, 0, 1, 0, 0], [1]),
    ([0, 0, 1, 1, 1, 0, 1, -1, 0], [-3]), ([0, 0, 1, 1, 1, 0, 1, 0, -1], [3]),
    ([0, 0, 1, 1, 1, 0, 1, 0, 0], [-16])]

/-- The corner symmetries which are used, with their multipliers. -/
private def syms : List ((List ℕ × List ℤ) × Poly) :=
  [(([0, 1, 2, 3, 5, 7, 4, 6, 8], [0, 0, 0, 1, 1, 0, 1, 0, 0]), Poly.mul [4] s),
    (([0, 2, 1, 3, 5, 4, 7, 6, 8], [0, 0, 1, 1, 1, 0, 1, 0, 0]), Poly.mul [32] s),
    (([0, 2, 1, 3, 5, 4, 7, 6, 8], [1, 0, 1, 0, 1, 0, 1, 0, 0]), [240, -296, 120, -16]),
    (([0, 1, 2, 4, 5, 3, 6, 7, 8], [0, 1, 1, 1, 0, 0, 1, 0, 0]), [240, -296, 120, -16]),
    (([0, 1, 2, 3, 5, 4, 6, 7, 8], [0, 1, 1, 0, 1, 0, 1, 0, 0]), [-240, 296, -120, 16])]

private theorem syms_mem : ∀ e ∈ syms, e.1 ∈ f3cSyms := by decide +kernel

private theorem check : bridgeCheck
    ((f3cN2, Poly.mul [24] s) :: LinComb.smul [-24, 20, -4] f3cLRI11Num)
    ((num2, Poly.mul [4] s) ::
      (LinComb.smul f3cXDen f3cXTarget ++ f3cXMasters.map fun m => (m.1, Poly.neg m.2), [-1]) ::
      syms.map fun e => (symRel e.1.1 e.1.2, e.2)) = true := by
  decide +kernel

private theorem eval_LRI11Num (J : (Fin f3c.nProp → ℤ) → ℂ → ℂ) {d : ℂ} (h2 : d - 2 ≠ 0) :
    LinComb.eval (fun l => J (toVec f3c.nProp l) d) d f3cLRI11Num =
      6 * (d - 2) * f3cLRI11 J d := by
  simp only [f3cLRI11Num, LinComb.eval, Poly.eval, f3cLRI11]
  push_cast
  field_simp
  ring

/-- **`I₁₁` in `f3c`**, for any values `J` with the reduction `f3cX`, the corner symmetries and the
relation of the numerator `D₂`. -/
theorem f3cLRI11_of_num2 {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {d : ℂ}
    (hqx : Poly.eval d f3cXDen ≠ 0)
    (hX : (f3cXTarget.map fun t => Poly.eval d t.2 * J (toVec f3c.nProp t.1) d).sum =
      (f3cXMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cXDen * J (toVec f3c.nProp m.1) d).sum)
    (hs : f3cSymsHold J d) (hn : LinComb.eval (fun l => J (toVec f3c.nProp l) d) d
      [([0, -1, 1, 1, 1, 0, 1, 0, 0], [6]), ([0, 0, 0, 1, 1, 0, 1, 0, 0], [1]),
        ([0, 0, 1, 1, 1, 0, 1, -1, 0], [-3]), ([0, 0, 1, 1, 1, 0, 1, 0, -1], [3]),
        ([0, 0, 1, 1, 1, 0, 1, 0, 0], [-16])] = 0) :
    J (toVec f3c.nProp f3cN2) d = f3cLRI11 J d := by
  have hc := eval_eq_zero_of_bridgeCheck (fun l => J (toVec f3c.nProp l) d) d check (by
    intro r hr
    simp only [List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | rfl | ⟨e, he, rfl⟩
    · exact hn
    · exact eval_combo_of_reduction (fun l => J (toVec f3c.nProp l) d) d _ _ _ hqx hX
    · exact symRel_eval (hs _ (syms_mem e he)))
  rw [f3cXDen_eval] at hqx
  have h2 : d - 2 ≠ 0 := fun h => hqx (by rw [h]; ring)
  rw [LinComb.eval_cons, LinComb.eval_smul, eval_LRI11Num J h2, Poly.eval_mul] at hc
  simp only [s, Poly.eval] at hc
  push_cast at hc
  refine mul_left_cancel₀ hqx ?_
  linear_combination hc / 2

/-- **The bridge of `f3i`** at one `d`, to values `J` of `f3c` with the same corner masters and
with `I₁₁` as the numerator master. -/
theorem f3iVal_bridge_of_cross {d : ℂ} (hd : Irr d) (h2 : d - 2 ≠ 0)
    (hq : Poly.eval d f3iDen ≠ 0) {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (hx : f3iCrossHold f3iVal J d) (h11 : f3iVal (toVec f3i.nProp f3iNI) d = f3cLRI11 J d) :
    setETargetValue f3i f3iTarget f3iVal d = setEBridgeRhs f3iBridgeLR f3iBridgeDen J d := by
  have h6 : Poly.eval d [-12, 6] = 6 * (d - 2) := by
    simp only [Poly.eval]; push_cast; ring
  have happ (L M : LinComb) : LinComb.eval (fun l => J (toVec f3c.nProp l) d) d (L ++ M) =
      LinComb.eval (fun l => J (toVec f3c.nProp l) d) d L +
        LinComb.eval (fun l => J (toVec f3c.nProp l) d) d M := by simp [LinComb.eval_eq_sum]
  rw [setETargetValue, setEBridgeRhs, f3iVal_reduction hd hq,
    f3i_sum_split (fun m : List ℤ × Poly => m.1 == f3iNI)]
  change (f3iCorners.map _).sum + _ = _
  rw [bridge_sum_relabel hx f3iToLR_mem fun p => Poly.eval d p / Poly.eval d f3iDen,
    sum_map_div_mul (fun l => J (toVec f3c.nProp l) d) d, f3iNumCoeff_spec,
    sum_map_div_mul (fun l => J (toVec f3c.nProp l) d) d, f3iBridgeLR, LinComb.eval_ofTerms,
    happ, LinComb.eval_smul, LinComb.eval_smul, eval_LRI11Num J h2, f3iBridgeDen,
    Poly.eval_mul, h6]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h11]
  field_simp
  ring

/-- **The numerator master of `f3i`** is `I₁₁`, in the basis of set (e). -/
theorem f3iVal_I11 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp f3iNI) (4 - 2 * ε) = Gamma (1 + ε) ^ 3 *
      (4 / 3 * setEPhysicalMasters.I12 ε
        - (2 * (4 - 2 * ε) - 5) / (3 * (4 - 2 * ε - 2)) * setEPhysicalMasters.I14 ε
        - setEPhysicalMasters.I18 ε / 6) := by
  filter_upwards [eventually_eval_ne_zero (q := f3cXDen) (by decide +kernel), f3cJ_I12, f3cJ_I14,
    f3cJ_I18] with ε hqx h12 h14 h18 hd
  rw [f3iVal_numMaster hd, f3cLRI11_of_num2 hqx (f3cJ_reductionX hd hqx) (f3cJ_symsHold hd)
    (f3cJ_num2 hd), f3cLRI11, h12 hd, h14 hd, h18 hd]
  ring

/-- **The bridge of `f3i`** to any values `J` of `f3c` with the physical values at its masters. -/
theorem f3iVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε →
    J (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε →
    J (toVec f3c.nProp f3cLRI10) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I10 ε) →
    J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) →
    J (toVec f3c.nProp f3cLRI17) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I17 ε →
    J (toVec f3c.nProp f3cLRI12) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I12 ε →
    J (toVec f3c.nProp f3cLRI4) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε →
    J (toVec f3c.nProp f3cLRI13) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I13 ε →
    setETargetValue f3i f3iTarget f3iVal (4 - 2 * ε) =
      setEBridgeRhs f3iBridgeLR f3iBridgeDen J (4 - 2 * ε) := by
  filter_upwards [eventually_eval_ne_zero f3iDen_ne_zero,
    eventually_eval_ne_zero (q := [-2, 1]) (by decide), f3iVal_I16, f3iVal_I14, f3iVal_I10,
    f3iVal_I18, f3iVal_I17, f3iVal_I12, f3iVal_I4, f3iVal_I13, f3iVal_I11]
    with ε hq h2 h16 h14 h10 h18 h17 h12 h4 h13 h11
  intro hd J j16 j14 j10 j18 j17 j12 j4 j13
  refine f3iVal_bridge_of_cross hd (fun h => h2 ?_) hq (fun p hp => ?_)
    ((h11 hd).trans (by rw [f3cLRI11, j12, j14, j18]; ring))
  · simp only [Poly.eval]; push_cast; linear_combination h
  have hl : f3iToLR = [
      ([1, 1, 0, 0, 1, 0, 1, 0, 0], f3cLRI16), ([0, 1, 1, 0, 1, 0, 1, 0, 0], f3cLRI14),
      ([1, 1, 1, 0, 1, 0, 1, 0, 0], f3cLRI10), ([0, 0, 0, 1, 1, 0, 1, 0, 0], f3cLRI18),
      ([1, 1, 1, 0, 0, 1, 0, 0, 0], f3cLRI17), ([1, 0, 0, 0, 1, 1, 1, 0, 0], f3cLRI12),
      ([1, 1, 1, 0, 1, 1, 1, 0, 0], f3cLRI4), ([0, 0, 0, 1, 1, 1, 1, 0, 0], f3cLRI13)] := by
    decide +kernel
  rw [hl] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h16 hd).trans j16.symm
  · exact (h14 hd).trans j14.symm
  · exact (h10 hd).trans j10.symm
  · exact (h18 hd).trans j18.symm
  · exact (h17 hd).trans j17.symm
  · exact (h12 hd).trans j12.symm
  · exact (h4 hd).trans j4.symm
  · exact (h13 hd).trans j13.symm

/-- **The bridge of `f3i` to the value function of `f3c`**, the field `eI` of `SetEBridgeEqs`. -/
theorem f3iVal_bridge_f3cJ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    setETargetValue f3i f3iTarget f3iVal (4 - 2 * ε) =
      setEBridgeRhs f3iBridgeLR f3iBridgeDen f3cJ (4 - 2 * ε) := by
  filter_upwards [f3iVal_bridge, f3cJ_I16, f3cJ_I14, f3cJ_I10, f3cJ_I18, f3cJ_I17, f3cJ_I12,
    f3cJ_I4, f3cJ_I13] with ε h h16 h14 h10 h18 h17 h12 h4 h13 hd
  exact h hd f3cJ (h16 hd) (h14 hd) (h10 hd) (h18 hd) (h17 hd) (h12 hd) (h4 hd) (h13 hd)

end QED.ThreeLoopE
