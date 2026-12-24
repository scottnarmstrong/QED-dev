/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3gMasters
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The bridge of `f3g`

`f3gVal_bridge`: the target value of `f3g` is the certified combination of values `J` of `f3c`
which have the physical values at the masters of `f3g`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The bridge of `f3g`** to any values `J` of `f3c` with the physical values at its masters.
**Conditional**: the first hypothesis after `J` says that the numerator relations `f3gNumRels` hold
for `f3gVal`. They are not proved here. -/
theorem f3gVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    (∀ e ∈ f3gNumRels, LinComb.eval (fun l => f3gVal (toVec f3g.nProp l) (4 - 2 * ε))
      (4 - 2 * ε) e.1 = 0) →
    J (toVec f3c.nProp f3cLRI17) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I17 ε →
    J (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε →
    J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) →
    J (toVec f3c.nProp f3cLRI12) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I12 ε →
    J (toVec f3c.nProp f3cLRI6) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I6 ε →
    J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε →
    J (toVec f3c.nProp f3cLRI15) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I15 ε →
    setETargetValue f3g f3gTarget f3gVal (4 - 2 * ε) = (f3gBridgeLR.map fun m =>
      Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) f3gDen *
        J (toVec f3c.nProp m.1) (4 - 2 * ε)).sum := by
  filter_upwards [eventually_eval_ne_zero f3gDen_ne_zero,
    f3gVal_I17, f3gVal_I14, f3gVal_I18, f3gVal_I12, f3gVal_I6, f3gVal_I16, f3gVal_I15]
    with ε hq h17 h14 h18 h12 h6 h16 h15
  intro hd J hn j17 j14 j18 j12 j6 j16 j15
  rw [setETargetValue, f3gVal_reduction hd hq hn]
  have hl : f3gToLR = [
      ([1, 1, 1, 0, 0, 1, 0, 0, 0], f3cLRI17), ([0, 1, 1, 1, 0, 1, 0, 0, 0], f3cLRI14),
      ([0, 0, 0, 1, 0, 1, 1, 0, 0], f3cLRI18), ([0, 0, 1, 1, 0, 1, 1, 0, 0], f3cLRI12),
      ([1, 1, 1, 1, 0, 1, 1, 0, 0], f3cLRI6), ([1, 1, 0, 0, 1, 1, 0, 0, 0], f3cLRI16),
      ([0, 0, 0, 1, 1, 1, 1, 0, 0], f3cLRI15)] := by
    decide +kernel
  have hx : f3gCrossHold f3gVal J (4 - 2 * ε) := by
    intro p hp
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h17 hd).trans j17.symm
    · exact (h14 hd).trans j14.symm
    · exact (h18 hd).trans j18.symm
    · exact (h12 hd).trans j12.symm
    · exact (h6 hd).trans j6.symm
    · exact (h16 hd).trans j16.symm
    · exact (h15 hd).trans j15.symm
  exact bridge_sum_relabel hx f3gToLR_mem fun p =>
    Poly.eval (4 - 2 * ε) p / Poly.eval (4 - 2 * ε) f3gDen

end QED.ThreeLoopE
