/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3jMasters
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The bridge of `f3j`

`f3jVal_bridge`: the target value of `f3j` is the certified combination of values `J` of `f3c`
which have the physical values at the masters of `f3j`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The bridge of `f3j`** to any values `J` of `f3c` with the physical values at its masters. -/
theorem f3jVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    J (toVec f3c.nProp f3cLRI17) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I17 ε →
    J (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε →
    J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε →
    J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) →
    setETargetValue f3j f3jTarget f3jVal (4 - 2 * ε) = (f3jBridgeLR.map fun m =>
      Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) f3jDen *
        J (toVec f3c.nProp m.1) (4 - 2 * ε)).sum := by
  filter_upwards [eventually_eval_ne_zero f3jDen_ne_zero,
    f3jVal_I17, f3jVal_I14, f3jVal_I16, f3jVal_I18]
    with ε hq h17 h14 h16 h18
  intro hd J j17 j14 j16 j18
  rw [setETargetValue, f3jVal_reduction hd hq]
  have hl : f3jToLR = [
      ([1, 1, 1, 0, 0, 1, 0, 0, 0], f3cLRI17), ([0, 1, 1, 1, 0, 1, 0, 0, 0], f3cLRI14),
      ([1, 1, 0, 0, 1, 1, 0, 0, 0], f3cLRI16), ([0, 0, 0, 1, 1, 1, 0, 0, 0], f3cLRI18)] := by
    decide +kernel
  have hx : f3jCrossHold f3jVal J (4 - 2 * ε) := by
    intro p hp
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with
      rfl | rfl | rfl | rfl
    · exact (h17 hd).trans j17.symm
    · exact (h14 hd).trans j14.symm
    · exact (h16 hd).trans j16.symm
    · exact (h18 hd).trans j18.symm
  exact bridge_sum_relabel hx f3jToLR_mem fun p =>
    Poly.eval (4 - 2 * ε) p / Poly.eval (4 - 2 * ε) f3jDen

end QED.ThreeLoopE
