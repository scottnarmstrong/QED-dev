/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3bMasters
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The bridge of `f3b`

`f3bVal_bridge`: the target value of `f3b` is the certified combination of values `J` of `f3c`
which have the physical values at the masters of `f3b`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The bridge of `f3b`** to any values `J` of `f3c` with the physical values at its masters. -/
theorem f3bVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε →
    J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) →
    J (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε →
    J (toVec f3c.nProp f3cLRI10) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I10 ε) →
    J (toVec f3c.nProp f3cLRI12) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I12 ε →
    J (toVec f3c.nProp f3cLRI7) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I7 ε →
    J (toVec f3c.nProp f3cLRI15) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I15 ε →
    setETargetValue f3b f3bTarget f3bVal (4 - 2 * ε) = (f3bBridgeLR.map fun m =>
      Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) f3bDen *
        J (toVec f3c.nProp m.1) (4 - 2 * ε)).sum := by
  filter_upwards [eventually_eval_ne_zero f3bDen_ne_zero,
    f3bVal_I16, f3bVal_I18, f3bVal_I14, f3bVal_I10, f3bVal_I12, f3bVal_I7, f3bVal_I15]
    with ε hq h16 h18 h14 h10 h12 h7 h15
  intro hd J j16 j18 j14 j10 j12 j7 j15
  rw [setETargetValue, f3bVal_reduction hd hq]
  have hl : f3bToLR = [
      ([0, 1, 1, 1, 0, 0, 1, 0, 0], f3cLRI16), ([0, 0, 0, 1, 0, 1, 1, 0, 0], f3cLRI18),
      ([1, 0, 1, 0, 1, 0, 1, 0, 0], f3cLRI14), ([1, 1, 1, 0, 1, 0, 1, 0, 0], f3cLRI10),
      ([0, 0, 1, 1, 1, 0, 1, 0, 0], f3cLRI12), ([1, 1, 1, 1, 1, 0, 1, 0, 0], f3cLRI7),
      ([0, 0, 0, 1, 1, 1, 1, 0, 0], f3cLRI15)] := by
    decide +kernel
  have hx : f3bCrossHold f3bVal J (4 - 2 * ε) := by
    intro p hp
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h16 hd).trans j16.symm
    · exact (h18 hd).trans j18.symm
    · exact (h14 hd).trans j14.symm
    · exact (h10 hd).trans j10.symm
    · exact (h12 hd).trans j12.symm
    · exact (h7 hd).trans j7.symm
    · exact (h15 hd).trans j15.symm
  exact bridge_sum_relabel hx f3bToLR_mem fun p =>
    Poly.eval (4 - 2 * ε) p / Poly.eval (4 - 2 * ε) f3bDen

end QED.ThreeLoopE
