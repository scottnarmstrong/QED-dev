/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3dMasters
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The bridge of `f3d`

`f3dVal_bridge`: the target value of `f3d` is the certified combination of values `J` of `f3c`
which have the physical values at the masters of `f3d`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The bridge of `f3d`** to any values `J` of `f3c` with the physical values at its masters.
**Conditional**: the first hypothesis after `J` is the physical value of the master `I₄` of `f3d`.
It is not proved here. -/
theorem f3dVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    f3dVal (toVec f3d.nProp [1, 1, 1, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε →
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
    J (toVec f3c.nProp f3cLRI17) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I17 ε →
    J (toVec f3c.nProp f3cLRI6) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I6 ε →
    J (toVec f3c.nProp f3cLRI9) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I9 ε) →
    J (toVec f3c.nProp f3cLRI5) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I5 ε →
    J (toVec f3c.nProp f3cLRI4) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε →
    J (toVec f3c.nProp f3cLRI2) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I2 ε →
    J (toVec f3c.nProp f3cLRI13) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I13 ε →
    J (toVec f3c.nProp f3cLRI8) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I8 ε) →
    setETargetValue f3d f3dTarget f3dVal (4 - 2 * ε) = (f3dBridgeLR.map fun m =>
      Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) f3dDen *
        J (toVec f3c.nProp m.1) (4 - 2 * ε)).sum := by
  filter_upwards [eventually_eval_ne_zero f3dDen_ne_zero,
    f3dVal_I16, f3dVal_I18, f3dVal_I14, f3dVal_I10, f3dVal_I12, f3dVal_I7, f3dVal_I15, f3dVal_I17,
    f3dVal_I6, f3dVal_I9, f3dVal_I5, f3dVal_I2, f3dVal_I13, f3dVal_I8]
    with ε hq h16 h18 h14 h10 h12 h7 h15 h17 h6 h9 h5 h2 h13 h8
  intro hd J v4 j16 j18 j14 j10 j12 j7 j15 j17 j6 j9 j5 j4 j2 j13 j8
  rw [setETargetValue, f3dVal_reduction hd hq]
  have hl : f3dToLR = [
      ([0, 1, 1, 1, 0, 0, 1, 0, 0], f3cLRI16), ([0, 0, 0, 1, 0, 0, 1, 1, 0], f3cLRI18),
      ([1, 0, 1, 0, 1, 0, 1, 0, 0], f3cLRI14), ([1, 1, 1, 0, 1, 0, 1, 0, 0], f3cLRI10),
      ([0, 0, 1, 1, 1, 0, 1, 0, 0], f3cLRI12), ([1, 1, 1, 1, 1, 0, 1, 0, 0], f3cLRI7),
      ([0, 0, 0, 1, 1, 0, 1, 1, 0], f3cLRI15), ([1, 1, 1, 0, 0, 1, 0, 0, 0], f3cLRI17),
      ([1, 1, 1, 1, 0, 1, 0, 1, 0], f3cLRI6), ([0, 1, 1, 1, 0, 1, 1, 0, 0], f3cLRI9),
      ([0, 1, 1, 1, 0, 1, 1, 1, 0], f3cLRI5), ([1, 1, 1, 0, 1, 1, 1, 0, 0], f3cLRI4),
      ([0, 1, 1, 1, 1, 1, 1, 0, 0], f3cLRI2), ([0, 0, 0, 0, 1, 1, 1, 1, 0], f3cLRI13),
      ([0, 0, 0, 1, 1, 1, 1, 1, 0], f3cLRI8)] := by
    decide +kernel
  have hx : f3dCrossHold f3dVal J (4 - 2 * ε) := by
    intro p hp
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h16 hd).trans j16.symm
    · exact (h18 hd).trans j18.symm
    · exact (h14 hd).trans j14.symm
    · exact (h10 hd).trans j10.symm
    · exact (h12 hd).trans j12.symm
    · exact (h7 hd).trans j7.symm
    · exact (h15 hd).trans j15.symm
    · exact (h17 hd).trans j17.symm
    · exact (h6 hd).trans j6.symm
    · exact (h9 hd).trans j9.symm
    · exact (h5 hd).trans j5.symm
    · exact v4.trans j4.symm
    · exact (h2 hd).trans j2.symm
    · exact (h13 hd).trans j13.symm
    · exact (h8 hd).trans j8.symm
  exact bridge_sum_relabel hx f3dToLR_mem fun p =>
    Poly.eval (4 - 2 * ε) p / Poly.eval (4 - 2 * ε) f3dDen

end QED.ThreeLoopE
