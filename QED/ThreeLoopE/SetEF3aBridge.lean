/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3aMasters
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The bridge of `f3a`

`f3aVal_bridge`: the target value of `f3a` is the certified combination of values `J` of `f3c`
which have the physical values at the masters of `f3a`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The bridge of `f3a`** to any values `J` of `f3c` with the physical values at its masters.
**Conditional**: the first hypothesis after `J` says that the numerator relations `f3aNumRels` hold
for `f3aVal`. They are not proved here. -/
theorem f3aVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    (∀ e ∈ f3aNumRels, LinComb.eval (fun l => f3aVal (toVec f3a.nProp l) (4 - 2 * ε))
      (4 - 2 * ε) e.1 = 0) →
    J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) →
    J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε →
    J (toVec f3c.nProp f3cLRI15) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I15 ε →
    J (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε →
    J (toVec f3c.nProp f3cLRI10) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I10 ε) →
    J (toVec f3c.nProp f3cLRI12) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I12 ε →
    J (toVec f3c.nProp f3cLRI7) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I7 ε →
    J (toVec f3c.nProp f3cLRI13) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I13 ε →
    J (toVec f3c.nProp f3cLRI3) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I3 ε →
    J (toVec f3c.nProp f3cLRI8) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I8 ε) →
    setETargetValue f3a f3aTarget f3aVal (4 - 2 * ε) = (f3aBridgeLR.map fun m =>
      Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) f3aDen *
        J (toVec f3c.nProp m.1) (4 - 2 * ε)).sum := by
  filter_upwards [eventually_eval_ne_zero f3aDen_ne_zero,
    f3aVal_I18, f3aVal_I16, f3aVal_I15, f3aVal_I14, f3aVal_I10, f3aVal_I12, f3aVal_I7, f3aVal_I13,
    f3aVal_I3, f3aVal_I8]
    with ε hq h18 h16 h15 h14 h10 h12 h7 h13 h3 h8
  intro hd J hn j18 j16 j15 j14 j10 j12 j7 j13 j3 j8
  rw [setETargetValue, f3aVal_reduction hd hq hn]
  have hl : f3aToLR = [
      ([0, 0, 0, 1, 0, 1, 0, 1, 0], f3cLRI18), ([1, 1, 0, 0, 1, 0, 0, 1, 0], f3cLRI16),
      ([0, 0, 0, 1, 1, 1, 0, 1, 0], f3cLRI15), ([1, 0, 1, 0, 1, 0, 1, 0, 0], f3cLRI14),
      ([1, 1, 1, 0, 1, 0, 1, 0, 0], f3cLRI10), ([0, 0, 1, 1, 1, 0, 1, 0, 0], f3cLRI12),
      ([1, 1, 1, 1, 1, 0, 1, 0, 0], f3cLRI7), ([0, 0, 0, 1, 1, 0, 1, 1, 0], f3cLRI13),
      ([1, 0, 1, 1, 1, 0, 1, 1, 0], f3cLRI3), ([0, 0, 0, 1, 1, 1, 1, 1, 0], f3cLRI8)] := by
    decide +kernel
  have hx : f3aCrossHold f3aVal J (4 - 2 * ε) := by
    intro p hp
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl
    · exact (h18 hd).trans j18.symm
    · exact (h16 hd).trans j16.symm
    · exact (h15 hd).trans j15.symm
    · exact (h14 hd).trans j14.symm
    · exact (h10 hd).trans j10.symm
    · exact (h12 hd).trans j12.symm
    · exact (h7 hd).trans j7.symm
    · exact (h13 hd).trans j13.symm
    · exact (h3 hd).trans j3.symm
    · exact (h8 hd).trans j8.symm
  exact bridge_sum_relabel hx f3aToLR_mem fun p =>
    Poly.eval (4 - 2 * ε) p / Poly.eval (4 - 2 * ε) f3aDen

end QED.ThreeLoopE
