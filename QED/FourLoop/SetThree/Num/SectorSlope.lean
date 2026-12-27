/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MassSlope
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.FourLoop.SetThree.Num.Statement

/-!
# Values and derivatives in the sectors of group III

If each sector of `prob` has families for all `t > 0`, then all labels have values (`Valued`), and
the derivative of a value in the squared mass of the photon is given by the values with one power
raised (`MassSlope`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

theorem irr_of_dims {d : ℝ} (hd : d ∈ Dims) : Irr d := fun z h =>
  hd.2.2 ⟨z, by exact_mod_cast h.symm⟩

/-- All labels of the sectors have values. -/
theorem valued_of_fams (h : ∀ k < prob.secs.length, prob.Fams k) : Valued prob :=
  fun k hk _ hd _ hT => ((h k hk).fine (irr_of_dims hd) hT).2

/-- **The derivative of the values in the squared mass of the photon.** -/
theorem massSlope_of_fams (h : ∀ k < prob.secs.length, prob.Fams k) : MassSlope prob :=
  fun k hk _ hd _ hT _ hn =>
    (h k hk).hasDerivAt_val rfl (irr_of_dims hd) (zero_lt_four.trans hd.1) hT hn

end QED.FourLoop.SetThree.Num
