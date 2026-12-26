/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenWords

/-! # All 518 oriented bare photon partner lists agree, including multiplicity -/

@[expose] public section
namespace QED.OpenCatalogue.Families

theorem match_check : ordered wick = ordered children := by decide +kernel

theorem permutation : wick.Perm children := by
  have hw : (ordered wick).Perm wick := radix_perm 36 _
  have hc : (ordered children).Perm children := radix_perm 36 _
  rw [match_check] at hw
  exact hw.symm.trans hc

end QED.OpenCatalogue.Families
end
