/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5Bound
import QED.ThreeLoopD.SetDMastersI5C0
import QED.ThreeLoopD.SetDMastersI5C1Ftc
import QED.ThreeLoopD.SetDMastersI5C2Rad
import QED.ThreeLoopD.SetDMastersI5C2Phi
import QED.ThreeLoopD.SetDMastersI5C2Closure

/-!
# Laurent expansion of set (d) master I5

The evaluated outer coefficient identifies the derivative of
the radial primitive. Its endpoint constants give the second
remainder coefficient and complete the Laurent expansion.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

private theorem i5C2_kernel_eq_hpl {t : ℝ} (ht : 0 < t) :
    t * (i5KerC t 2).re = i5K2x (i13Xi t) := by
  have hξ : i13Xi t ∈ Ioo 0 1 := ⟨i13Xi_pos ht.le, i13Xi_lt_one ht⟩
  let s := √(i13Xi t)
  have hs : s ∈ Ioo 0 1 :=
    ⟨sqrt_pos.2 hξ.1, by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hξ.1.le hξ.2⟩
  have hs2 : s ^ 2 = i13Xi t := sq_sqrt hξ.1.le
  have he := integral_i5C2KernelV_eq_closed hs
  rw [hs2, intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, Complex.ofReal_inj] at he
  rw [i5C2_kernel_rep_outer ht, he]
  ring

/-- The second coefficient of the regularized I5 remainder. -/
theorem i5RemCoeff_two :
    i5RemCoeff 2 = -29 / 40 * (π : ℂ) ^ 4 + 25 / 6 * (π : ℂ) ^ 2 * (zeta3 : ℂ)
      + 4 * (π : ℂ) ^ 2 * (Real.log 2 : ℂ) - 37 / 6 * (π : ℂ) ^ 2 - 36 * (zeta3 : ℂ)
      - 49 / 2 * (zeta5 : ℂ) + 143 := by
  have hg (t : ℝ) (ht : 0 < t) : i5C2Radial t = i5G2x (i13Xi t) := by
    apply sub_eq_zero.mp
    rw [i5C2_radial_sub_hpl ht, i5C2_kernel_eq_hpl ht, sub_self]
  rw [i5RemCoeff_two_of_prim (g := fun t => i5G2x (i13Xi t))
    (Φ := fun t => i5Phi2 (i13Xi t))
    (fun t ht => by rw [i5C2_radial_eq ht, hg t ht])
    (fun _ ht => hasDerivAt_i5Phi2Xi ht) (continuousOn_i5Phi2Xi.mono Icc_subset_Ici_self)
    tendsto_i5Phi2Xi_sub_prim2, i5Phi2Xi_endpoint_difference]
  push_cast
  ring

/-- The truncated Laurent expansion for the set (d) master I5. -/
theorem hasTruncLaurent_setDMasterI5 :
    HasTruncLaurent setDMasterI5 setDLaurentI5 2 :=
  hasTruncLaurent_setDMasterI5_of_coeff₃ i5RemCoeff_zero i5RemCoeff_one i5RemCoeff_two

end QED.ThreeLoopD
