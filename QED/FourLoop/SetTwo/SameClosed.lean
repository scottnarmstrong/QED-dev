/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameDensity
public import QED.Polylog.ConstBounds

/-!
# Exact value and a numerical enclosure without fitting any constants
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section

open QED.Polylog.HPL Letter

def value : ℝ :=
  -3067/6480 - 151/405*π^2 + 1459/270*zeta3 - 385/36*zeta5
    - 139/864*π^4 - 77/54*π^2*zeta3 + 11/18*π^4*log 2

theorem scalar_formula :
    IntegrableOn scalar (Ioo (0:ℝ) 1) ∧ ∫ x in Ioo (0:ℝ) 1, scalar x = value := by
  obtain ⟨hi,hv⟩ := pairCert.integral_eq pairCert_check (f:=fun u => scalar (1-u))
    (fun _ => check_density)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have hs := hi'.comp_sub_left 1
  simp only [sub_sub_cancel,sub_zero,sub_self] at hs
  have h := intervalIntegral.integral_comp_sub_left scalar (a:=0) (b:=1) (1:ℝ)
  simp only [sub_zero,sub_self] at h
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hs.symm,?_⟩
  rw [← h,hv,value]
  simp only [pairCert]
  hpl_cert_simp
  ring

theorem enclosure :
    -0.07345215351888869 < value ∧ value < -0.07345215351888816 := by
  have h2 := pi_sq_bounds
  have h4 := mul_bounds (by positivity) (by positivity) h2 h2
  have hl := log_two_bounds
  have hpz := mul_bounds (by positivity) (by positivity) h2
    (And.intro zeta3_gt_d18.le zeta3_lt_d18.le)
  have hp4 := mul_bounds (by positivity) (by positivity) h4 hl
  unfold value
  constructor <;> linarith only [h2.1,h2.2,h4.1,h4.2,hpz.1,hpz.2,hp4.1,hp4.2,
    zeta3_gt_d18,zeta3_lt_d18,zeta5_gt_d17,zeta5_lt_d17]

end
end QED.ChainPilot.Same
end
