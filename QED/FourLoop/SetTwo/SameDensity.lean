/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameCert
public import QED.Chain.SetCKernel
import QED.Polylog.HPLLowWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two one-loop insertions in the same photon of the fourth-order kernel
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section

open QED.Polylog.HPL Letter

def scalar (x : ℝ) : ℝ := setCLambda x * setCDeltaAlpha x ^ 2

theorem check_density {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    scalar (1-u) = hplCertDensity pairCert.density u := by
  have h0 := hu.1
  have hp : 0 < 1-u := sub_pos.mpr hu.2
  have hq : 1-u ∈ Ioo (0:ℝ) 1 := ⟨hp,by linarith⟩
  have hm : -u-1 ≠ 0 := by linarith
  have h1 : 0 < 1+u := by positivity
  simp only [pairCert]
  hpl_cert_dens
  simp only [hpl_one hu,hpl_zero,hpl_negOne hu,hpl_zero_one hu,hpl_zero_negOne hu]
  unfold scalar setCLambda setCKappa setCDeltaAlpha
  rw [piHat_photonVar hq,piHatX,show 1-u-1 = -u by ring,sub_sub_cancel,setCF4]
  simp only [neg_neg,sub_neg_eq_add,← sub_eq_add_neg]
  rw [Real.log_mul (by positivity : (1+u)^2 ≠ 0) hp.ne',Real.log_pow]
  simp only [setCR1,setCR2,setCR3,setCR4,setCR5,show -u+1 = 1-u by ring]
  field_simp
  ring

end
end QED.ChainPilot.Same
end
