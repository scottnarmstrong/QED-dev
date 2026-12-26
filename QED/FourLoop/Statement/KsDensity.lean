/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsInner
public import QED.FourLoop.SetOne.MixedCert
import QED.Polylog.HPLLowWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Matching the dispersed product to the generated certificate
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Polylog QED.Chain
namespace QED.ChainPilot.KS
noncomputable section

open QED.Polylog.HPL Letter

def integrand (u : ℝ) := 2 * (1-u)/(u*(1+u)) * ksRhoU u * inner u

theorem check_density {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    integrand u = hplCertDensity mixedCert.density u := by
  have h0 := hu.1
  have hp : 0 < 1-u := sub_pos.mpr hu.2
  have hq : 0 < 1-u^2 := by nlinarith [hu.2]
  simp only [mixedCert]
  hpl_cert_dens
  simp only [hpl_one hu,hpl_zero,hpl_negOne hu,hpl_zero_zero,hpl_zero_one hu,
    hpl_zero_negOne hu,Li_two]
  unfold integrand inner lin aRes bRes bConst bPole ksRhoU ksDelta
  field_simp
  ring

/-- This is an identity for a scalar integral. -/
theorem mixed_closed :
    ∫ u in Ioo (0:ℝ) 1, integrand u =
     -36653/3600 + 470/243*π^2 - 1561/1350*zeta3 - 175/18*zeta5 - 7/6075*π^4 -
      1664/135*Li 4 (1/2) + 208/405*π^2 * log 2 ^ 2 - 70/27*π^2*zeta3 -
      208/405*log 2 ^ 4 + 5/9*π^4*log 2 := by
  rw [(mixedCert.integral_eq mixedCert_check (f:=integrand) fun _ h => check_density h).2]
  simp only [mixedCert]
  hpl_cert_simp
  ring

end
end QED.ChainPilot.KS
end
