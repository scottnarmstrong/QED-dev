/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstAngle
import QED.TotalProof.LblConstMaster
import QED.TotalProof.LblPhi

/-!
# The constant of the light-by-light term: the integral over the angle

* `angMaster`: the six master integrals;
* `integral_angle`: the integral of `sin² θ · tot` over `0 ≤ θ ≤ π` is `angVal q`.
-/

public section

namespace QED.TotalProof.Lbl

/-- The six master integrals over the angle. -/
theorem angMaster {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : AngMaster q where
  inv := (integral_inv_sideSq hq hq1).2
  log := (integral_log_sideSq hq hq1).2
  logInv := (integral_log_sideSq_div hq hq1).2
  quot := (integral_sinQuot hq hq1).2
  quotCos := (integral_sinQuot_mul_cos hq hq1).2
  poisson := (integral_sin_mul_div_sideSq hq hq1).2

/-- **The integral over the angle.** -/
theorem integral_angle {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) = angVal q :=
  integral_sin_sq_mul_tot hq hq1 (fun _ => triPhi_eq_sin hq hq1) (angMaster hq hq1)

end QED.TotalProof.Lbl

end
