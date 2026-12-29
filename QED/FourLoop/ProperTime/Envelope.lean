/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Layout
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# An integrable bound on the positive orthant

`logEnvelope k t` is `∏ exp (-k |log tᵢ|) / tᵢ`. It is integrable for each `k > 0`.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The product of `exp (-k |log tᵢ|) / tᵢ` over the photons. -/
def logEnvelope (k : ℝ) (t : Times) : ℝ := ∏ i, Real.exp (-k * |Real.log (t i)|) / t i

/-- On the positive interval up to one, the envelope factor is a power with exponent `k - 1`. -/
private theorem envelopeFactor_eq_of_le_one (k : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Real.exp (-k * |Real.log t|) / t = t ^ (k - 1) := by
  rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2),
    Real.rpow_sub_one ht.1.ne', Real.rpow_def_of_pos ht.1]
  rw [show -k * -Real.log t = Real.log t * k by ring]

/-- Above one, the envelope factor is a power with exponent `-k - 1`. -/
private theorem envelopeFactor_eq_of_one_lt (k : ℝ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    Real.exp (-k * |Real.log t|) / t = t ^ (-k - 1) := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  rw [abs_of_nonneg (Real.log_nonneg ht.le),
    Real.rpow_sub_one ht₀.ne', Real.rpow_def_of_pos ht₀]
  rw [mul_comm (-k) (Real.log t)]

/-- A positive exponent makes each envelope factor integrable at zero and at infinity. -/
private theorem integrableOn_envelopeFactor (k : ℝ) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => Real.exp (-k * |Real.log t|) / t) (Ioi 0) := by
  have h₀ : IntervalIntegrable (fun t : ℝ => t ^ (k - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h₁ : IntegrableOn (fun t : ℝ => t ^ (-k - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact ((integrableOn_congr_fun (fun _ ht => envelopeFactor_eq_of_le_one k ht)
    measurableSet_Ioc).mpr h₀.1).union
      ((integrableOn_congr_fun (fun _ ht => envelopeFactor_eq_of_one_lt k ht)
        measurableSet_Ioi).mpr h₁)

/-- The envelope is integrable on the positive orthant by the finite product formula. -/
theorem integrableOn_logEnvelope {k : ℝ} (hk : 0 < k) :
    IntegrableOn (logEnvelope k) (orth Photon) := by
  unfold IntegrableOn logEnvelope orth
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => integrableOn_envelopeFactor k hk)

end

end QED.FourLoop.ProperTime

end
