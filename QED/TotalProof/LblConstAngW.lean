/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstAngAlg
public import QED.TotalProof.LblConstSeries

/-!
# The constant of the light-by-light term: the antiderivative in the angle

`angW q` is an antiderivative of `sin² θ · tot - angRest` on `(0, π)`, given the value of the
triangle function at the triangle with sides `q, 1` and the angle `θ` between them.
-/

public section

open Real

namespace QED.TotalProof.Lbl

theorem hasDerivAt_sideSq (q θ : ℝ) : HasDerivAt (sideSq q) (2 * q * sin θ) θ := by
  have h := (((hasDerivAt_cos θ).const_mul (2 * q)).const_sub 1).add_const (q ^ 2)
  exact h.congr_deriv (by ring)

theorem tot_eq_of_triPhi {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hs : sin θ ≠ 0)
    (hφ : triPhi (q ^ 2) 1 (sideSq q θ) =
      2 * (sinTwo q θ - log q * sinOne q θ) / (q * sin θ)) :
    tot (q ^ 2) 1 (sideSq q θ) = totA (q ^ 2) 1 (sideSq q θ) * (2 * sinQuot q θ / q) +
      totB₁ (q ^ 2) 1 (sideSq q θ) * (2 * log q) +
      totB₃ (q ^ 2) 1 (sideSq q θ) * log (sideSq q θ) + totC (q ^ 2) 1 (sideSq q θ) := by
  have hK := sinQuot_mul_sin (abs_lt.2 ⟨by linarith, hq1⟩) θ
  have h : triPhi (q ^ 2) 1 (sideSq q θ) = 2 * sinQuot q θ / q := by
    rw [hφ, ← hK]; field_simp
  unfold tot
  rw [h, log_pow, log_one]
  push_cast; ring

theorem hasDerivAt_angW {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1) (h0 : 0 < θ) (hπ : θ < π)
    (hφ : triPhi (q ^ 2) 1 (sideSq q θ) =
      2 * (sinTwo q θ - log q * sinOne q θ) / (q * sin θ)) :
    HasDerivAt (angW q) (sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) - angRest q θ) θ := by
  have habs : |q| < 1 := abs_lt.2 ⟨by linarith, hq1⟩
  have hσ : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hs := sideSq_pos habs θ
  have hc1 : cos θ - 1 ≠ 0 := by nlinarith [sin_sq_add_cos_sq θ, neg_one_le_cos θ, cos_le_one θ]
  have hc2 : cos θ + 1 ≠ 0 := by nlinarith [sin_sq_add_cos_sq θ, neg_one_le_cos θ, cos_le_one θ]
  have hs' : -2 * cos θ * q + q ^ 2 + 1 ≠ 0 := by rw [← sideSq_eq]; exact hs.ne'
  have hq2 : q ^ 2 ≠ 1 := by nlinarith
  have e1 := angS_identity (sideSq_eq q θ) hs.ne' hq.ne' hc1 hc2 (by linarith) (by linarith)
  have e2 := angLogS_identity (sideSq_eq q θ) hs.ne' hq.ne' hc1 hc2
  have e3 := angOne_identity (sideSq_eq q θ) hs.ne' hq.ne' hc1 hc2
  have e4 := angLogQ_identity (sideSq_eq q θ) hs.ne' hq.ne' hc1 hc2 (by linarith) (by linarith)
  have hsc : 1 - cos θ ^ 2 = sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [hsc] at e1 e2 e3 e4
  have dc := hasDerivAt_cos θ
  have dU := (hasDerivAt_angU hq.ne' hc1 hc2 hs').comp θ dc
  have dV := (hasDerivAt_angV hq.ne' hc1 hc2 hs').comp θ dc
  have dZ := (hasDerivAt_angZ hq.ne' hs').comp θ dc
  have dY := (hasDerivAt_angY hq.ne' hc1 hc2 hs' hq2).comp θ dc
  have dT := (hasDerivAt_sinTwo habs θ).sub ((hasDerivAt_sinOne habs θ).const_mul (log q))
  have dl := (hasDerivAt_sideSq q θ).log hs.ne'
  have d := (dU.mul dT).add
    ((hasDerivAt_sin θ).mul (((dV.mul dl).add dZ).add (dY.const_mul (log q))))
  refine HasDerivAt.congr_deriv d ?_
  have hK := sinQuot_mul_sin habs θ
  have hr : angRest q θ = sinQuot q θ * (mSin q + mCot q * cos θ) +
      sinQuot q θ * sin θ ^ 2 * mPoisson q / sideSq q θ +
      mLog q * log (sideSq q θ) + mLogPoisson q * log (sideSq q θ) / sideSq q θ +
      (mOne q + mOnePoisson q / sideSq q θ) +
      log q * (mLogOne q + mLogOnePoisson q / sideSq q θ) := by
    unfold angRest; rw [← hK]; field_simp
  rw [hr, tot_eq_of_triPhi hq hq1 hσ.ne' hφ]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  rw [← hK]
  linear_combination (-sinQuot q θ) * e1 - log (sideSq q θ) * e2 - e3 - log q * e4

end QED.TotalProof.Lbl

end
