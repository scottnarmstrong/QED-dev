module

public import QED.FourLoop.MuonTau.Algebra
public import QED.Chain.SetCKernel
import QED.TotalProof.LeptonIntRho
import QED.TotalProof.LeptonCValue
import QED.FourLoop.SetOne.ChainLimits
import QED.FourLoop.Statement.KsFubini
import QED.FourLoop.Quadrature.CornerResult
import QED.FourLoop.SetTwo.SameClosed
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Absolute convergence by comparison with the four electron integrals. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace QED.FourLoop.MuonTau

open ThreeLoop TotalProof.LeptonInt

variable {n : ℕ}

theorem vertexWeight_eq (x : ℝ) : vertexWeight x = Chain.setCLambda x := by
  rw [vertexWeight, TotalProof.LeptonC.kappaFour_eq]
  rfl

theorem electron_integrable (G : Family) :
    IntervalIntegrable (G.integrand ![]) volume 0 1 := by
  cases G <;> unfold Family.integrand <;> simp only [Family.density, sumP, sumQ, Finset.sum_empty,
    Finset.univ_eq_empty, add_zero, bubble, polarization, one_pow, one_mul, vertexWeight_eq]
  · exact ChainPilot.moment_integrable 3
  · exact ChainPilot.KS.mixed_integrable
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 QFT.Corner.scalar.1
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ChainPilot.Same.scalar_formula.1

private theorem sum_measurable {f : ℝ → ℝ}
    (hf : ∀ {s t}, 0 ≤ s → s ≤ t → f s ≤ f t) (y : Fin n → ℝ) :
    AEMeasurable (fun x => f (1 ^ 2 * (x ^ 2 / (1 - x))) +
      ∑ i, f (y i ^ 2 * (x ^ 2 / (1 - x)))) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ?_
  intro x hx z hz hxz
  have h : x ^ 2 / (1 - x) ≤ z ^ 2 / (1 - z) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hx.1.le hxz 2) (sub_pos.mpr hz.2)
      (sub_le_sub_left hxz 1)
  have step (r : ℝ) := hf
    (mul_nonneg (sq_nonneg r) (div_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2.le)))
    (mul_le_mul_of_nonneg_left h (sq_nonneg r))
  exact add_le_add (step 1) (Finset.sum_le_sum fun i _ => step (y i))

theorem Family.integrand_measurable (G : Family) (y : Fin n → ℝ) :
    AEMeasurable (G.integrand y) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hp : AEMeasurable (sumP y) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    sum_measurable (f := piHatTwo) piHatTwo_mono y
  have hq : AEMeasurable (sumQ y) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    sum_measurable (f := piHatFour) piHatFour_mono y
  have hweight : Measurable vertexWeight := (funext vertexWeight_eq).symm ▸ QFT.Corner.lambda_meas
  have hw : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  cases G
  · exact hw.aemeasurable.mul (hp.pow_const 3)
  · exact (((measurable_const (a := (2 : ℝ))).mul hw).aemeasurable.mul hp).mul hq
  · exact hweight.aemeasurable.mul hq
  · exact hweight.aemeasurable.mul (hp.pow_const 2)

private theorem sum_bounds {f : ℝ → ℝ} (h₀ : ∀ r, 0 ≤ f r)
    {y : Fin n → ℝ} (hy : ∀ i, f (y i) ≤ f 1) :
    0 ≤ f 1 + ∑ i, f (y i) ∧ f 1 + ∑ i, f (y i) ≤ (n + 1 : ℝ) * f 1 := by
  refine ⟨add_nonneg (h₀ 1) (Finset.sum_nonneg fun i _ => h₀ _), ?_⟩
  rw [add_mul, one_mul, add_comm ((n : ℝ) * f 1)]
  exact add_le_add le_rfl (by simpa using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hy i))

/-- The degree of the polynomial in the independent loop sums. -/
def Family.degree : Family → ℕ
  | .Ia => 3
  | .Ib | .IIc => 2
  | .IIa => 1

theorem Family.density_bound (G : Family) {x p q a b c : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hap : a ≤ c * p) (hbq : b ≤ c * q) :
    ‖G.density x a b‖ ≤ c ^ G.degree * ‖G.density x p q‖ := by
  cases G <;> simp only [density, degree, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hp,
    abs_of_nonneg hq, abs_of_nonneg ha, abs_of_nonneg hb]
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hap 3)
      (abs_nonneg (1 - x))).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hap (mul_nonneg (abs_nonneg (2 : ℝ))
      (abs_nonneg (1 - x)))) hbq hb (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hbq (abs_nonneg (vertexWeight x))).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hap 2)
      (abs_nonneg (vertexWeight x))).trans_eq (by ring)

/-- Each full integral converges for every finite vector of physical heavy ratios. -/
theorem Family.integrable (G : Family) (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    IntervalIntegrable (G.integrand y) volume 0 1 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (electron_integrable G)
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ?_
  refine Integrable.mono' (hi.norm.const_mul ((n + 1 : ℝ) ^ G.degree))
    (G.integrand_measurable y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hs := div_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2.le)
  have hh (i) : |y i| ≤ |(1 : ℝ)| := by simpa using hy i
  have hp (r : ℝ) : 0 ≤ bubble r x := piHatTwo_sq_mul_nonneg r hs
  have hq (r : ℝ) : 0 ≤ polarization r x := piHatFour_sq_mul_nonneg r hs
  have ⟨ha, hap⟩ := sum_bounds hp (y := y) (fun i => piHatTwo_sq_mul_mono (hh i) hs)
  have ⟨hb, hbq⟩ := sum_bounds hq (y := y) (fun i => piHatFour_sq_mul_mono (hh i) hs)
  simpa [integrand, sumP, sumQ] using
    G.density_bound (x := x) (hp 1) (hq 1) ha hb (by positivity) hap hbq

end QED.FourLoop.MuonTau

end
