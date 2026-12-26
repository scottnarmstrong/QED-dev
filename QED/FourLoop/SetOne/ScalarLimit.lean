/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.WordKernels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complete scalar limit, including the q² and mass scalings

After evaluation of the spinor projector, the outer vertices contribute
e² and the n insertions contain the remaining e^(2n). This statement starts
with the proposed scalar expression and contains no assumption identifying it
with the projected loop integrals.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real
open QED.WickModel (Params vacuumPolarizationLoop)
open QED.ChainProof QED.ChainProof.HCValue QED.Chain.ChainB
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit

namespace QED.ChainPilot.Kernels

variable {n : ℕ} {P : Params}

/-- The outer charge and the conversion to powers of α/π are explicit. -/
noncomputable def scalar (P : Params) (n : ℕ) (Q : ℝ) :=
  (4 * π ^ 2) ^ (n+1) / P.e ^ (2*(n+1)) *
    (P.e ^ 2 * ∑ w : Fin n → Fin 3, outerAt P.m Q (kernel P w))

theorem zero_transfer (hA : ChainAdmissible P) (n : ℕ) :
    scalar P n 0 =
      regMoment n (P.mγ/P.m) (P.Λ/P.m) (P.M₁/P.m) (P.M₂/P.m) := by
  have hm := hA.hm
  have he := hA.he
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hpt : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) 1 →
      x ^ 2 * combined P n (P.m ^ 2 * photonVar x) =
      ((P.e ^ 2 / (4 * π ^ 2)) ^ n / P.m ^ 2) *
      regDensity n (P.mγ/P.m) (P.Λ/P.m) (P.M₁/P.m) (P.M₂/P.m) x := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hs := mul_nonneg (sq_nonneg P.m) (photonVar_nonneg (show x ∈ Icc (0:ℝ) 1 from
      ⟨hx.1.le,hx.2⟩))
    rw [combined,delta3_eq_of_admissible hA,
      vacuumPolarizationLoop_sub_zero P (mass_ne_zero_of_admissible hA) hs,
      sum_specJ_mul_sq hA, photonD_mul_sq hm.ne', regDensity, ← one_sub_mul_photonVar hx1]
    simp only [pow_succ, mul_pow, div_pow]
    field_simp
  rw [scalar, sum_outer hA n (by norm_num), outerAt_zero,
    intervalIntegral.integral_congr_ae hpt, intervalIntegral.integral_const_mul]
  unfold regMoment
  rw [div_pow, pow_succ, pow_mul, pow_succ]
  field_simp
  rw [pow_succ' (P.e ^ 2) n]

theorem scalar_transfer_limit (hA : ChainAdmissible P) (n : ℕ) :
    Tendsto (scalar P n) (𝓝[>] 0)
      (𝓝 (regMoment n (P.mγ/P.m) (P.Λ/P.m) (P.M₁/P.m) (P.M₂/P.m))) := by
  rw [← zero_transfer hA n]
  unfold scalar
  exact ((tendsto_finsetSum Finset.univ fun w _ => kernel_tendsto hA w).const_mul _).const_mul _

/-- Dimensionless cutoff thresholds work uniformly in the mass, coupling and
admissible PV coefficients. At fixed regulators the transfer bound may depend on P. -/
theorem scalar_limit (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, ChainAdmissible P →
      R < P.M₁/P.m → R < P.M₂/P.m → P.mγ/P.m < δ → L < P.Λ/P.m →
      ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ → |scalar P n Q - moment n| < η := by
  have h2 : 0 < η/2 := by positivity
  obtain ⟨R,δ,hδ,L,h⟩ := joint_cutoffs (regMoment n) (moment n) (regMoment_tendsto n) _ h2
  refine ⟨R,δ,hδ,L,?_⟩
  intro P hA h1 h2' hγ hΛ
  obtain ⟨Q₀,hQ₀,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (Metric.tendsto_nhds.1 (scalar_transfer_limit hA n) _ h2)
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQ hQ'
  have ha := hlt (show Q ∈ Ioo 0 Q₀ from ⟨hQ,hQ'⟩)
  change dist (scalar P n Q) _ < η / 2 at ha
  have hb := h _ _ _ _ h1 h2' (div_pos hA.hmγ hA.hm) hγ hΛ
  rw [← Real.dist_eq] at hb ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ha hb).trans_eq (add_halves η))

theorem scalar_eight (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, ChainAdmissible P →
      R < P.M₁/P.m → R < P.M₂/P.m → P.mγ/P.m < δ → L < P.Λ/P.m →
      ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ →
        |scalar P 3 Q - (151849/40824 + 32/63 * Polylog.zeta3 - 2/45 * π^4)| < η := by
  rw [← eight_chain_value.2]
  exact scalar_limit 3 η hη

theorem scalar_ten (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, ChainAdmissible P →
      R < P.M₁/P.m → R < P.M₂/P.m → P.mγ/P.m < δ → L < P.Λ/P.m →
      ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ →
        |scalar P 4 Q - (-3689383/656100 - 128/675 * Polylog.zeta3 + 64/9 * Polylog.zeta5 -
           21928/1403325 * π^4)| < η := by
  rw [← ten_chain_value.2]
  exact scalar_limit 4 η hη

end QED.ChainPilot.Kernels

end
