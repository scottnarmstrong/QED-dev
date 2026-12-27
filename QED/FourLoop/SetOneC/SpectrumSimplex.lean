/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeLPChange
public import QED.Integration.FeynmanParameterGeneral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
public import QED.Integration.SymanzikIntegrability

/-!
# A Dirichlet bound on the simplex with inverse square roots

For `d i ≥ 1` and a set `S` of indices, the function
`∏ i ∈ S, 1 / √(x i) * 1 / (∑ i, x i * d i) ^ (m + 1)` is integrable over the simplex, and its
integral is at most a constant times `∏ i ∈ S, 1 / √(d i) * ∏ i ∉ S, 1 / d i`
(`half_simplex`). The constant depends on `m` and `S` only.

The proof computes the integral of `∏ i, z i ^ (a i - 1) * exp (-z i * d i)` over the orthant in
two ways, as a product and in cone coordinates over the simplex.
-/

@[expose] public section

open MeasureTheory Set Filter
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex mem_openSimplex simplexSet_ae_eq_openSimplex)
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last continuous_simplexPoint
  mem_simplexSet_iff)
open QED.DimReg (posOrthant)
open QED.DimReg.LPChange (measurableSet_openSimplex coneIntegrand integrableOn_posOrthant_iff
  integral_posOrthant_eq_prod)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {m : ℕ}

/-- The barycentric coordinates are positive at an interior point of the simplex. -/
theorem point_pos {x : Fin m → ℝ} (hx : x ∈ openSimplex m) (i : Fin (m + 1)) :
    0 < simplexPoint x i := by
  induction i using Fin.lastCases with
  | last => rw [simplexPoint_last]; linarith [(mem_openSimplex.mp hx).2]
  | cast i => rw [simplexPoint_castSucc]; exact (mem_openSimplex.mp hx).1 i

theorem open_mem (hm : 0 < m) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) : x ∈ simplexSet m :=
  (mem_simplexSet_iff hm x).mpr fun i => (point_pos hx i).le

/-- Almost every point of the simplex is an interior point. -/
theorem ae_open (hm : 0 < m) :
    ∀ᵐ x ∂(volume.restrict (simplexSet m)), x ∈ openSimplex m := by
  rw [Measure.restrict_congr_set (simplexSet_ae_eq_openSimplex (⟨0, hm⟩ : Fin m))]
  exact ae_restrict_mem measurableSet_openSimplex

theorem measurable_point (i : Fin (m + 1)) : Measurable fun x : Fin m → ℝ => simplexPoint x i :=
  (continuous_simplexPoint i).measurable

/-- The weight on the orthant. -/
def weight (a d z : Fin (m + 1) → ℝ) : ℝ := ∏ i, z i ^ (a i - 1) * Real.exp (-(d i * z i))

theorem weight_line {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(d * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (by linarith) one_pos hd
  simpa only [Real.rpow_one, neg_mul] using h

theorem weight_orthant {a d : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) :
    IntegrableOn (weight a d) (posOrthant (m + 1)) ∧
      ∫ z in posOrthant (m + 1), weight a d z = ∏ i, (1 / d i) ^ a i * Real.Gamma (a i) := by
  unfold posOrthant IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  refine ⟨Integrable.fintype_prod (f := fun i t => t ^ (a i - 1) * Real.exp (-(d i * t)))
    fun i => weight_line (ha i) (hd i), ?_⟩
  unfold weight
  rw [integral_fintype_prod_eq_prod (f := fun i t => t ^ (a i - 1) * Real.exp (-(d i * t)))]
  exact Finset.prod_congr rfl fun i _ => Real.integral_rpow_mul_exp_neg_mul_Ioi (ha i) (hd i)

/-- The weight in cone coordinates. -/
theorem weight_cone (a d : Fin (m + 1) → ℝ) {t : ℝ} (ht : 0 < t) {x : Fin m → ℝ}
    (hx : x ∈ openSimplex m) :
    coneIntegrand (weight a d) (t, x) = (∏ i, simplexPoint x i ^ (a i - 1)) *
      (t ^ ((∑ i, a i) - 1) * Real.exp (-((∑ i, simplexPoint x i * d i) * t))) := by
  have h1 : ∀ i, (t * simplexPoint x i) ^ (a i - 1) =
      t ^ (a i - 1) * simplexPoint x i ^ (a i - 1) :=
    fun i => Real.mul_rpow ht.le (point_pos hx i).le
  have h2 : (t : ℝ) ^ m * ∏ i, t ^ (a i - 1) = t ^ ((∑ i, a i) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sum_of_pos ht, ← Real.rpow_add ht]
    congr 1
    simp
    ring
  simp only [coneIntegrand, weight, Pi.smul_apply, smul_eq_mul, h1, Finset.prod_mul_distrib,
    ← Real.exp_sum]
  have h3 : ∑ i, -(d i * (t * simplexPoint x i)) = -((∑ i, simplexPoint x i * d i) * t) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, ← h2]
  ring

/-- **The Dirichlet integral** with exponents `a`. -/
theorem dirichlet {a d : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) :
    IntegrableOn (fun x => (∏ i, simplexPoint x i ^ (a i - 1)) *
      ((1 / ∑ i, simplexPoint x i * d i) ^ (∑ i, a i) * Real.Gamma (∑ i, a i))) (openSimplex m) ∧
    ∫ x in openSimplex m, (∏ i, simplexPoint x i ^ (a i - 1)) *
      ((1 / ∑ i, simplexPoint x i * d i) ^ (∑ i, a i) * Real.Gamma (∑ i, a i)) =
        ∏ i, (1 / d i) ^ a i * Real.Gamma (a i) := by
  obtain ⟨hi, he⟩ := weight_orthant ha hd
  have hj := (integrableOn_posOrthant_iff _).mp hi
  rw [integral_posOrthant_eq_prod] at he
  have hs : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hO := measurableSet_openSimplex (m := m)
  rw [IntegrableOn, ← Measure.prod_restrict] at hj
  rw [← Measure.prod_restrict] at he
  have hx : ∀ᵐ x ∂(volume.restrict (openSimplex m)),
      ∫ t in Ioi 0, coneIntegrand (weight a d) (t, x) = (∏ i, simplexPoint x i ^ (a i - 1)) *
        ((1 / ∑ i, simplexPoint x i * d i) ^ (∑ i, a i) * Real.Gamma (∑ i, a i)) := by
    filter_upwards [ae_restrict_mem hO] with x hx
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => weight_cone a d ht hx,
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs]
    exact Finset.sum_pos (fun i _ => mul_pos (point_pos hx i) (hd i)) Finset.univ_nonempty
  refine ⟨hj.integral_prod_right.congr hx, ?_⟩
  rw [← he, integral_prod_symm _ hj]
  exact (integral_congr_ae hx).symm

/-- The integrand of `half_simplex`. -/
def halfKernel (S : Finset (Fin (m + 1))) (d : Fin (m + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ i ∈ S, (√(simplexPoint x i))⁻¹) * ((∑ i, simplexPoint x i * d i) ^ (m + 1))⁻¹

theorem halfKernel_nonneg (S : Finset (Fin (m + 1))) {d : Fin (m + 1) → ℝ} (hd : ∀ i, 1 ≤ d i)
    {x : Fin m → ℝ} (hx : x ∈ simplexSet m) : 0 ≤ halfKernel S d x := by
  have h := (simplexPoint_mem_stdSimplex hx).1
  have : 0 ≤ ∑ i, simplexPoint x i * d i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h i) (zero_le_one.trans (hd i))
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

theorem one_le_comb {d : Fin (m + 1) → ℝ} (hd : ∀ i, 1 ≤ d i) {x : Fin m → ℝ}
    (hx : x ∈ simplexSet m) : 1 ≤ ∑ i, simplexPoint x i * d i := by
  obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
  rw [← h1]
  exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (h0 i) (hd i)

/-- **The bound with inverse square roots.** -/
theorem half_simplex (hm : 0 < m) (S : Finset (Fin (m + 1))) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ d : Fin (m + 1) → ℝ, (∀ i, 1 ≤ d i) →
      Integrable (halfKernel S d) (volume.restrict (simplexSet m)) ∧
      ∫ x in simplexSet m, halfKernel S d x ≤
        K * ((∏ i ∈ S, (√(d i))⁻¹) * ∏ i ∈ Sᶜ, (d i)⁻¹) := by
  classical
  let a : Fin (m + 1) → ℝ := fun i => if i ∈ S then 1 / 2 else 1
  have ha : ∀ i, 0 < a i := fun i => by simp only [a]; split_ifs <;> norm_num
  have ha1 : ∀ i, a i ≤ 1 := fun i => by simp only [a]; split_ifs <;> norm_num
  have hs : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hs1 : ∑ i, a i ≤ (m + 1 : ℕ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => ha1 i
  have hΓ := Real.Gamma_pos_of_pos hs
  have hset := simplexSet_ae_eq_openSimplex (⟨0, hm⟩ : Fin m)
  let G := ∏ i, Real.Gamma (a i)
  have hG : 0 ≤ G := Finset.prod_nonneg fun i _ => (Real.Gamma_pos_of_pos (ha i)).le
  refine ⟨(Real.Gamma (∑ i, a i))⁻¹ * G, by positivity, fun d hd => ?_⟩
  have hd0 : ∀ i, 0 < d i := fun i => one_pos.trans_le (hd i)
  obtain ⟨hi, he⟩ := dirichlet ha hd0
  have hmeas : Measurable (halfKernel S d) := by
    unfold halfKernel
    have := measurable_point (m := m)
    fun_prop
  have hle : ∀ x ∈ openSimplex m, halfKernel S d x ≤ (Real.Gamma (∑ i, a i))⁻¹ *
      ((∏ i, simplexPoint x i ^ (a i - 1)) *
        ((1 / ∑ i, simplexPoint x i * d i) ^ (∑ i, a i) * Real.Gamma (∑ i, a i))) := by
    intro x hx
    have hx' := open_mem hm hx
    have hc := one_le_comb hd hx'
    have hc0 := one_pos.trans_le hc
    have h1 : ∏ i, simplexPoint x i ^ (a i - 1) = ∏ i ∈ S, (√(simplexPoint x i))⁻¹ := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [a, ite_eq_left hi]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (point_pos hx i).le]
        norm_num
      · intro i _ hi
        simp [a, ite_eq_right hi]
    have h2 : ((∑ i, simplexPoint x i * d i) ^ (m + 1))⁻¹ ≤
        (1 / ∑ i, simplexPoint x i * d i) ^ (∑ i, a i) := by
      rw [one_div, Real.inv_rpow hc0.le, ← Real.rpow_natCast]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc0 _) (Real.rpow_le_rpow_of_exponent_le hc hs1)
    rw [h1, halfKernel]
    calc _ ≤ (∏ i ∈ S, (√(simplexPoint x i))⁻¹) *
          (1 / ∑ i, simplexPoint x i * d i) ^ (∑ i, a i) :=
          mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := by field_simp
  have hO := measurableSet_openSimplex (m := m)
  rw [Measure.restrict_congr_set hset]
  have hI : IntegrableOn (halfKernel S d) (openSimplex m) := by
    refine Integrable.mono' (hi.const_mul (Real.Gamma (∑ i, a i))⁻¹) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hO] with x hx
    rw [Real.norm_of_nonneg (halfKernel_nonneg S hd (open_mem hm hx))]
    exact hle x hx
  refine ⟨hI, (setIntegral_mono_on hI (hi.const_mul _) hO hle).trans ?_⟩
  rw [integral_const_mul, he, Finset.prod_mul_distrib, mul_assoc, mul_comm (∏ i, _) (∏ i, _)]
  refine le_of_eq (congrArg _ (congrArg (G * ·) ?_))
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [a, ite_eq_left hi]
    rw [one_div, Real.inv_rpow (hd0 i).le, ← Real.sqrt_eq_rpow]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [a, ite_eq_right (Finset.mem_compl.mp hi)]

end

end QED.FourLoop.DressedLoop.Spectrum

end
