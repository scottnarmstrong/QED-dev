/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
public import QED.FourLoop.SetOneD.ElectronFanBraid
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The limit `d → 4` of the integral of one table

`TableMajor N S K`: the density of the table `S` with `N` parameters of lines is at most `K` times
one integrable function, for all `d` in the disc of radius `1 / 6` around `4`. It follows from the
conditions `Fan.SetsOK` (`tableMajor_of_sets`).

`tableInt_limit`: then the integral `tableInt N S d s` converges for `d → 4` to its value at
`d = 4`, uniformly for `0 < s ≤ b`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### Continuity in the dimension -/

theorem evC_continuous (c : List ℤ) : Continuous (evC c) := by
  induction c with
  | nil => exact continuous_const
  | cons a c ih => exact continuous_const.add (continuous_id.mul ih)

/-- The density at fixed parameters is continuous at `d = 4`. -/
theorem dens_continuousAt (S : Data) {n : ℕ} (α : Fin n → ℝ) :
    ContinuousAt (fun d : ℂ => S.dens d α) 4 := by
  refine continuousAt_const.mul (tendsto_list_sum S.terms fun X _ => ?_)
  refine Tendsto.mul (Tendsto.mul ?_ ?_) tendsto_const_nhds
  · exact tendsto_list_sum X.num fun m _ => ((evC_continuous m.1).tendsto 4).mul_const _
  · exact ContinuousAt.const_cpow (f := fun d : ℂ => -d / 2)
      ((continuous_id.neg.div_const 2).continuousAt) (Or.inr (by norm_num))

/-! ### The majorant -/

/-- **A majorant of the table `S`**, uniform for `d` in the disc of radius `1 / 6` around `4`. -/
def TableMajor (N : ℕ) (S : Data) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 6 → ∀ α : Fin (N + 1) → ℝ, (∀ i, 0 < α i) →
    ‖S.dens d α‖ ≤ K * pMaj (1 / 34) α

theorem tableMajor_of_sets {N : ℕ} {S : Data} {R : ℕ → Ray} (h : Fan.SetsOK N 1 6 1 34 S R) :
    ∃ K, TableMajor N S K := by
  obtain ⟨K, h0, H⟩ := Fan.majorant (by norm_num) (by norm_num) h
  exact ⟨K, h0, fun d hd α hα => by simpa using H d (by simpa using hd) α hα⟩

/-- The measure on the parameters of the lines and on the variable `u ≤ b` of the momentum. -/
def slabMeasure (N : ℕ) (b : ℝ) : Measure ((Fin N → ℝ) × ℝ) :=
  (volume.restrict (posT N)).prod (volume.restrict (Ioc 0 b))

/-- The real part of the density at `u = y ^ 2`. -/
def slabDens {N : ℕ} (S : Data) (d : ℂ) (q : (Fin N → ℝ) × ℝ) : ℝ :=
  (S.dens d (Fan.point q.1 √q.2)).re

/-- The integrable function that bounds the density. -/
def slabMajor {N : ℕ} (q : (Fin N → ℝ) × ℝ) : ℝ :=
  Fan.major (1 / 34) q.1 * q.2 ^ (-(1 / 2) : ℝ)

theorem slabDens_measurable {N : ℕ} (S : Data) (d : ℂ) :
    Measurable (slabDens S d : (Fin N → ℝ) × ℝ → ℝ) :=
  Complex.measurable_re.comp ((Fan.dens_measurable S d _).comp Fan.point_measurable)

theorem slabMajor_integrable (N : ℕ) (b : ℝ) :
    Integrable (slabMajor (N := N)) (slabMeasure N b) := by
  suffices h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) (Ioc 0 b) by
    exact Integrable.mul_prod (f := Fan.major (N := N) (1 / 34))
      (Fan.major_integrable (by norm_num)) h1
  rcases le_total 0 b with hb | hb
  · have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
      (r := -(1 / 2)) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 h
  · simp [Ioc_eq_empty (not_lt.2 hb)]

theorem slab_mem (N : ℕ) (b : ℝ) :
    ∀ᵐ q ∂slabMeasure N b, (∀ i, 0 < q.1 i) ∧ 0 < q.2 := by
  rw [slabMeasure, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((measurableSet_posT N).prod measurableSet_Ioc)] with q hq
  exact ⟨hq.1, hq.2.1⟩

variable {N : ℕ} {S : Data} {K : ℝ}

section Major

variable (h : TableMajor N S K)

include h

theorem slabDens_le {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 6) {q : (Fin N → ℝ) × ℝ} (h1 : ∀ i, 0 < q.1 i)
    (h2 : 0 < q.2) : |slabDens S d q| ≤ K * slabMajor q := by
  have hy : 0 < √q.2 := Real.sqrt_pos.mpr h2
  refine (Complex.abs_re_le_norm _).trans
    ((h.2 d hd _ (Fan.point_pos h1 hy)).trans (mul_le_mul_of_nonneg_left ?_ h.1))
  rw [slabMajor, Real.rpow_neg h2.le, ← Real.sqrt_eq_rpow]
  exact Fan.pMaj_point (by norm_num) h1 hy

theorem slabDens_integrable {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 6) (b : ℝ) :
    Integrable (slabDens S d) (slabMeasure N b) :=
  ((slabMajor_integrable N b).const_mul K).mono' (slabDens_measurable S d).aestronglyMeasurable
    ((slab_mem N b).mono fun _ hq => slabDens_le h hd hq.1 hq.2)

/-- The densities converge in the mean. -/
theorem slab_limit (b : ℝ) :
    Tendsto (fun d : ℝ => ∫ q, |slabDens S d q - slabDens S 4 q| ∂slabMeasure N b) (𝓝 4)
      (𝓝 0) := by
  have e : (∫ _q : (Fin N → ℝ) × ℝ, (0 : ℝ) ∂slabMeasure N b) = 0 := by simp
  rw [← e]
  refine tendsto_integral_filter_of_dominated_convergence (fun q => 2 * K * slabMajor q)
    (.of_forall fun d => (continuous_abs.measurable.comp ((slabDens_measurable S d).sub
      (slabDens_measurable S 4))).aestronglyMeasurable) ?_
    ((slabMajor_integrable N b).const_mul _) (.of_forall fun q => ?_)
  · filter_upwards [Metric.closedBall_mem_nhds (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)] with d hd
    have hd' : ‖(d : ℂ) - 4‖ ≤ 1 / 6 := by
      rw [Metric.mem_closedBall, Real.dist_eq] at hd
      rw [show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
      exact hd
    filter_upwards [slab_mem N b] with q hq
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    have h1 := slabDens_le h hd' hq.1 hq.2
    have h2 := slabDens_le h (d := 4) (by norm_num) hq.1 hq.2
    linarith
  · have h1 : Tendsto (fun d : ℝ => slabDens S d q) (𝓝 4) (𝓝 (slabDens S 4 q)) := by
      have h2 : Tendsto (fun d : ℝ => (d : ℂ)) (𝓝 4) (𝓝 4) := by
        simpa using (Complex.continuous_ofReal.tendsto (4 : ℝ))
      exact (Complex.continuous_re.tendsto _).comp
        ((dens_continuousAt S (Fan.point q.1 √q.2)).tendsto.comp h2)
    simpa using (h1.sub_const (slabDens S 4 q)).abs

end Major

/-! ### The piece of a table -/

theorem pieceAt_eq (S : Data) (d : ℝ) {s : ℝ} (hs : 0 < s) (α : Fin N → ℝ) :
    pieceAt S d s α = (∫ u in Ioc 0 s, (s - u) * slabDens S d (α, u)) / (8 * s) := by
  rw [pieceAt, intervalIntegral.integral_of_le hs.le]
  rfl

theorem pieceAt_measurable (S : Data) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    Measurable (pieceAt S d s : (Fin N → ℝ) → ℝ) := by
  simp only [funext (pieceAt_eq S d hs)]
  have h : StronglyMeasurable fun q : (Fin N → ℝ) × ℝ => (s - q.2) * slabDens S d q :=
    ((measurable_const.sub measurable_snd).mul (slabDens_measurable S d)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (Ioc 0 s))).measurable.div_const _

/-- The weight `(s - u) / (8 s)` is at most `1 / 8`. -/
theorem weight_le {f : ℝ → ℝ} {s b : ℝ} (hs : 0 < s) (hb : s ≤ b) (hf : IntegrableOn f (Ioc 0 b)) :
    |(∫ u in Ioc 0 s, (s - u) * f u) / (8 * s)| ≤ 1 / 8 * ∫ u in Ioc 0 b, |f u| := by
  have h1 : |∫ u in Ioc 0 s, (s - u) * f u| ≤ ∫ u in Ioc 0 s, s * |f u| := by
    refine norm_integral_le_of_norm_le (G := ℝ)
      ((hf.mono_set (Ioc_subset_Ioc_right hb)).abs.const_mul s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg _)
  have h2 : ∫ u in Ioc 0 s, |f u| ≤ ∫ u in Ioc 0 b, |f u| :=
    setIntegral_mono_set hf.abs (.of_forall fun _ => abs_nonneg _)
      (Ioc_subset_Ioc_right hb).eventuallyLE
  rw [integral_const_mul] at h1
  rw [abs_div, abs_of_pos (by positivity : 0 < 8 * s), div_le_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h2 hs.le
  linarith

section Limit

variable (h : TableMajor N S K)

include h

theorem pieceAt_integrable {d : ℝ} (hd : ‖(d : ℂ) - 4‖ ≤ 1 / 6) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (pieceAt S d s) (posT N) := by
  have hi := slabDens_integrable h hd s
  refine (hi.abs.integral_prod_left.const_mul (1 / 8)).mono'
    (pieceAt_measurable S d hs).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with α hα
  rw [Real.norm_eq_abs, pieceAt_eq S d hs]
  exact weight_le hs le_rfl hα

theorem tableInt_gap {d : ℝ} (hd : ‖(d : ℂ) - 4‖ ≤ 1 / 6) {s b : ℝ} (hs : 0 < s) (hb : s ≤ b) :
    |tableInt N S d s - tableInt N S 4 s| ≤
      1 / 8 * ∫ q, |slabDens S d q - slabDens S 4 q| ∂slabMeasure N b := by
  have h4 : ‖((4 : ℝ) : ℂ) - 4‖ ≤ 1 / 6 := by norm_num
  have e4 : ((4 : ℝ) : ℂ) = 4 := by norm_num
  have h1 := slabDens_integrable h hd b
  have h2 := slabDens_integrable h (d := 4) (by norm_num) b
  have h3 : Integrable (fun q => |slabDens S d q - slabDens S 4 q|) (slabMeasure N b) :=
    (h1.sub h2).abs
  rw [tableInt, tableInt, ← integral_sub (pieceAt_integrable h hd hs)
    (pieceAt_integrable h h4 hs), slabMeasure, integral_prod _ h3, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (G := ℝ) (h3.integral_prod_left.const_mul _) ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with α i1 i2
  have w {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 b)) :
      IntegrableOn (fun u => (s - u) * f u) (Ioc 0 s) := by
    refine ((hf.mono_set (Ioc_subset_Ioc_right hb)).abs.const_mul s).mono' ?_ ?_
    · exact ((measurable_const.sub measurable_id).aestronglyMeasurable).mul
        (hf.mono_set (Ioc_subset_Ioc_right hb)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
      exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg _)
  rw [Real.norm_eq_abs, pieceAt_eq S d hs, pieceAt_eq S 4 hs, ← sub_div, e4,
    ← integral_sub (w i1) (w i2)]
  simp only [← mul_sub]
  exact weight_le hs hb (i1.sub i2)

/-- **The limit `d → 4` of the integral of one table**, uniformly for `0 < s ≤ b`. -/
theorem tableInt_limit (b : ℝ) :
    TendstoUniformlyOn (tableInt N S) (tableInt N S 4) (𝓝 4) (Ioc 0 b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := (slab_limit h b).const_mul (1 / 8)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε),
    Metric.closedBall_mem_nhds (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)] with d h2 hd s hs
  have hd' : ‖(d : ℂ) - 4‖ ≤ 1 / 6 := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hd
    rw [show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
    exact hd
  rw [dist_comm, Real.dist_eq]
  exact (tableInt_gap h hd' hs.1 hs.2).trans_lt h2

end Limit

end

end QED.FourLoop.QuenchedLoop.Num
end
