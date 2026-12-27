/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableFinal
public import QED.FourLoop.SetOneD.Num.TableShapes
public import QED.FourLoop.SetOneD.Num.TableTaylor

/-!
# The Taylor series of the renormalized function at `s = 0`

* `table_series`: the integral of a table is the sum of a power series for small `s > 0`, and the
  coefficients converge for `d → 4`.
* `insertOne_series`, `insertTwo_series`: the same for the loops without photon.
* `seriesLimit`: the renormalized function is the sum of a power series for small `s > 0`, and its
  coefficients are the limits `d → 4` of the coefficients in the dimension `d`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.ThreeLoopE.ThmR
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

private theorem near_norm {d : ℝ} (h : |d - 4| ≤ 1 / 6) : ‖(d : ℂ) - 4‖ ≤ 1 / 6 := by
  rwa [show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]

/-- **The series of the integral of a table.** -/
theorem table_series {N L Q D : ℕ} {S : Data} {K : ℝ} (h : shapeOK N L Q D S = true)
    (hK : TableMajor N S K) : Series (tableInt N S) := by
  obtain ⟨K', -, hb⟩ := cdens_le h hK
  have h1 : Series fun d s => ∫ α, (cdens S d α ((s : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹))).re
      ∂volume.restrict (posT N) :=
    Series.of_integral (g := fun d α z => cdens S (d : ℂ) α (z ^ (((2 : ℕ) : ℂ)⁻¹)))
      (M := fun α => K' * Fan.major (1 / 34) α) (ρ := 1 / 4) (ε := 1 / 6) (A := posT N)
      (by norm_num) (by norm_num) (ae_restrict_mem (measurableSet_posT N))
      ((Fan.major_integrable (by norm_num)).const_mul K')
      (fun d _ α hα => (cdens_entire h d hα).diffContOnCl)
      (fun d hd α hα z hz => hb d (near_norm hd) α hα _
        (by rwa [Complex.cpow_nat_inv_pow z two_ne_zero]))
      (fun d => cdens_measurable S d) (fun α _ z => cdens_continuousAt S α _)
  refine h1.average.congr ?_
  filter_upwards [Metric.closedBall_mem_nhds (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)] with
    d hd s hs
  rw [Metric.mem_closedBall, Real.dist_eq] at hd
  have hi := slabDens_integrable hK (near_norm hd) s
  have hw : Integrable (fun q : (Fin N → ℝ) × ℝ => (s - q.2) * slabDens S d q)
      ((volume.restrict (posT N)).prod (volume.restrict (Ioc 0 s))) := by
    refine (hi.abs.const_mul s).mono' ((measurable_const.sub measurable_snd).mul
      (slabDens_measurable S d)).aestronglyMeasurable ?_
    rw [slabMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_posT N).prod measurableSet_Ioc)] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hq.2.2)]
    exact mul_le_mul_of_nonneg_right (by linarith [hq.2.1]) (abs_nonneg _)
  rw [tableInt, setIntegral_congr_fun (measurableSet_posT N) fun α _ => pieceAt_eq S d hs α,
    integral_div, integral_integral_swap hw, intervalIntegral.integral_of_le hs.le]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun α => ?_)
  simp only [slabDens]
  rw [cdens_real h, Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.1.le]
  norm_num

/-! ### The loops without photon -/

/-- The integral with the exponent `d / 2 - e`. -/
def powInt (e d s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * (1 - x) * (1 + x * (1 - x) * s) ^ (d / 2 - e)

private theorem quad_bound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 := by
  constructor <;> nlinarith [hx.1, hx.2]

theorem powInt_series {e : ℝ} (h1 : 3 ≤ e) (h2 : e ≤ 4) : Series (powInt e) := by
  have near {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
      ‖((x * (1 - x) : ℝ) : ℂ) * z‖ ≤ r := by
    obtain ⟨a, b⟩ := quad_bound hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a]
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans hz
  have slit {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one hw
  have h := Series.of_integral (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (g := fun d x z => ((x * (1 - x) : ℝ) : ℂ) *
      (1 + ((x * (1 - x) : ℝ) : ℂ) * z) ^ ((d / 2 - e : ℝ) : ℂ))
    (M := fun _ => 3) (ρ := 1 / 4) (ε := 1 / 6) (A := Ioc 0 1) (by norm_num) (by norm_num)
    (ae_restrict_mem measurableSet_Ioc) (by simp) ?_ ?_ ?_ ?_
  · refine h.congr (.of_forall fun d s hs => ?_)
    rw [powInt, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have h0 : 0 ≤ 1 + x * (1 - x) * s := by
      have := mul_nonneg (quad_bound hx).1 hs.le
      linarith
    rw [show (1 : ℂ) + ((x * (1 - x) : ℝ) : ℂ) * s = ((1 + x * (1 - x) * s : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_cpow h0, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro d _ x hx
    refine DifferentiableOn.diffContOnCl_ball (U := Metric.ball 0 1) (fun z hz => ?_)
      (Metric.closedBall_subset_ball (by norm_num))
    have hz' : ‖z‖ < 1 := by simpa using hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.const_mul (DifferentiableAt.cpow_const (by fun_prop) ?_) _
    exact slit ((near hx le_rfl).trans_lt hz')
  · intro d hd x hx z hz
    have hw := near hx hz
    set w := ((x * (1 - x) : ℝ) : ℂ) * z
    obtain ⟨a, b⟩ := quad_bound hx
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    have l1 : 3 / 4 ≤ ‖1 + w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    have l2 : ‖1 + w‖ ^ (d / 2 - e) ≤ (3 / 4 : ℝ) ^ (d / 2 - e) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) l1 (by linarith)
    have l3 : (3 / 4 : ℝ) ^ (d / 2 - e) ≤ (3 / 4 : ℝ) ^ (-((3 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at l3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a, Complex.norm_cpow_real]
    refine (mul_le_of_le_one_left (by positivity) b).trans (l2.trans (l3.trans ?_))
    norm_num
  · intro d
    fun_prop
  · intro x _ z
    refine continuousAt_const.mul (ContinuousAt.const_cpow
      (Complex.continuous_ofReal.continuousAt.comp (by fun_prop)) (Or.inr ?_))
    refine Complex.ofReal_ne_zero.2 ?_
    linarith

private theorem quad_integral : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
  have e : ∀ x : ℝ, x * (1 - x) = x - x ^ 2 := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub (by simp) ((continuous_pow 2).intervalIntegrable _ _)]
  norm_num

private theorem pow_integrable (e d : ℝ) {s : ℝ} (hs : 0 < s) : IntervalIntegrable
    (fun x : ℝ => x * (1 - x) * (1 + x * (1 - x) * s) ^ (d / 2 - e)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have h1 : 1 + x * (1 - x) * s ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.mul (by fun_prop) (ContinuousAt.rpow_const (by fun_prop) (Or.inl h1))

private theorem quad_integrable : IntervalIntegrable (fun x : ℝ => x * (1 - x)) volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ => x * (1 - x)).intervalIntegrable _ _

theorem insertOne_series : Series insertOne := by
  have h := ((powInt_series le_rfl (by norm_num : (3 : ℝ) ≤ 4)).add
    (Series.const (g := fun _ => -(1 / 6)) continuousAt_const)).factor
      (g := fun d => 4 * (d - 1) / 3) (by fun_prop)
  refine h.congr (.of_forall fun d s hs => ?_)
  rw [insertOne, powInt, ← quad_integral, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (pow_integrable 3 d hs) quad_integrable]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

theorem insertTwo_series : Series insertTwo := by
  have h3 := powInt_series le_rfl (by norm_num : (3 : ℝ) ≤ 4)
  have h4 := powInt_series (by norm_num : (3 : ℝ) ≤ 4) le_rfl
  have h := (((h4.factor (g := fun d => 3 - d / 2) (by fun_prop)).add
    (h3.factor (g := fun _ => -(1 / 2)) continuousAt_const)).add
      (Series.const (g := fun d => -((5 - d) / 2) * (1 / 6)) (by fun_prop))).factor
        (g := fun d => -(4 * (d - 1) / 3)) (by fun_prop)
  refine h.congr (.of_forall fun d s hs => ?_)
  rw [insertTwo, powInt, powInt, ← quad_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((pow_integrable 4 d hs).const_mul _)
      ((pow_integrable 3 d hs).const_mul _),
    ← intervalIntegral.integral_add (((pow_integrable 4 d hs).const_mul _).add
      ((pow_integrable 3 d hs).const_mul _)) (quad_integrable.const_mul _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-! ### The renormalized function -/

theorem renormalizedAt_series : Series (renormalizedAt oneTableD) := by
  have g (n : ℕ) : ContinuousAt (fun d => (loopGamma d ^ n)⁻¹) 4 := by
    have h : ContinuousAt loopGamma 4 := by
      rw [ContinuousAt, loopGamma_four]
      exact loopGamma_tendsto
    exact (h.pow n).inv₀ (by simp [loopGamma_four])
  have hr : ContinuousAt shiftRat 4 := by
    rw [ContinuousAt, shiftRat_four]
    exact shiftRat_tendsto
  have t2 : Series twoSum := (Series.sum Finset.univ fun i _ =>
    (table_series (twoShape i) (twoMajors i).choose_spec).factor
      (g := fun _ => (classCount i : ℝ)) continuousAt_const).factor (g := fun _ => 1 / 48)
        continuousAt_const
  have t1 : Series oneSum := (Series.sum (loopWords 1 1) fun l hl =>
    table_series (oneShape l hl) (oneMajor l hl).choose_spec).factor (g := fun _ => 1 / 12)
      continuousAt_const
  have h := (((t2.factor (g 3)).add (t1.factor ((hr.mul (g 2)).neg))).add
    (insertTwo_series.factor (hr.pow 2))).add
      (insertOne_series.factor (g := fun _ => shiftTwoInt) continuousAt_const)
  refine h.congr (.of_forall fun d s _ => ?_)
  simp only [renormalizedAt, photonTwo, photonOne, twoSum, oneSum, id, Pi.mul_apply, Pi.neg_apply,
    Pi.pow_apply]
  ring

/-- **The Taylor series at `s = 0`** of the renormalized function, with the limit `d → 4` of the
coefficients. -/
theorem seriesLimit : ∃ u, SeriesLimit oneTableD u := by
  obtain ⟨ρ, h0, w, h1, h2⟩ := renormalizedAt_series
  refine ⟨w 4, ⟨ρ, h0, fun s hs hs' => ?_⟩, w, ?_, fun k => (h2 k).mono_left nhdsWithin_le_nhds⟩
  · exact renormalizedAt_four hs ▸ h1.self_of_nhds s hs hs'
  · exact (h1.filter_mono nhdsWithin_le_nhds).mono fun d hd => ⟨ρ, h0, hd⟩

end

end QED.FourLoop.QuenchedLoop.Num
end
