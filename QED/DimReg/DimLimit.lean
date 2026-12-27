/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimMeasure
public import QED.FourLoop.SetThree.Num.Statement
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# The limit `d → 4` of integrals over four loop momenta

`dimMeasure d j` has a component `t > 0` with the density `t ^ (d - 5)`. The substitution
`s = t ^ (d - 4)` turns `(d - 4) t ^ (d - 5) dt` into `ds`, and the point `t = s ^ (1 / (d - 4))`
tends to `0` for `s < 1` and to infinity for `s > 1`. Therefore only `t = 0` remains in the limit,
if the functions have a majorant.

* `Majorant`: a majorant of a family of functions along a filter;
* `Majorant.integrable`: such functions are integrable for `d` near `4`;
* `Majorant.tendsto`: the limit of the integrals. The functions may depend on more parameters
  than `d`, for example on a mass near a given one;
* `integrable_dimMeasure_of_le`: integrability in one dimension `d`;
* `measurePreserving_reflect`: the reflection of one momentum.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.DimReg

/-! ### The determinant of the spatial parts -/

/-- The determinant of the spatial parts of the momenta other than `j`. -/
noncomputable def spatialDet (j : Fin 4) (k : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (of fun a : Fin 3 => spatial k (j.succAbove a)).det

theorem continuous_spatialDet (j : Fin 4) : Continuous (spatialDet j) := by
  unfold spatialDet spatial
  refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
  simp only [of_apply]
  fun_prop

/-- The momenta with the unit matrix as the spatial parts of those other than `j`. -/
noncomputable def unitMomenta (j : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  j.insertNth (α := fun _ => Fin 4 → ℝ) 0 fun a => Fin.cons 0 fun b => if a = b then 1 else 0

private theorem spatialDet_add (j : Fin 4) (k : Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    spatialDet j (k + s • unitMomenta j) =
      (Matrix.charpoly (-of fun a : Fin 3 => spatial k (j.succAbove a))).eval s := by
  rw [Matrix.eval_charpoly, spatialDet]
  congr 1
  ext a b
  simp [spatial, unitMomenta, Matrix.scalar_apply, Matrix.diagonal_apply]
  ring

/-- The determinant is different from zero almost everywhere. -/
theorem ae_spatialDet_ne_zero (j : Fin 4) : ∀ᵐ k, spatialDet j k ≠ 0 := by
  have hs : MeasurableSet {k | spatialDet j k ≠ 0} :=
    ((continuous_spatialDet j).measurable (measurableSet_singleton 0)).compl
  refine (ae_ae_add_linearMap_mem_iff (LinearMap.toSpanSingleton ℝ _ (unitMomenta j)) volume volume
    hs).1 (ae_of_all _ fun k => ?_)
  have hp := (Matrix.charpoly_monic
    (-(of fun a : Fin 3 => spatial k (j.succAbove a)) : Matrix (Fin 3) (Fin 3) ℝ)).ne_zero
  have h := (Polynomial.finite_setOfPred_isRoot hp).countable.ae_notMem (volume : Measure ℝ)
  filter_upwards [h] with s hs h0
  refine hs ?_
  rwa [LinearMap.toSpanSingleton_apply, spatialDet_add] at h0

theorem abs_spatialDet_le (j : Fin 4) (k : Fin 4 → Fin 4 → ℝ) :
    |spatialDet j k| ≤ 6 * ∏ i, (1 + ‖k i‖) := by
  have h1 : |spatialDet j k| ≤ ∑ _σ : Equiv.Perm (Fin 3), ∏ i, (1 + ‖k i‖) := by
    rw [spatialDet, ← det_transpose, det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have h2 : |Equiv.Perm.sign σ • ∏ i, (of fun a : Fin 3 => spatial k (j.succAbove a))ᵀ (σ i) i| =
        ∏ i, |k (j.succAbove i) (σ i).succ| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, Finset.abs_prod, spatial]
    rw [h2, Fin.prod_univ_succAbove _ j]
    calc ∏ i, |k (j.succAbove i) (σ i).succ| ≤ ∏ i, (1 + ‖k (j.succAbove i)‖) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
            (norm_le_pi_norm (k (j.succAbove i)) _).trans (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg (k j)])
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

/-- A small power of the determinant costs a small power of the momenta. -/
theorem abs_spatialDet_rpow_le (j : Fin 4) (k : Fin 4 → Fin 4 → ℝ) {ε δ : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (hδ : ε ≤ δ) : |spatialDet j k| ^ ε ≤ 6 * ∏ i, (1 + ‖k i‖) ^ δ := by
  have hp : 1 ≤ ∏ i, (1 + ‖k i‖) := by
    refine (Finset.prod_const_one (s := (Finset.univ : Finset (Fin 4)))).symm.le.trans ?_
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
      linarith [norm_nonneg (k i)]
  calc |spatialDet j k| ^ ε ≤ (6 * ∏ i, (1 + ‖k i‖)) ^ ε :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_spatialDet_le j k) h0
    _ = 6 ^ ε * (∏ i, (1 + ‖k i‖)) ^ ε := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 6 ^ (1 : ℝ) * (∏ i, (1 + ‖k i‖)) ^ δ := by
      gcongr
      norm_num
    _ = _ := by rw [Real.rpow_one, Real.finsetProd_rpow _ _ fun i _ => by positivity]

/-! ### The substitution -/

/-- The point with the last component `s ^ (1 / ε)`. -/
noncomputable def stretch (ε : ℝ) (x : Point) : Point := (x.1, x.2 ^ ε⁻¹)

theorem measurable_stretch (ε : ℝ) : Measurable (stretch ε) := by
  unfold stretch
  fun_prop

/-- The substitution `s = t ^ ε` in one variable. -/
theorem map_rpow_inv {ε : ℝ} (hε : 0 < ε) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun s => s ^ ε⁻¹) =
      (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (ε * t ^ (ε - 1)) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have himage : (fun t : ℝ => t ^ ε) '' Ioi 0 = Ioi 0 := by
    ext s
    refine ⟨?_, fun hs => ⟨s ^ ε⁻¹, Real.rpow_pos_of_pos hs _, Real.rpow_inv_rpow hs.le hε.ne'⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact Real.rpow_pos_of_pos ht _
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t : ℝ => t ^ ε)
    measurableSet_Ioi (fun t ht => (Real.hasDerivAt_rpow_const (p := ε)
      (Or.inl (ne_of_gt ht))).hasDerivWithinAt)
    (fun a ha b hb hab => (Real.rpow_left_inj (le_of_lt ha) (le_of_lt hb) hε.ne').1 hab)
    fun s => g (s ^ ε⁻¹)
  rw [himage] at h
  rw [lintegral_map hg (by fun_prop), h, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop) hg.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  simp only [Pi.mul_apply]
  rw [abs_of_nonneg (by positivity), Real.rpow_rpow_inv ht.le hε.ne']

theorem map_stretch {ε : ℝ} (hε : 0 < ε) :
    halfSpace.map (stretch ε) =
      halfSpace.withDensity fun x => ENNReal.ofReal (ε * x.2 ^ (ε - 1)) := by
  have h := Measure.map_prod_map (volume : Measure (Fin 4 → Fin 4 → ℝ))
    (volume.restrict (Ioi (0 : ℝ))) measurable_id (g := fun s : ℝ => s ^ ε⁻¹) (by fun_prop)
  rw [Measure.map_id, map_rpow_inv hε, prod_withDensity_right (by fun_prop)] at h
  exact h.symm

theorem quasi_stretch {ε : ℝ} (hε : 0 < ε) :
    QuasiMeasurePreserving (stretch ε) halfSpace halfSpace :=
  ⟨measurable_stretch ε, by
    rw [map_stretch hε]
    exact withDensity_absolutelyContinuous _ _⟩

theorem density_eq {d : ℝ} (hd : 4 < d) (j : Fin 4) (x : Point) :
    density d j x = (d - 4)⁻¹ * |spatialDet j x.1| ^ (d - 4) * ((d - 4) * x.2 ^ (d - 4 - 1)) := by
  have h : d - 4 ≠ 0 := by linarith
  rw [density, spatialDet, show d - 4 - 1 = d - 5 by ring]
  field_simp

theorem norming_nonneg (d : ℝ) (j : Fin 4) : 0 ≤ norming d j := by
  refine inv_nonneg.2 (integral_nonneg_of_ae ?_)
  have h : ∀ᵐ x ∂halfSpace, 0 < x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h] with x hx
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le

theorem measurable_spatialDet_rpow (j : Fin 4) (ε : ℝ) :
    Measurable fun x : Point => |spatialDet j x.1| ^ ε :=
  (continuous_abs.measurable.comp
    ((continuous_spatialDet j).measurable.comp measurable_fst)).pow_const _

/-- The measure after the substitution. -/
theorem dimMeasure_eq {d : ℝ} (hd : 4 < d) (j : Fin 4) :
    dimMeasure d j = (halfSpace.map (stretch (d - 4))).withDensity fun x =>
      ENNReal.ofReal (norming d j * (d - 4)⁻¹ * |spatialDet j x.1| ^ (d - 4)) := by
  have h : 0 < d - 4 := by linarith
  rw [map_stretch h, ← withDensity_mul _ (by fun_prop)
    (((measurable_spatialDet_rpow j _).const_mul _).ennreal_ofReal), dimMeasure]
  congr 1
  funext x
  rw [Pi.mul_apply, mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (mul_nonneg
    (mul_nonneg (norming_nonneg d j) (inv_nonneg.2 h.le)) (Real.rpow_nonneg (abs_nonneg _) _)),
    density_eq hd]
  congr 1
  ring

/-- The function under the integral after the substitution. -/
noncomputable def stretched (ε : ℝ) (j : Fin 4) (F : Point → ℂ) (x : Point) : ℂ :=
  |spatialDet j x.1| ^ ε • F (stretch ε x)

theorem aestronglyMeasurable_stretched {ε : ℝ} (hε : 0 < ε) (j : Fin 4) {F : Point → ℂ}
    (hF : AEStronglyMeasurable F halfSpace) :
    AEStronglyMeasurable (stretched ε j F) halfSpace :=
  (measurable_spatialDet_rpow j ε).aestronglyMeasurable.smul
    (hF.comp_quasiMeasurePreserving (quasi_stretch hε))

theorem integral_dimMeasure {d : ℝ} (hd : 4 < d) (j : Fin 4) {F : Point → ℂ}
    (hF : AEStronglyMeasurable F halfSpace) :
    ∫ x, F x ∂dimMeasure d j =
      (norming d j * (d - 4)⁻¹) • ∫ x, stretched (d - 4) j F x ∂halfSpace := by
  have h : 0 < d - 4 := by linarith
  have hN := norming_nonneg d j
  have hm : Measurable fun x : Point => norming d j * (d - 4)⁻¹ * |spatialDet j x.1| ^ (d - 4) :=
    (measurable_spatialDet_rpow j _).const_mul _
  have hF' : AEStronglyMeasurable F (halfSpace.map (stretch (d - 4))) :=
    hF.mono_ac (quasi_stretch h).absolutelyContinuous
  rw [dimMeasure_eq hd, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_map (measurable_stretch _).aemeasurable
      (hm.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.fun_smul hF'), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [stretched, stretch]
  rw [ENNReal.toReal_ofReal (by positivity), mul_smul]

theorem integrable_dimMeasure {d : ℝ} (hd : 4 < d) (j : Fin 4) {F : Point → ℂ}
    (hF : AEStronglyMeasurable F halfSpace) (h : Integrable (stretched (d - 4) j F) halfSpace) :
    Integrable F (dimMeasure d j) := by
  have h0 : 0 < d - 4 := by linarith
  have hN := norming_nonneg d j
  have hm : Measurable fun x : Point => norming d j * (d - 4)⁻¹ * |spatialDet j x.1| ^ (d - 4) :=
    (measurable_spatialDet_rpow j _).const_mul _
  have hF' : AEStronglyMeasurable F (halfSpace.map (stretch (d - 4))) :=
    hF.mono_ac (quasi_stretch h0).absolutelyContinuous
  rw [dimMeasure_eq hd, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integrable_map_measure
      (hm.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.fun_smul hF')
      (measurable_stretch _).aemeasurable]
  refine (h.smul (norming d j * (d - 4)⁻¹)).congr (ae_of_all _ fun x => ?_)
  simp only [stretched, stretch, Function.comp_apply, Pi.smul_apply]
  rw [ENNReal.toReal_ofReal (by positivity), ← mul_smul]

/-! ### The majorant -/

/-- A majorant of a family of functions near `d = 4`. The powers with `δ` compensate the powers
`d - 4` in the measure. -/
structure Majorant {ι : Type*} (l : Filter ι) (F : ι → Point → ℂ)
    (G : (Fin 4 → Fin 4 → ℝ) → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  meas : ∀ᶠ z in l, AEStronglyMeasurable (F z) halfSpace
  int : Integrable fun k => G k * ∏ i, (1 + ‖k i‖) ^ δ
  le : ∀ᶠ z in l, ∀ᵐ x ∂halfSpace, ‖F z x‖ ≤ G x.1 * (1 + x.2) ^ (-δ)

theorem ae_halfSpace_pos : ∀ᵐ x ∂halfSpace, 0 < x.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

/-- A majorant in the last component. -/
noncomputable def cutoff (s : ℝ) : ℝ := if s ≤ 1 then 1 else s ^ (-2 : ℝ)

theorem integrable_cutoff : IntegrableOn cutoff (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun (f := fun _ => (1 : ℝ)) (integrableOn_const (by simp))
      (fun s hs => ?_) measurableSet_Ioc
    simp [cutoff, hs.2]
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).congr_fun
      (fun s hs => ?_) measurableSet_Ioi
    simp [cutoff, not_le.2 (mem_Ioi.1 hs)]

theorem stretch_le_cutoff {ε δ s : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ δ) (hs : 0 < s) :
    (1 + s ^ ε⁻¹) ^ (-δ) ≤ cutoff s := by
  have h0 : 0 < s ^ ε⁻¹ := Real.rpow_pos_of_pos hs _
  unfold cutoff
  split_ifs with h1
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  · calc (1 + s ^ ε⁻¹) ^ (-δ) ≤ (s ^ ε⁻¹) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith)
      _ = s ^ (ε⁻¹ * -δ) := (Real.rpow_mul hs.le _ _).symm
      _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (not_le.1 h1).le ?_
        rw [mul_neg, neg_le_neg_iff, inv_mul_eq_div, le_div_iff₀ hε]
        exact h

/-- **Integrability in one dimension `d`**, with the power of the determinant in the condition on
the majorant. -/
theorem integrable_dimMeasure_of_le {d δ : ℝ} (hd : 4 < d) (h5 : d - 4 < δ) (j : Fin 4)
    {F : Point → ℂ} {G : (Fin 4 → Fin 4 → ℝ) → ℝ} (hF : AEStronglyMeasurable F halfSpace)
    (hG : Integrable fun k => G k *
      |(of fun a : Fin 3 => spatial k (j.succAbove a)).det| ^ (d - 4))
    (h : ∀ᵐ x ∂halfSpace, ‖F x‖ ≤ G x.1 * (1 + x.2) ^ (-δ)) :
    Integrable F (dimMeasure d j) := by
  have h0 : 0 < d - 4 := by linarith
  have h1 : IntegrableOn (fun s : ℝ => (1 + s ^ (d - 4)⁻¹) ^ (-δ)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp))
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h2 := Real.rpow_pos_of_pos hs.1 (d - 4)⁻¹
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    · have h3 : (d - 4)⁻¹ * -δ < -1 := by
        rw [mul_neg, neg_lt_neg_iff, inv_mul_eq_div, lt_div_iff₀ h0]
        linarith
      refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt h3 one_pos)
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := one_pos.trans hs
      have h2 := Real.rpow_pos_of_pos hs0 (d - 4)⁻¹
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_mul hs0.le]
      exact Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by linarith)
  refine integrable_dimMeasure hd j hF (Integrable.mono' (hG.mul_prod h1)
    (aestronglyMeasurable_stretched h0 j hF) ?_)
  filter_upwards [(quasi_stretch h0).ae h] with x hx
  rw [stretched, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ |spatialDet j x.1| ^ (d - 4) * (G x.1 * (1 + x.2 ^ (d - 4)⁻¹) ^ (-δ)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by
      rw [spatialDet]
      ring

/-- **The reflection of one momentum preserves the measure.** -/
theorem measurePreserving_reflect {d : ℝ} (_hd : 4 < d) (i j : Fin 4) :
    MeasurePreserving (fun x : Point => (Function.update x.1 i (-x.1 i), x.2))
      (dimMeasure d j) (dimMeasure d j) := by
  set T : Point → Point := fun x => (Function.update x.1 i (-x.1 i), x.2) with hT
  have h1 : MeasurePreserving (fun k : Fin 4 → Fin 4 → ℝ => Function.update k i (-k i)) := by
    have h := volume_preserving_pi (f := fun (a : Fin 4) (v : Fin 4 → ℝ) => if a = i then -v else v)
      fun a => by
        by_cases ha : a = i
        · simpa only [ha, ite_true] using
            Measure.measurePreserving_neg (volume : Measure (Fin 4 → ℝ))
        · simp only [ha, ite_false]
          exact MeasurePreserving.id _
    convert h using 3 with k a
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]
  have h2 : MeasurePreserving T halfSpace halfSpace := h1.prod (MeasurePreserving.id _)
  have h3 (x : Point) : density d j (T x) = density d j x := by
    have h4 : (of fun a : Fin 3 => spatial (T x).1 (j.succAbove a)) = of fun a b =>
        (if j.succAbove a = i then (-1 : ℝ) else 1) *
          (of fun a : Fin 3 => spatial x.1 (j.succAbove a)) a b := by
      ext a b
      by_cases ha : j.succAbove a = i
      · simp [hT, spatial, ha]
      · simp [hT, spatial, ha]
    have h5 : |∏ a : Fin 3, (if j.succAbove a = i then (-1 : ℝ) else 1)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun a _ => by split_ifs <;> simp
    rw [density, density, h4, det_mul_column, abs_mul, h5, one_mul]
  have hm : Measurable fun x : Point => ENNReal.ofReal (norming d j * density d j x) := by
    have h6 : Measurable fun x : Point => density d j x :=
      (measurable_spatialDet_rpow j (d - 4)).mul (measurable_snd.pow_const _)
    exact (h6.const_mul _).ennreal_ofReal
  refine ⟨h2.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply h2.measurable hs, dimMeasure, withDensity_apply _ (h2.measurable hs),
    withDensity_apply _ hs, ← h2.setLIntegral_comp_preimage hs hm]
  simp only [h3]

variable {ι : Type*} {l : Filter ι} {F : ι → Point → ℂ} {G : (Fin 4 → Fin 4 → ℝ) → ℝ} {δ : ℝ}
  {d : ι → ℝ}

theorem eventually_dim (hd : Tendsto d l toFour) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in l, 0 < d z - 4 ∧ d z - 4 ≤ η := by
  have h1 : ∀ᶠ e in toFour, e < 4 + η :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [hd.eventually h1, hd.eventually QED.FourLoop.SetThree.Num.toFour_dims]
    with z h2 h3
  exact ⟨by linarith [h3.1], by linarith⟩

/-- The bound after the substitution. -/
theorem Majorant.stretched_le (h : Majorant l F G δ) (hd : Tendsto d l toFour) (j : Fin 4) :
    ∀ᶠ z in l, 0 < d z - 4 ∧ 2 * (d z - 4) ≤ δ ∧ ∀ᵐ x ∂halfSpace,
      0 ≤ G x.1 * ∏ i, (1 + ‖x.1 i‖) ^ δ ∧ ‖stretched (d z - 4) j (F z) x‖ ≤
        6 * (G x.1 * ∏ i, (1 + ‖x.1 i‖) ^ δ) * (1 + x.2 ^ (d z - 4)⁻¹) ^ (-δ) := by
  have hδ := h.pos
  filter_upwards [h.le, eventually_dim hd (lt_min one_pos (half_pos hδ))] with z hz ⟨h1, h2⟩
  have h3 := h2.trans (min_le_left _ _)
  have h4 := h2.trans (min_le_right _ _)
  refine ⟨h1, by linarith, ?_⟩
  filter_upwards [(quasi_stretch h1).ae hz, ae_halfSpace_pos] with x hx h0
  have hx : ‖F z (stretch (d z - 4) x)‖ ≤ G x.1 * (1 + x.2 ^ (d z - 4)⁻¹) ^ (-δ) := hx
  have h5 : 0 < (1 + x.2 ^ (d z - 4)⁻¹) ^ (-δ) :=
    Real.rpow_pos_of_pos (add_pos one_pos (Real.rpow_pos_of_pos h0 _)) _
  have hG : 0 ≤ G x.1 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) h5
  refine ⟨by positivity, ?_⟩
  rw [stretched, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (6 * ∏ i, (1 + ‖x.1 i‖) ^ δ) * (G x.1 * (1 + x.2 ^ (d z - 4)⁻¹) ^ (-δ)) :=
        mul_le_mul (abs_spatialDet_rpow_le j x.1 h1.le h3 (by linarith)) hx (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- The integrable majorant after the substitution. -/
theorem Majorant.integrable_bound (h : Majorant l F G δ) :
    Integrable (fun x : Point => 6 * (G x.1 * ∏ i, (1 + ‖x.1 i‖) ^ δ) * cutoff x.2) halfSpace :=
  (h.int.const_mul 6).mul_prod integrable_cutoff

theorem Majorant.le_bound (h : Majorant l F G δ) (hd : Tendsto d l toFour) (j : Fin 4) :
    ∀ᶠ z in l, ∀ᵐ x ∂halfSpace, ‖stretched (d z - 4) j (F z) x‖ ≤
      6 * (G x.1 * ∏ i, (1 + ‖x.1 i‖) ^ δ) * cutoff x.2 := by
  filter_upwards [h.stretched_le hd j] with z ⟨h1, h2, h3⟩
  filter_upwards [h3, ae_halfSpace_pos] with x ⟨h4, h5⟩ h0
  exact h5.trans (mul_le_mul_of_nonneg_left (stretch_le_cutoff h1 h2 h0) (by positivity))

/-- **A function with a majorant is integrable** for the measure in `d` dimensions, `d` near
`4`. -/
theorem Majorant.integrable (h : Majorant l F G δ) (hd : Tendsto d l toFour) (j : Fin 4) :
    ∀ᶠ z in l, Integrable (F z) (dimMeasure (d z) j) := by
  filter_upwards [h.le_bound hd j, h.meas, eventually_dim hd one_pos] with z h1 h2 h3
  exact integrable_dimMeasure (by linarith [h3.1]) j h2
    (h.integrable_bound.mono' (aestronglyMeasurable_stretched h3.1 j h2) h1)

/-! ### The limit -/

/-- The limit of the integrals after the substitution. Only the part `s < 1` remains. -/
theorem tendsto_stretched [l.IsCountablyGenerated] (h : Majorant l F G δ) (hd : Tendsto d l toFour)
    (j : Fin 4) {f : (Fin 4 → Fin 4 → ℝ) → ℂ}
    (hf : ∀ᵐ k, Tendsto (fun z : ι × ℝ => F z.1 (k, z.2)) (l ×ˢ 𝓝[>] 0) (𝓝 (f k))) :
    Tendsto (fun z => ∫ x, stretched (d z - 4) j (F z) x ∂halfSpace) l (𝓝 (∫ k, f k)) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hb := hu.eventually (h.le_bound hd j)
  have hs := hu.eventually (h.stretched_le hd j)
  have hm := hu.eventually h.meas
  have hε : Tendsto (fun n => d (u n) - 4) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hs.mono fun n hn => hn.1⟩
    have h1 : Tendsto (fun n => d (u n)) atTop (𝓝 4) := (hd.comp hu).mono_right nhdsWithin_le_nhds
    simpa using h1.sub_const 4
  have hi : Tendsto (fun n => (d (u n) - 4)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hε
  have e : ∫ k, f k = ∫ x : Point, f x.1 * (Iio (1 : ℝ)).indicator 1 x.2 ∂halfSpace := by
    rw [halfSpace, integral_prod_mul, setIntegral_indicator measurableSet_Iio]
    simp [Ioi_inter_Iio]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ hb h.integrable_bound ?_
  · filter_upwards [hm, hs] with n h1 h2
    exact aestronglyMeasurable_stretched h2.1 j h1
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    have h1 : ∀ᵐ x ∂halfSpace, ∀ n ≥ N, ‖stretched (d (u n) - 4) j (F (u n)) x‖ ≤
        6 * (G x.1 * ∏ i, (1 + ‖x.1 i‖) ^ δ) * (1 + x.2 ^ (d (u n) - 4)⁻¹) ^ (-δ) := by
      rw [ae_all_iff]
      intro n
      by_cases hn : N ≤ n
      · filter_upwards [(hN n hn).2.2] with x hx _ using hx.2
      · exact ae_of_all _ fun x h => absurd h hn
    have h2 : ∀ᵐ x ∂halfSpace, x.2 ≠ 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (Measure.ae_ne volume 1))
    filter_upwards [h1, h2, ae_halfSpace_pos, Measure.quasiMeasurePreserving_fst.ae hf,
      Measure.quasiMeasurePreserving_fst.ae (ae_spatialDet_ne_zero j)] with x h1 h2 h0 h3 h4
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · have h6 : Tendsto (fun n => x.2 ^ (d (u n) - 4)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(tendsto_rpow_atTop_of_base_lt_one x.2 (by linarith) h5).comp hi,
          Eventually.of_forall fun n => Real.rpow_pos_of_pos h0 _⟩
      have h7 : Tendsto (fun n => |spatialDet j x.1| ^ (d (u n) - 4)) atTop (𝓝 1) := by
        have := (Real.continuousAt_const_rpow (b := 0) (abs_pos.2 h4).ne').tendsto.comp
          (hε.mono_right nhdsWithin_le_nhds)
        rwa [Real.rpow_zero] at this
      have h8 := h7.smul (h3.comp (hu.prodMk h6))
      rw [one_smul] at h8
      simpa [stretched, stretch, indicator_of_mem (mem_Iio.2 h5)] using h8
    · rw [indicator_of_notMem (by simpa using h5.le), mul_zero]
      have h6 : Tendsto (fun n => 1 + x.2 ^ (d (u n) - 4)⁻¹) atTop atTop :=
        tendsto_atTop_add_const_left _ _ ((tendsto_rpow_atTop_of_base_gt_one x.2 h5).comp hi)
      have h7 := ((tendsto_rpow_neg_atTop h.pos).comp h6).const_mul
        (6 * (G x.1 * ∏ i, (1 + ‖x.1 i‖) ^ δ))
      rw [mul_zero] at h7
      exact squeeze_zero_norm' (eventually_atTop.2 ⟨N, h1⟩) h7

/-! ### The factor of the measure -/

/-- The Gaussian function which fixes the factor. -/
noncomputable def gaussian (x : Point) : ℝ := Real.exp (-(∑ i, ∑ μ, x.1 i μ ^ 2 + x.2 ^ 2))

theorem integral_gaussian_four :
    ∫ k : Fin 4 → Fin 4 → ℝ, Real.exp (-∑ i, ∑ μ, k i μ ^ 2) = Real.pi ^ 8 := by
  have h1 : ∫ v : Fin 4 → ℝ, Real.exp (-∑ μ, v μ ^ 2) = Real.pi ^ 2 := by
    have h := integral_fintype_prod_volume_eq_pow (ι := Fin 4) fun x : ℝ => Real.exp (-x ^ 2)
    have h2 := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at h2
    rw [h2, Fintype.card_fin, show √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 by ring,
      Real.sq_sqrt Real.pi_pos.le] at h
    simpa [← Real.exp_sum] using h
  have h := integral_fintype_prod_volume_eq_pow (ι := Fin 4)
    fun v : Fin 4 → ℝ => Real.exp (-∑ μ, v μ ^ 2)
  rw [h1, Fintype.card_fin, ← pow_mul] at h
  simpa [← Real.exp_sum] using h

theorem majorant_gaussian (l : Filter ι) : Majorant l (fun _ x => (gaussian x : ℂ))
    (fun k => 2 * Real.exp (-∑ i, ∑ μ, k i μ ^ 2)) 1 where
  pos := one_pos
  meas := Eventually.of_forall fun _ => by
    refine Measurable.aestronglyMeasurable ?_
    unfold gaussian
    fun_prop
  int := by
    have h1 : Integrable fun v : Fin 4 → ℝ => ∏ μ, (2 * Real.exp (-(1 / 2) * v μ ^ 2)) :=
      Integrable.fintype_prod fun _ => (integrable_exp_neg_mul_sq (by norm_num)).const_mul 2
    have h2 : Integrable fun v : Fin 4 → ℝ => Real.exp (-∑ μ, v μ ^ 2) * (1 + ‖v‖) := by
      refine h1.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
      have h3 : ‖v‖ ^ 2 ≤ ∑ μ, v μ ^ 2 := by
        rw [← Real.le_sqrt (norm_nonneg _) (by positivity),
          pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro μ
        exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun μ => v μ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ))
      have h4 : 1 + ‖v‖ ≤ 2 * Real.exp (∑ μ, v μ ^ 2 / 2) := by
        rw [← Finset.sum_div]
        nlinarith [Real.add_one_le_exp ((∑ μ, v μ ^ 2) / 2), sq_nonneg (‖v‖ - 1)]
      rw [Real.norm_of_nonneg (by positivity), Finset.prod_mul_distrib, ← Real.exp_sum]
      calc _ ≤ Real.exp (-∑ μ, v μ ^ 2) * (2 * Real.exp (∑ μ, v μ ^ 2 / 2)) := by gcongr
        _ = 2 * Real.exp (∑ μ, -(1 / 2) * v μ ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add, ← Finset.sum_div, ← Finset.mul_sum]
          congr 2
          ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          norm_num
    have h3 := (Integrable.fintype_prod (ι := Fin 4) fun _ => h2).const_mul 2
    refine h3.congr (ae_of_all _ fun k => ?_)
    simp only [Real.rpow_one]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, mul_assoc]
  le := Eventually.of_forall fun _ => by
    filter_upwards [ae_halfSpace_pos] with x h0
    have h1 : 1 + x.2 ≤ 2 * Real.exp (x.2 ^ 2) := by
      nlinarith [Real.add_one_le_exp (x.2 ^ 2), sq_nonneg (x.2 - 1)]
    rw [Complex.norm_real, gaussian, Real.norm_of_nonneg (Real.exp_pos _).le, neg_add,
      Real.exp_add, Real.rpow_neg (by linarith), Real.rpow_one, ← div_eq_mul_inv,
      le_div_iff₀ (by linarith), mul_assoc, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    exact h1

theorem integral_stretched_gaussian {d : ℝ} (hd : 4 < d) (j : Fin 4) :
    ∫ x, stretched (d - 4) j (fun x => (gaussian x : ℂ)) x ∂halfSpace =
      ((d - 4) * ∫ x, density d j x * gaussian x ∂halfSpace : ℝ) := by
  have h : 0 < d - 4 := by linarith
  have hg : Measurable gaussian := by
    unfold gaussian
    fun_prop
  have h1 : AEStronglyMeasurable (fun x : Point => |spatialDet j x.1| ^ (d - 4) * gaussian x)
      (halfSpace.map (stretch (d - 4))) :=
    ((measurable_spatialDet_rpow j _).mul hg).aestronglyMeasurable
  have h2 : Measurable fun x : Point => (d - 4) * x.2 ^ (d - 4 - 1) := by fun_prop
  have h3 := integral_map (measurable_stretch _).aemeasurable h1
  rw [map_stretch h, integral_withDensity_eq_integral_toReal_smul h2.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h3
  rw [← integral_const_mul]
  calc _ = ((∫ x, |spatialDet j (stretch (d - 4) x).1| ^ (d - 4) *
        gaussian (stretch (d - 4) x) ∂halfSpace : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [stretched, stretch]
    _ = _ := by
      rw [← h3]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_halfSpace_pos] with x h0
      rw [ENNReal.toReal_ofReal (by positivity), density_eq hd, smul_eq_mul]
      field_simp

/-- The factor of the measure behaves like `(d - 4) / π ^ 8`. -/
theorem tendsto_norming [l.IsCountablyGenerated] (hd : Tendsto d l toFour) (j : Fin 4) :
    Tendsto (fun z => norming (d z) j * (d z - 4)⁻¹) l (𝓝 (Real.pi ^ 8)⁻¹) := by
  have h := tendsto_stretched (majorant_gaussian l) hd j
    (f := fun k => ((Real.exp (-∑ i, ∑ μ, k i μ ^ 2) : ℝ) : ℂ)) (ae_of_all _ fun k => by
      have h1 : Continuous fun t : ℝ => (gaussian (k, t) : ℂ) := by
        unfold gaussian
        fun_prop
      have h2 := h1.tendsto 0
      simp only [gaussian, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h2
      exact (h2.mono_left nhdsWithin_le_nhds).comp tendsto_snd)
  rw [integral_complex_ofReal, integral_gaussian_four] at h
  have h1 := ((Complex.continuous_re.tendsto _).comp h).inv₀ (by
    rw [Complex.ofReal_re]
    positivity)
  rw [Complex.ofReal_re] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_dim hd one_pos] with z hz
  rw [Function.comp_apply, integral_stretched_gaussian (by linarith [hz.1]), Complex.ofReal_re,
    norming, mul_inv, mul_comm]
  rfl

/-- **The limit `d → 4` of the integrals of functions with a majorant.** -/
theorem Majorant.tendsto [l.IsCountablyGenerated] (h : Majorant l F G δ) (hd : Tendsto d l toFour)
    (j : Fin 4) {f : (Fin 4 → Fin 4 → ℝ) → ℂ}
    (hf : ∀ᵐ k, Tendsto (fun z : ι × ℝ => F z.1 (k, z.2)) (l ×ˢ 𝓝[>] 0) (𝓝 (f k))) :
    Tendsto (fun z => ∫ x, F z x ∂dimMeasure (d z) j) l
      (𝓝 ((Real.pi ^ 8)⁻¹ * ∫ k, f k)) := by
  have h1 := (tendsto_norming hd j).smul (tendsto_stretched h hd j hf)
  rw [Complex.real_smul] at h1
  refine h1.congr' ?_
  filter_upwards [h.meas, eventually_dim hd one_pos] with z h2 h3
  exact (integral_dimMeasure (by linarith [h3.1]) j h2).symm

end QED.DimReg

end
