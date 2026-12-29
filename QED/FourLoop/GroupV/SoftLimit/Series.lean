/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# The factor of a soft crossing photon

* `integral_photonDensity_div_sq`: this factor as an integral.
* `reading_of_no_crossing`: without a crossing photon only the tree is left.
* `mul_softFactor_erase`: the factors of the soft crossing photons, one after the other.
* `rescaledSeries_eq_scaledSeries`: the scale `τ` for the photons of `S` as a family of scales.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

/-- A real number with the imaginary part `a`. -/
private def shiftedCoord (a s : ℝ) : ℂ :=
  (s : ℂ) + (a : ℂ) * Complex.I

/-- The Gaussian weight on the line with the imaginary part `a`. -/
private def shiftedGaussian (t a s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * shiftedCoord a s ^ 2)

/-- A shifted number has at least the size `a`. -/
private theorem le_norm_shiftedCoord {a : ℝ} (ha : 0 < a) (s : ℝ) :
    a ≤ ‖shiftedCoord a s‖ := by
  have him : (shiftedCoord a s).im = a := by
    simp [shiftedCoord, Complex.add_im, Complex.mul_im]
  simpa only [him, abs_of_pos ha] using Complex.abs_im_le_norm (shiftedCoord a s)

/-- A shifted number is not zero. -/
private theorem shiftedCoord_ne_zero {a : ℝ} (ha : 0 < a) (s : ℝ) :
    shiftedCoord a s ≠ 0 :=
  norm_pos_iff.mp (ha.trans_le (le_norm_shiftedCoord ha s))

/-- The Gaussian weight is integrable on the shifted line. -/
private theorem integrable_shiftedGaussian {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Integrable (shiftedGaussian t a) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I (b := (t : ℂ))
    (by simpa using ht) a

/-- The Gaussian integral does not depend on the shift. -/
private theorem integral_shiftedGaussian {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ s, shiftedGaussian t a s) = (((Real.pi / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  unfold shiftedGaussian shiftedCoord
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (t : ℂ))
    (by simpa using ht) a, Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / t)]
  push_cast
  rfl

/-- The Gaussian weight divided by a power of the shifted number is integrable. -/
private theorem integrable_shiftedGaussian_div {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (n : ℕ) : Integrable (fun s => shiftedGaussian t a s / shiftedCoord a s ^ n) := by
  have hw : Continuous (shiftedCoord a) := Complex.continuous_ofReal.add continuous_const
  have hn (s : ℝ) : shiftedCoord a s ^ n ≠ 0 := pow_ne_zero n (shiftedCoord_ne_zero ha s)
  simp only [div_eq_mul_inv]
  refine (integrable_shiftedGaussian ht a).mul_bdd (c := (a ^ n)⁻¹)
    (((hw.pow n).inv₀ hn).aestronglyMeasurable) ?_
  filter_upwards [] with s
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_norm_shiftedCoord ha s) n)

/-- The derivative of the weight divided by the shifted number, with a minus sign. -/
private theorem hasDerivAt_neg_shiftedGaussian_div (t : ℝ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun y => -(shiftedGaussian t a y / shiftedCoord a y))
      (shiftedGaussian t a s / shiftedCoord a s ^ 2 + 2 * (t : ℂ) * shiftedGaussian t a s)
      s := by
  have hw : HasDerivAt (shiftedCoord a) 1 s := by
    change HasDerivAt (fun y : ℝ => (y : ℂ) + (a : ℂ) * Complex.I) 1 s
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((a : ℂ) * Complex.I)
  have hG : HasDerivAt (shiftedGaussian t a)
      (shiftedGaussian t a s * (-(t : ℂ) * (2 * shiftedCoord a s))) s := by
    change HasDerivAt (fun y : ℝ => Complex.exp (-(t : ℂ) * shiftedCoord a y ^ 2)) _ s
    simpa only [shiftedGaussian, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      ((hw.fun_pow 2).const_mul (-(t : ℂ))).cexp
  convert (hG.fun_div hw (shiftedCoord_ne_zero ha s)).fun_neg using 1
  field_simp [shiftedCoord_ne_zero ha s]
  ring

/-- The integral of the weight divided by the square, by an integration by parts. -/
private theorem integral_shiftedGaussian_div_sq {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (∫ s, shiftedGaussian t a s / shiftedCoord a s ^ 2) =
      (-2 * (t : ℂ)) * (((Real.pi / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hq := integrable_shiftedGaussian_div ht ha 2
  have hG := (integrable_shiftedGaussian ht a).const_mul (2 * (t : ℂ))
  have hF : Integrable (fun s => -(shiftedGaussian t a s / shiftedCoord a s)) := by
    simpa only [pow_one] using (integrable_shiftedGaussian_div ht ha 1).fun_neg
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (hasDerivAt_neg_shiftedGaussian_div t ha) (hq.add hG) hF
  rw [integral_add hq hG, integral_const_mul, integral_shiftedGaussian ht] at hz
  linear_combination hz

/-- The factor of the direction `μ`: with the shift and the division for the energy, a real
Gaussian for the others. -/
private def coordFactor {D : ℕ} [NeZero D] (t : ℝ) (μ : Fin D) : ℝ → ℂ :=
  if μ = 0 then fun s => shiftedGaussian t (1 / 16) s / shiftedCoord (1 / 16) s ^ 2
  else shiftedGaussian t 0

/-- The integrand is a product over the directions. -/
private theorem photonDensity_div_sq_eq_prod (n : ℕ) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    photonDensity ⟨1, t⟩ x / (scaledMomentum 1 x 0) ^ 2 =
      ((t / Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ∏ μ, coordFactor t μ (x μ) := by
  have hshift : ((1 / 16 : ℝ) : ℂ) * Complex.I = Complex.I / 16 := by
    push_cast
    ring
  simp only [photonDensity, one_pow, one_mul, GammaRep.sqNorm, Finset.mul_sum, Complex.exp_sum]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [coordFactor, scaledMomentum, Complex.ofReal_one, one_mul, ite_true, Fin.succ_ne_zero,
    ite_false, shiftedGaussian, shiftedCoord, Complex.ofReal_zero, zero_mul, add_zero, hshift]
  ring

/-- The powers of `π` cancel. -/
private theorem photonDensity_normalization (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let e := ((n + 1 : ℕ) : ℝ) / 2
    let r := (Real.pi / t) ^ (1 / 2 : ℝ)
    (t / Real.pi ^ e) * ((-2 * t) * r * r ^ n) = -2 * t ^ (2 - e) := by
  dsimp
  have he : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) / 2 := by ring
  have hpow : ((Real.pi / t) ^ (1 / 2 : ℝ)) ^ (n + 1) =
      Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) / t ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), he,
      Real.div_rpow Real.pi_pos.le ht.le]
  rw [mul_assoc (-2 * t), ← pow_succ', hpow, Real.rpow_sub ht, Real.rpow_two]
  field_simp [Real.rpow_pos_of_pos Real.pi_pos, Real.rpow_pos_of_pos ht]

section

/-- **The factor of a soft crossing photon** as an integral. -/
theorem integral_photonDensity_div_sq (D : ℕ) [NeZero D] (t : ℝ) (ht : t > 0) :
    Integrable (fun x : Fin D → ℝ => photonDensity ⟨1, t⟩ x / scaledMomentum 1 x 0 ^ 2) ∧
    ∫ x : Fin D → ℝ, photonDensity ⟨1, t⟩ x / scaledMomentum 1 x 0 ^ 2 =
      ((-2 * t ^ (2 - (D : ℝ) / 2) : ℝ) : ℂ) := by
  have hD : NeZero D := inferInstance
  cases D with
  | zero => exact (hD.out rfl).elim
  | succ n =>
    simp_rw [photonDensity_div_sq_eq_prod n t]
    have ha : 0 < (1 / 16 : ℝ) := by norm_num
    constructor
    · refine (Integrable.fintype_prod (fun μ : Fin (n + 1) => ?_)).const_mul _
      by_cases hμ : μ = 0
      · simpa only [coordFactor, hμ, ite_true] using integrable_shiftedGaussian_div ht ha 2
      · simpa only [coordFactor, hμ, ite_false] using integrable_shiftedGaussian ht 0
    · rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_succ]
      simp only [coordFactor, ite_true, Fin.succ_ne_zero, ite_false,
        integral_shiftedGaussian_div_sq ht ha, integral_shiftedGaussian ht,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast photonDensity_normalization n ht

end

/-- A vertex needs a crossing photon. -/
private theorem bareVertex_eq_zero (W : WordValues) (mag : Bool) (d : ℝ)
    (t : Times) (c : Sides) (j k : ℕ) (U : Finset Photon) (hU : ∀ i ∈ U, c i ≠ Side.crossing) :
    bareVertex W mag d t c j k U = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_Ico.mp hp
  have hproper : GroupV.IsIrreducibleWord U (List.ofFn w) := (Finset.mem_filter.mp hw).2
  obtain ⟨i, hi, hcount⟩ := hproper.2.2.2 p hp₁ (by simpa only [List.length_ofFn] using hp₂)
  refine ite_eq_right (fun hc => hU i hi ?_)
  simpa only [sidesAt, hcount] using hc i hi

section

/-- Without a crossing photon only the tree is left. -/
theorem reading_of_no_crossing (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    (T : Finset Photon) (mag : Bool) (hT : photonsOfKind c T Side.crossing = ∅) :
    vertexSeries W mag d t c T = if mag = false ∧ T = ∅ then 1 else 0 := by
  have hzero (j k : ℕ) (U : Finset Photon) (hU : U ⊆ T) : bareVertex W mag d t c j k U = 0 := by
    refine bareVertex_eq_zero W mag d t c j k U (fun i hi hc => ?_)
    have hm : i ∈ photonsOfKind c T Side.crossing := Finset.mem_filter.mpr ⟨hU hi, hc⟩
    simp only [hT, Finset.notMem_empty] at hm
  have hs : (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      Series.mul (bareVertex W mag d t c j k)
        (Series.mul (Series.pow (massShift W d t c Side.before) j) (Series.pow
            (massShift W d t c Side.after) k))) T = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [hzero j k U (Finset.mem_powerset.mp hU), zero_mul]
  rw [vertexSeries, Pi.add_apply, hs, add_zero]
  cases mag <;> simp [Series.one]

end

/-- In the product only the soft photons of the support belong to `softFactor`. -/
private theorem mul_softFactor_eq (d : ℝ) (t : Times) (S : Finset Photon) (c : Sides)
    (g : Series) (T : Finset Photon) :
    Series.mul (softFactor d t S c) (Series.awayFrom S g) T =
      softFactor d t S c (T ∩ S) * g (T \ S) := by
  unfold Series.mul
  rw [Finset.sum_eq_single_of_mem (T ∩ S) (Finset.mem_powerset.mpr Finset.inter_subset_left)]
  · have hdiff : T \ (T ∩ S) = T \ S := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hdiff, Series.awayFrom, ite_eq_left Finset.sdiff_disjoint]
  · intro U hU hne
    have hUT := Finset.mem_powerset.mp hU
    by_cases hUS : U ⊆ S
    · have hn : ¬ Disjoint (T \ U) S := by
        intro hd
        apply hne
        refine Finset.Subset.antisymm (Finset.subset_inter hUT hUS) ?_
        intro j hj
        obtain ⟨hjT, hjS⟩ := Finset.mem_inter.mp hj
        by_contra hjU
        exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hjT, hjU⟩) hjS
      simp [Series.awayFrom, hn]
    · simp [softFactor, hUS]

/-- A soft crossing photon gives one factor. -/
private theorem softFactor_erase (d : ℝ) (t : Times) {U S : Finset Photon} (c : Sides) {i : Photon}
    (hU : U ⊆ S) (hi : i ∈ U) (hc : c i = Side.crossing) :
    softFactor d t S c U = softWeight d t i * softFactor d t S c (U.erase i) := by
  have hsub : U.erase i ⊆ S := (Finset.erase_subset _ _).trans hU
  have hcol : (∀ j ∈ U, c j = Side.crossing) ↔ ∀ j ∈ U.erase i, c j = Side.crossing := by
    refine ⟨fun h j hj => h j (Finset.mem_of_mem_erase hj), fun h j hj => ?_⟩
    by_cases hji : j = i
    · simpa only [hji] using hc
    · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  simp only [softFactor, hU, hsub, true_and, hcol]
  split_ifs
  · exact (Finset.mul_prod_erase U (softWeight d t) hi).symm
  · exact (mul_zero _).symm

section

/-- The factors of the soft crossing photons, one after the other. -/
theorem mul_softFactor_erase (d : ℝ) (t : Times) (S : Finset Photon) (c : Sides) (g : Series)
    (T : Finset Photon) (i : Photon) (hi : i ∈ T ∩ S) (hc : c i = Side.crossing) :
    Series.mul (softFactor d t S c) (Series.awayFrom S g) T =
      softWeight d t i *
        Series.mul (softFactor d t S c) (Series.awayFrom S g) (T.erase i) := by
  have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
  have hiDiff : i ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hiS
  rw [mul_softFactor_eq, mul_softFactor_eq, Finset.erase_inter, Finset.erase_sdiff_comm,
    Finset.erase_eq_of_notMem hiDiff, softFactor_erase d t c Finset.inter_subset_right hi hc,
    mul_assoc]

end

/-! ### The scales of a soft set -/

/-- The scales `softScales S τ` are in `(0, 1]`. -/
theorem softScales_mem (S : Finset Photon) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    softScales S τ ∈ unitScales := by
  have hpos (i : Photon) : 0 < softScales S τ i := by
    by_cases hi : i ∈ S <;> simp [softScales, hi, hτ.1]
  have hle (i : Photon) : softScales S τ i ≤ 1 := by
    by_cases hi : i ∈ S <;> simp [softScales, hi, hτ.2]
  exact ⟨fun i => ⟨(hpos i).le, hle i⟩, mem_orth.mpr hpos⟩

/-- A series with the photons of `S` at the scale `τ` is the series at the scales `softScales S τ`.
-/
theorem rescaledSeries_eq_scaledSeries (d : ℝ) (t : Times) (S : Finset Photon) (f : Times →
    Series)
    (T : Finset Photon) {τ : ℝ} (hτ : 0 < τ) :
    rescaledSeries false d t S f τ T = scaledSeries d t (softScales S τ) f T := by
  have hweight : (∏ i ∈ T, softScales S τ i ^ (4 - d)) = scaleWeight false d τ S T := by
    calc
      _ = ∏ i ∈ T, if i ∈ S then τ ^ (4 - d) else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [softScales, hi]
      _ = (τ ^ (4 - d)) ^ (S ∩ T).card := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_comm T S,
            Finset.prod_const]
      _ = _ := by
        simp only [scaleWeight, Bool.false_eq_true, ite_false]
        rw [mul_comm, Real.rpow_mul_natCast hτ.le]
  have htime : (fun i => t i / (softScales S τ i) ^ 2) = rescaledTimes false S τ t := by
    funext i
    by_cases hi : i ∈ S <;> simp [softScales, rescaledTimes, hi]
  simp only [rescaledSeries, scaledSeries, hweight, htime]

/-- A bound by a multiple of `τ` for `τ` in `(0, 1]`. -/
theorem isBigO_of_norm_le {f : ℝ → ℂ} (C : ℝ) (h : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖f τ‖ ≤ C * τ) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) f (fun τ : ℝ => τ) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
  simpa only [Real.norm_of_nonneg hτ.1.le] using h τ hτ

end

end QED.FourLoop.GroupV.SoftLimit
