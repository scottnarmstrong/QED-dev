/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerTerm
public import QED.FourLoop.SetFour.InnerWard
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Group IV(d): the bounds of the light-by-light tensor

The bounds at fixed Feynman parameters are integrated over the simplex; the weight is
`∏ x_j^(-3/4)`, which is integrable.

* `box_integrableOn`: the integrand of `box` is integrable;
* `box_sub_le`: the difference of two values of `box`;
* `box_sub_real`: the bound for the imaginary parts of the energies;
* `box_bound`: the bound of `box` by the softest photon;
* `box_mass`: the bound for a common factor of all momenta;
* `Wide.box_mass_real`: the effect of the imaginary parts of the energies on this change.

The bounds `box_bound` and `box_mass` use that `box` vanishes when one photon momentum is zero.
-/

@[expose] public section

open Complex MeasureTheory Matrix

namespace QED.FourLoop.InnerLight

/-! ### The weight is integrable -/

/-- The weight of one Feynman parameter, `t^(-3/4)`. -/
private noncomputable def rootPow (t : ℝ) : ℝ := (√t)⁻¹ * √((√t)⁻¹)

private theorem rootPow_nonneg (t : ℝ) : 0 ≤ rootPow t := by unfold rootPow; positivity

private theorem rootPow_eq {t : ℝ} (ht : 0 < t) : rootPow t = t ^ (-(3 / 4) : ℝ) := by
  rw [rootPow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht]
  norm_num

private theorem rootWeight_eq (x : Fin 3 → ℝ) : rootWeight x = ∏ j, rootPow (weights x j) := by
  have h (j : Fin 4) : 0 ≤ lineWeight j x := by unfold lineWeight; positivity
  simp only [rootWeight, ringWeight, Fin.prod_univ_four, rootPow]
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2)),
    Real.sqrt_mul (mul_nonneg (h 0) (h 1)), Real.sqrt_mul (h 0)]
  simp only [lineWeight]
  ring

/-- The product of the weights over the cube. -/
private noncomputable def cubeWeight : (Fin 3 → ℝ) → ℝ :=
  (Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) 1).indicator fun x => ∏ l, rootPow (x l)

private theorem cubeWeight_nonneg (x : Fin 3 → ℝ) : 0 ≤ cubeWeight x :=
  Set.indicator_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => rootPow_nonneg _) x

private theorem integrable_cubeWeight : Integrable cubeWeight := by
  have h1 : IntegrableOn rootPow (Set.Ioc 0 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    exact h.congr_fun (fun t ht => (rootPow_eq ht.1).symm) measurableSet_Ioc
  have hm : MeasurableSet (Set.pi Set.univ fun _ : Fin 3 => Set.Ioc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [cubeWeight, integrable_indicator_iff hm, IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => h1

/-- The affine map which exchanges the Feynman parameters `0` and `l + 1`. -/
private noncomputable def swapMap (l : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Function.update x l (1 - ∑ i, x i)

private noncomputable def swapLin (l : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := Function.update x l (-∑ i, x i)
  map_add' x y := by
    funext i
    by_cases h : i = l
    · subst h; simp [Finset.sum_add_distrib, add_comm]
    · simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i = l
    · subst h; simp [Finset.mul_sum]
    · simp [h]

private theorem swapLin_swapLin (l : Fin 3) : swapLin l ∘ₗ swapLin l = LinearMap.id := by
  ext x i
  revert i
  fin_cases l <;> fin_cases x <;> intro i <;> fin_cases i <;>
    simp [swapLin, Fin.sum_univ_three, Function.update]

private theorem measurePreserving_swapMap (l : Fin 3) : MeasurePreserving (swapMap l) := by
  have hdet : |LinearMap.det (swapLin l)| = 1 := by
    have h := congrArg LinearMap.det (swapLin_swapLin l)
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]
  have h0 : LinearMap.det (swapLin l) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  have h1 : MeasurePreserving (swapLin l) := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi h0, abs_inv, hdet, inv_one,
      ENNReal.ofReal_one, one_smul]
  have h2 := (measurePreserving_add_right volume (Pi.single l (1 : ℝ))).comp h1
  have e : swapMap l = (fun x => x + Pi.single l (1 : ℝ)) ∘ swapLin l := by
    funext x i
    by_cases h : i = l
    · subst h
      simp [swapMap, swapLin, sub_eq_neg_add]
    · simp [swapMap, swapLin, h]
  rwa [e]

private theorem weights_le {x : Fin 3 → ℝ} (hx : x ∈ inside) (j : Fin 4) : weights x j ≤ 1 := by
  rw [← weights_sum x]
  exact Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ j)

private theorem rootPow_le {t : ℝ} (ht : 1 / 4 ≤ t) : rootPow t ≤ 4 := by
  have h1 : (√t)⁻¹ ≤ 2 := by
    have h : (1 / 2 : ℝ) ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
    exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  have h2 : √((√t)⁻¹) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem rootWeight_le {x : Fin 3 → ℝ} (hx : x ∈ inside) :
    rootWeight x ≤ 4 * (cubeWeight x + ∑ l, cubeWeight (swapMap l x)) := by
  have hc : cubeWeight x = ∏ l : Fin 3, rootPow (weights x l.succ) := by
    have hmem : x ∈ Set.pi Set.univ fun _ : Fin 3 => Set.Ioc (0 : ℝ) 1 := by
      intro l _
      have h1 := hx l.succ
      have h2 := weights_le hx l.succ
      simp only [weights, Fin.cons_succ] at h1 h2
      exact ⟨h1, h2⟩
    exact Set.indicator_of_mem hmem _
  have hs (l : Fin 3) : cubeWeight (swapMap l x) =
      ∏ i : Fin 3, rootPow (if i = l then weights x 0 else weights x i.succ) := by
    have e (i : Fin 3) : swapMap l x i = if i = l then weights x 0 else weights x i.succ := by
      by_cases h : i = l
      · subst h; simp [swapMap, weights]
      · simp [swapMap, weights, h]
    rw [cubeWeight, Set.indicator_of_mem]
    · simp only [e]
    · intro i _
      rw [e]
      split_ifs
      · exact ⟨hx 0, weights_le hx 0⟩
      · exact ⟨hx i.succ, weights_le hx i.succ⟩
  have hbig : ∃ j, 1 / 4 ≤ weights x j := by
    by_contra! h
    have h1 := weights_sum x
    rw [Fin.sum_univ_four] at h1
    linarith [h 0, h 1, h 2, h 3]
  obtain ⟨j, hj⟩ := hbig
  have hj' := rootPow_le hj
  have hp (j : Fin 4) := rootPow_nonneg (weights x j)
  have h0 := cubeWeight_nonneg x
  have hl (l : Fin 3) := cubeWeight_nonneg (swapMap l x)
  rw [rootWeight_eq]
  refine Fin.cases (motive := fun j => 1 / 4 ≤ weights x j → rootPow (weights x j) ≤ 4 → _)
    (fun _ h => ?_) (fun l _ h => ?_) j hj hj'
  · rw [Fin.prod_univ_succ, ← hc]
    have := mul_le_mul_of_nonneg_right h h0
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hl l
    linarith
  · have h1 : ∏ j, rootPow (weights x j) =
        rootPow (weights x l.succ) * cubeWeight (swapMap l x) := by
      rw [hs, Fin.prod_univ_four, Fin.prod_univ_three]
      fin_cases l <;> simp <;> ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right h (hl l)
    have := Finset.single_le_sum (fun l _ => hl l) (Finset.mem_univ l)
    linarith

theorem measurable_weights (j : Fin 4) : Measurable fun x => weights x j := by
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [weights, Fin.cons_zero]
    fun_prop
  · simp only [weights, Fin.cons_succ]
    fun_prop

theorem measurableSet_inside : MeasurableSet inside := by
  simp only [inside, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_weights j)

theorem rootWeight_nonneg (x : Fin 3 → ℝ) : 0 ≤ rootWeight x := by
  rw [rootWeight_eq]
  exact Finset.prod_nonneg fun _ _ => rootPow_nonneg _

theorem integrableOn_rootWeight : IntegrableOn rootWeight inside := by
  have h1 : Integrable fun x => 4 * (cubeWeight x + ∑ l, cubeWeight (swapMap l x)) :=
    (integrable_cubeWeight.add (integrable_finsetSum _ fun l _ =>
      (measurePreserving_swapMap l).integrable_comp_of_integrable
        integrable_cubeWeight)).const_mul 4
  have hm (j : Fin 4) := measurable_weights j
  refine h1.integrableOn.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold rootWeight ringWeight lineWeight
    fun_prop
  · refine (ae_restrict_mem measurableSet_inside).mono fun x hx => ?_
    rw [Real.norm_of_nonneg (rootWeight_nonneg x)]
    exact rootWeight_le hx

/-- The boundary of the simplex has measure zero. -/
theorem simplex_ae_eq : simplex =ᵐ[volume] inside := by
  have h0 : volume {x : Fin 3 → ℝ | weights x 0 = 0} = 0 := by
    have e : {x : Fin 3 → ℝ | weights x 0 = 0} = swapMap 0 ⁻¹' {x | x 0 = 0} := by
      ext x
      simp [weights, swapMap]
    rw [e, (measurePreserving_swapMap 0).measure_preimage
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).nullMeasurableSet]
    exact Measure.pi_hyperplane _ 0 0
  have h (j : Fin 4) : volume {x : Fin 3 → ℝ | weights x j = 0} = 0 := by
    refine Fin.cases h0 (fun l => ?_) j
    simp only [weights, Fin.cons_succ]
    exact Measure.pi_hyperplane _ l 0
  refine Filter.EventuallyLE.antisymm ?_ (Filter.Eventually.of_forall inside_subset)
  have hall : ∀ᵐ x : Fin 3 → ℝ, ∀ j, weights x j ≠ 0 :=
    ae_all_iff.2 fun j => by simpa [ae_iff] using h j
  exact hall.mono fun x hx hs j => lt_of_le_of_ne (weights_nonneg hs j) (hx j).symm

/-! ### Integration over the simplex -/

theorem measurable_ringTerm (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) :
    Measurable fun x => ringTerm o k ν (weights x) := by
  have hw (j : Fin 4) : Measurable fun x => (weights x j : ℂ) :=
    measurable_ofReal.comp (measurable_weights j)
  have hmean (μ : Fin 4) : Measurable fun x => ringMean o k (weights x) μ := by
    simp only [ringMean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hD : Measurable fun x => ringDen o k (weights x) := by
    simp only [ringDen, sqC]
    fun_prop
  have hS (j a b : Fin 4) : Measurable fun x => lineNum o j x k a b := by
    simp only [lineNum, QED.TotalProof.Lbl.numE, QED.TotalProof.Lbl.slashE, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.sum_apply, Pi.sub_apply, smul_eq_mul]
    fun_prop
  have hword (H : Fin 4 → Spin) {M : Fin 4 → (Fin 3 → ℝ) → Spin}
      (hM : ∀ j a b, Measurable fun x => M j x a b) :
      Measurable fun x => ringWord H fun j => M j x := by
    simp only [ringWord, trace, diag, Matrix.mul_apply]
    fun_prop
  have h0 (H : Fin 4 → Spin) : Measurable fun x => ringWord H fun j => lineNum o j x k :=
    hword H hS
  have h2 (H : Fin 4 → Spin) : Measurable fun x => ringWord₂ H fun j => lineNum o j x k := by
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun μ _ => hword H (M := fun l x => Function.update
        (Function.update (fun j => lineNum o j x k) i (QED.TotalProof.Lbl.gammaE μ)) j
        (QED.TotalProof.Lbl.gammaE μ) l) fun l a b => ?_
    by_cases hj : l = j
    · subst hj; simp
    by_cases hi : l = i
    · subst hi; simp [hj]
    · simpa [hj, hi] using hS l a b
  simp only [ringTerm]
  exact (((h0 _).div (hD.pow_const 2)).add ((h2 _).div (hD.const_mul 2))).sub
    ((hD.clog.div_const 4).mul_const _)

private theorem integrable_diff {k k' : Fin 4 → Fin 4 → ℂ} (hk : Wide k) (hk' : Wide k')
    (σ : Equiv.Perm (Fin 3)) (ν : Fin 4 → Fin 4) : IntegrableOn (fun x =>
      ringTerm (order σ) k ν (weights x) - ringTerm (order σ) k' ν (weights x)) simplex := by
  obtain ⟨C, -, h⟩ := ringTerm_sub_le σ ν
  rw [integrableOn_congr_set_ae simplex_ae_eq]
  refine ((integrableOn_rootWeight.mul_const (√(relDist k k'))).const_mul C).mono'
    ((measurable_ringTerm _ _ _).sub (measurable_ringTerm _ _ _)).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_inside).mono fun x hx => h x hx k k' hk hk'

/-- The integrand of `box` is integrable, on the larger set of momenta. -/
theorem Wide.box_integrableOn {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (ν : Fin 4 → Fin 4) :
    IntegrableOn (fun x => ∑ σ : Equiv.Perm (Fin 3),
      (ringTerm (order σ) k ν (weights x) - ringTerm (order σ) 0 ν (weights x))) simplex :=
  integrable_finsetSum _ fun σ _ => integrable_diff h wide_zero σ ν

/-- **The integrand of `box` is integrable.** -/
theorem box_integrableOn {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (ν : Fin 4 → Fin 4) :
    IntegrableOn (fun x => ∑ σ : Equiv.Perm (Fin 3),
      (ringTerm (order σ) k ν (weights x) - ringTerm (order σ) 0 ν (weights x))) simplex :=
  h.wide.box_integrableOn ν

/-- The difference of two values of `box` as one integral. -/
theorem box_sub_eq {k k' : Fin 4 → Fin 4 → ℂ} (hk : Wide k) (hk' : Wide k')
    (ν : Fin 4 → Fin 4) : box k ν - box k' ν = ∫ x in simplex, ∑ σ : Equiv.Perm (Fin 3),
      (ringTerm (order σ) k ν (weights x) - ringTerm (order σ) k' ν (weights x)) := by
  rw [box, box, ← integral_sub (hk.box_integrableOn ν) (hk'.box_integrableOn ν)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- Integrals over the simplex of sums over the orders. -/
private theorem norm_integral_le {F : Equiv.Perm (Fin 3) → (Fin 3 → ℝ) → ℂ}
    {C : Equiv.Perm (Fin 3) → ℝ} {B : ℝ}
    (h : ∀ σ, ∀ x ∈ inside, ‖F σ x‖ ≤ C σ * (rootWeight x * B)) :
    ‖∫ x in simplex, ∑ σ, F σ x‖ ≤ (∑ σ, C σ) * (∫ x in inside, rootWeight x) * B := by
  rw [setIntegral_congr_set simplex_ae_eq]
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict inside)
    (f := fun x => ∑ σ, F σ x) ((integrableOn_rootWeight.mul_const B).const_mul (∑ σ, C σ))
    ((ae_restrict_mem measurableSet_inside).mono fun x hx =>
      (norm_sum_le_of_le _ fun σ _ => h σ x hx).trans_eq (Finset.sum_mul _ _ _).symm)
  rw [integral_const_mul, integral_mul_const, ← mul_assoc] at h1
  exact h1

/-- **The difference of two values of the light-by-light tensor.** -/
theorem box_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k k', Wide k → Wide k' → ∀ ν,
    ‖box k ν - box k' ν‖ ≤ C * √(relDist k k') := by
  choose C hC h using ringTerm_sub_le
  have hI : 0 ≤ ∫ x in inside, rootWeight x := integral_nonneg rootWeight_nonneg
  refine ⟨(∑ ν, ∑ σ, C σ ν) * ∫ x in inside, rootWeight x, mul_nonneg (Finset.sum_nonneg
    fun ν _ => Finset.sum_nonneg fun σ _ => hC σ ν) hI, fun k k' hk hk' ν => ?_⟩
  rw [box_sub_eq hk hk']
  refine (norm_integral_le fun σ x hx => h σ ν x hx k k' hk hk').trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hI) (Real.sqrt_nonneg _)
  exact Finset.single_le_sum (f := fun ν => ∑ σ, C σ ν)
    (fun ν _ => Finset.sum_nonneg fun σ _ => hC σ ν) (Finset.mem_univ ν)

/-! ### The imaginary parts of the energies -/

private theorem relDist_real {k : Fin 4 → Fin 4 → ℂ} (hk : Wide k) :
    relDist k (realPart k) ≤ 2 ^ 2 * (‖k - realPart k‖ / (1 + ‖k‖)) := by
  have him : ‖k - realPart k‖ ≤ 3 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j =>
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun μ => ?_
    have e : (k - realPart k) j μ = ((k j μ).im : ℂ) * I := by
      refine Complex.ext ?_ ?_ <;> simp [realPart]
    rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    refine Fin.cases (hk.2.2.1 j) (fun l => ?_) μ
    rw [hk.2.1 j l, abs_zero]
    norm_num
  have h1 : 1 + ‖k‖ ≤ 5 / 2 * (1 + ‖realPart k‖) := by
    have := norm_sub_norm_le k (realPart k)
    have := norm_nonneg (realPart k)
    linarith
  have h3 : ‖k - realPart k‖ / (1 + ‖realPart k‖) ≤
      5 / 2 * (‖k - realPart k‖ / (1 + ‖k‖)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (k - realPart k))]
  have h4 : 0 ≤ ‖k - realPart k‖ / (1 + ‖k‖) := by positivity
  unfold relDist
  linarith

/-- The effect of the imaginary parts of the energies, on the larger set of momenta. -/
theorem Wide.box_sub_real : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, Wide k → ∀ ν,
    ‖box k ν - box (InnerLight.realPart k) ν‖ ≤
      C * √(‖k - InnerLight.realPart k‖ / (1 + ‖k‖)) := by
  obtain ⟨C, hC, h⟩ := box_sub_le
  refine ⟨C * 2, by positivity, fun k hk ν => (h k _ hk hk.realPart ν).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (relDist_real hk)).trans_eq ?_) hC
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **The effect of the imaginary parts of the energies.** -/
theorem box_sub_real : ∃ C : ℝ, ∀ k, Tame k → ∀ ν,
    ‖box k ν - box (realPart k) ν‖ ≤ C * √(‖k - realPart k‖ / (1 + ‖k‖)) := by
  obtain ⟨C, -, h⟩ := Wide.box_sub_real
  exact ⟨C, fun k hk => h k hk.wide⟩

/-! ### The softness of one photon -/

/-- One photon momentum can be moved to another photon without making the momenta small. -/
private theorem exists_merge {k : Fin 4 → Fin 4 → ℂ} (hk : ∑ j, k j = 0) (j : Fin 4) :
    ∃ l, j ≠ l ∧ ‖k‖ ≤ 3 * ‖merge j l k‖ ∧ ‖k - merge j l k‖ ≤ ‖k j‖ := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.erase j) (fun i => ‖k i‖)
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; decide))
  have hmj : m ≠ j := (Finset.mem_erase.1 hm).1
  have hj : ‖k j‖ ≤ 3 * ‖k m‖ := by
    have e : k j = -∑ i ∈ Finset.univ.erase j, k i := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ j), hk]
    rw [e, norm_neg]
    refine (norm_sum_le_of_le _ hmax).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
    norm_num
  have hall : ‖k‖ ≤ 3 * ‖k m‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    by_cases hi : i = j
    · rw [hi]; exact hj
    · have := hmax i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      linarith [norm_nonneg (k m)]
  obtain ⟨l, hl⟩ : ∃ l, j ≠ l ∧ m ≠ l :=
    (by decide : ∀ j m : Fin 4, ∃ l, j ≠ l ∧ m ≠ l) j m
  refine ⟨l, hl.1, ?_, ?_⟩
  · have h1 := norm_le_pi_norm (merge j l k) m
    have e : merge j l k m = k m := by simp [merge, hmj, hl.2]
    rw [e] at h1
    linarith
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simp [merge]
    by_cases hil : i = l
    · subst hil; simp [merge, hi]
    · simp [merge, hi, hil]

private theorem relDist_merge {k k' : Fin 4 → Fin 4 → ℂ} {a : ℝ} (h1 : ‖k‖ ≤ 3 * ‖k'‖)
    (h2 : ‖k - k'‖ ≤ a) : relDist k k' ≤ 2 ^ 2 * (a / (1 + ‖k‖)) := by
  have ha := (norm_nonneg _).trans h2
  have h3 : ‖k - k'‖ / (1 + ‖k‖) ≤ a / (1 + ‖k‖) := by gcongr
  have h4 : ‖k - k'‖ / (1 + ‖k'‖) ≤ 3 * (a / (1 + ‖k‖)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + ‖k‖ ≤ 3 * (1 + ‖k'‖)) ha
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + ‖k‖)
    linarith
  unfold relDist
  linarith

/-- The softness of the light-by-light tensor in each photon, on the larger set of momenta. -/
theorem Wide.box_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, Wide k → ∀ ν j, ‖box k ν‖ ≤ C * √(‖k j‖ / (1 + ‖k‖)) := by
  obtain ⟨C, hC, h⟩ := box_sub_le
  refine ⟨C * 2, by positivity, fun k hk ν j => ?_⟩
  obtain ⟨l, hjl, h1, h2⟩ := exists_merge hk.1 j
  have h3 := h k _ hk (hk.merge hjl) ν
  rw [(hk.merge hjl).box_soft ν (merge_self j l k), sub_zero] at h3
  refine h3.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (relDist_merge h1 h2)).trans_eq ?_) hC
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **The softness of the light-by-light tensor in each photon.** -/
theorem box_bound : ∃ C : ℝ, ∀ k, Tame k → ∀ ν j, ‖box k ν‖ ≤ C * √(‖k j‖ / (1 + ‖k‖)) := by
  obtain ⟨C, -, h⟩ := Wide.box_bound
  exact ⟨C, fun k hk => h k hk.wide⟩

/-! ### A common factor of the momenta -/

private theorem merge_smul (j l : Fin 4) (k : Fin 4 → Fin 4 → ℂ) (c : ℂ) :
    merge j l (c • k) = c • merge j l k := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [merge]
  by_cases hil : i = l
  · subst hil; simp [merge, hi]
  · simp [merge, hi, hil]

private theorem ratio_mono {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    s * a / (1 + s * b) ≤ t * a / (1 + t * b) := by
  have ht := hs.trans hst
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hst ha]

private theorem norm_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : ℝ}
    (hτ : 0 ≤ τ) (v : E) : ‖(τ : ℂ) • v‖ = τ * ‖v‖ := by
  rw [norm_smul, norm_real, Real.norm_of_nonneg hτ]

/-- The change under a common factor of the momenta, for the difference of two momenta. The factor
changes at most by `2`, and `q` bounds the relative distances on the way. -/
theorem box_pair : ∃ C : ℝ, 0 ≤ C ∧ ∀ k k', Wide k → Wide k' → ∀ ν, ∀ s t q : ℝ, 0 < t →
    t / 2 ≤ s → s ≤ t → t ≤ 1 → 0 ≤ q →
    (∀ τ ∈ Set.Icc s t, √(relDist ((τ : ℂ) • k) ((τ : ℂ) • k')) ≤ q) →
      ‖(box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν) -
        (box ((t : ℂ) • k') ν - box ((s : ℂ) • k') ν)‖ ≤
        C * ((t ^ 2 - s ^ 2) / t ^ 2) * q := by
  choose B hB hslope using slopeTerm_sub_le
  have hI : 0 ≤ ∫ x in inside, rootWeight x := integral_nonneg rootWeight_nonneg
  set K := (∑ ν, ∑ σ, B σ ν) * ∫ x in inside, rootWeight x with hK
  have hK0 : 0 ≤ K := mul_nonneg (Finset.sum_nonneg
    fun ν _ => Finset.sum_nonneg fun σ _ => hB σ ν) hI
  refine ⟨2 * K, by positivity, fun k k' hk hk' ν s t q ht0 hcase hst ht hq0 hq => ?_⟩
  have hs : 0 < s := (half_pos ht0).trans_le hcase
  have hsk := hk.smul hs.le (hst.trans ht)
  have htk := hk.smul ht0.le ht
  have hsk' := hk'.smul hs.le (hst.trans ht)
  have htk' := hk'.smul ht0.le ht
  set r := (t ^ 2 - s ^ 2) / t ^ 2 with hr
  have e : (box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν) -
      (box ((t : ℂ) • k') ν - box ((s : ℂ) • k') ν) =
      ∫ x in simplex, ∑ σ : Equiv.Perm (Fin 3),
        ((ringTerm (order σ) ((t : ℂ) • k) ν (weights x) -
          ringTerm (order σ) ((t : ℂ) • k') ν (weights x)) -
        (ringTerm (order σ) ((s : ℂ) • k) ν (weights x) -
          ringTerm (order σ) ((s : ℂ) • k') ν (weights x))) := by
    rw [sub_sub_sub_comm, box_sub_eq htk htk' ν, box_sub_eq hsk hsk' ν, ← integral_sub
      (integrable_finsetSum _ fun σ _ => integrable_diff htk htk' σ ν)
      (integrable_finsetSum _ fun σ _ => integrable_diff hsk hsk' σ ν)]
    simp only [← Finset.sum_sub_distrib]
  have hpoint (σ : Equiv.Perm (Fin 3)) (x) (hx : x ∈ inside) :
      ‖(ringTerm (order σ) ((t : ℂ) • k) ν (weights x) -
          ringTerm (order σ) ((t : ℂ) • k') ν (weights x)) -
        (ringTerm (order σ) ((s : ℂ) • k) ν (weights x) -
          ringTerm (order σ) ((s : ℂ) • k') ν (weights x))‖ ≤
      B σ ν * (rootWeight x * (2 * r * q)) := by
    have hBx : 0 ≤ B σ ν * rootWeight x := mul_nonneg (hB σ ν) (rootWeight_nonneg x)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ : ℝ => ringTerm (order σ) ((τ : ℂ) • k) ν (weights x) -
        ringTerm (order σ) ((τ : ℂ) • k') ν (weights x))
      (f' := fun τ : ℝ => (τ : ℂ)⁻¹ * slopeTerm (order σ) ((τ : ℂ) • k) ν (weights x) -
        (τ : ℂ)⁻¹ * slopeTerm (order σ) ((τ : ℂ) • k') ν (weights x))
      (s := Set.Icc s t) (C := 2 / t * (B σ ν * rootWeight x * q))
      (fun τ hτ => ?_) (fun τ hτ => ?_) (convex_Icc s t) (Set.left_mem_Icc.2 hst)
      (Set.right_mem_Icc.2 hst)
    · refine hmv.trans ?_
      rw [Real.norm_of_nonneg (sub_nonneg.2 hst)]
      have h1 : (t - s) / t ≤ r := by
        rw [hr, div_le_div_iff₀ ht0 (by positivity)]
        have : 0 ≤ (t - s) * s * t := by have := sub_nonneg.2 hst; positivity
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hBx hq0)
      have e : 2 / t * (B σ ν * rootWeight x * q) * (t - s) =
          2 * (B σ ν * rootWeight x * q * ((t - s) / t)) := by ring
      rw [e]
      linarith
    · have h0 := hs.trans_le hτ.1
      have h1 := hτ.2.trans ht
      have hin := inside_subset hx
      exact ((hasDerivAt_ringTerm _ k ν _ h0.ne'
        ((hk.smul h0.le h1).ringDen_pos σ hin)).sub
        (hasDerivAt_ringTerm _ k' ν _ h0.ne'
        ((hk'.smul h0.le h1).ringDen_pos σ hin))).hasDerivWithinAt
    · have h0 := hs.trans_le hτ.1
      have h1 := hτ.2.trans ht
      rw [← mul_sub, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg h0.le]
      have h2 := hslope σ ν x hx _ _ (hk.smul h0.le h1) (hk'.smul h0.le h1)
      have h5 : τ⁻¹ ≤ 2 / t := by
        rw [inv_le_comm₀ h0 (by positivity), inv_div]
        exact hcase.trans hτ.1
      rw [← mul_assoc] at h2
      have h6 := h2.trans (mul_le_mul_of_nonneg_left (hq τ hτ) hBx)
      exact mul_le_mul h5 h6 (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_integral_le (C := fun σ => B σ ν) hpoint).trans ?_
  have hr0 : 0 ≤ r := by
    rw [hr]
    have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.le hst 2
    exact div_nonneg (sub_nonneg.2 this) (by positivity)
  have h1 : (∑ σ, B σ ν) * (∫ x in inside, rootWeight x) ≤ K :=
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun ν => ∑ σ, B σ ν)
      (fun ν _ => Finset.sum_nonneg fun σ _ => hB σ ν) (Finset.mem_univ ν)) hI
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * r * q)
  linarith

private theorem half_le_ratio {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t / 2) :
    1 / 2 ≤ (t ^ 2 - s ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The change of the light-by-light tensor when all momenta are scaled, on the larger set of
momenta. The smaller factor may be zero. -/
theorem Wide.box_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, Wide k → ∀ ν j, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t → t ≤ 1 →
      ‖box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν‖ ≤
        C * ((t ^ 2 - s ^ 2) / t ^ 2) * √(t * ‖k j‖ / (1 + t * ‖k‖)) := by
  obtain ⟨A, hA, hbound⟩ := Wide.box_bound
  obtain ⟨K, hK0, hpair⟩ := box_pair
  refine ⟨4 * A + 2 * K, by positivity, fun k hk ν j s t hs hst ht0 ht => ?_⟩
  have hsk := hk.smul hs (hst.trans ht)
  have htk := hk.smul ht0.le ht
  set q := √(t * ‖k j‖ / (1 + t * ‖k‖)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hmono {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ t) :
      √(τ * ‖k j‖ / (1 + τ * ‖k‖)) ≤ q :=
    Real.sqrt_le_sqrt (ratio_mono (norm_nonneg _) (norm_nonneg _) h0 h1)
  have hr0 : 0 ≤ (t ^ 2 - s ^ 2) / t ^ 2 :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs hst 2)) (by positivity)
  rcases le_total s (t / 2) with hcase | hcase
  · have h1 := hbound _ htk ν j
    have h2 := hbound _ hsk ν j
    rw [Pi.smul_apply, norm_scale ht0.le, norm_scale ht0.le] at h1
    rw [Pi.smul_apply, norm_scale hs, norm_scale hs] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hmono hs hst) hA)
    refine (norm_sub_le _ _).trans ((add_le_add h1 h3).trans ?_)
    have h4 : 0 ≤ A * q := mul_nonneg hA hq0
    have h5 : 0 ≤ K * ((t ^ 2 - s ^ 2) / t ^ 2) * q := by positivity
    have h6 := mul_le_mul_of_nonneg_left (half_le_ratio hs ht0 hcase) h4
    rw [← hq]
    linarith
  · obtain ⟨l, hjl, m1, m2⟩ := exists_merge hk.1 j
    set k' := InnerLight.merge j l k with hk'
    have hw' : Wide k' := hk.merge hjl
    have z1 : box ((s : ℂ) • k') ν = 0 :=
      (hw'.smul hs (hst.trans ht)).box_soft ν (j := j) (by simp [hk', merge_self])
    have z2 : box ((t : ℂ) • k') ν = 0 :=
      (hw'.smul ht0.le ht).box_soft ν (j := j) (by simp [hk', merge_self])
    have h := hpair k k' hk hw' ν s t (2 * q) ht0 hcase hst ht (by positivity) fun τ hτ => by
      have h0 := hs.trans hτ.1
      have h3 := relDist_merge (k := (τ : ℂ) • k) (k' := (τ : ℂ) • k') (a := τ * ‖k j‖)
        (by rw [norm_scale h0, norm_scale h0]; nlinarith)
        (by rw [← smul_sub, norm_scale h0]; exact mul_le_mul_of_nonneg_left m2 h0)
      rw [norm_scale h0] at h3
      refine (Real.sqrt_le_sqrt h3).trans ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hmono h0 hτ.2) (by norm_num)
    rw [z1, z2, sub_zero, sub_zero] at h
    refine h.trans ?_
    have h3 : 0 ≤ A * ((t ^ 2 - s ^ 2) / t ^ 2) * q := by positivity
    linarith

/-- The change of the tensor when all momenta are scaled, and the effect of the imaginary parts of
the energies on it. The smaller factor may be zero. -/
theorem Wide.box_mass_real :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, Wide k → ∀ ν, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t → t ≤ 1 →
      ‖(box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν) -
        (box ((t : ℂ) • InnerLight.realPart k) ν - box ((s : ℂ) • InnerLight.realPart k) ν)‖ ≤
        C * ((t ^ 2 - s ^ 2) / t ^ 2) *
          √(t * ‖k - InnerLight.realPart k‖ / (1 + t * ‖k‖)) := by
  obtain ⟨A, hA, hreal⟩ := Wide.box_sub_real
  obtain ⟨K, hK0, hpair⟩ := box_pair
  refine ⟨4 * A + 2 * K, by positivity, fun k hk ν s t hs hst ht0 ht => ?_⟩
  have hsm (τ : ℝ) : InnerLight.realPart ((τ : ℂ) • k) = (τ : ℂ) • InnerLight.realPart k := by
    funext i μ
    simp [InnerLight.realPart]
  set q := √(t * ‖k - InnerLight.realPart k‖ / (1 + t * ‖k‖)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hmono {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ t) :
      √(τ * ‖k - InnerLight.realPart k‖ / (1 + τ * ‖k‖)) ≤ q :=
    Real.sqrt_le_sqrt (ratio_mono (norm_nonneg _) (norm_nonneg _) h0 h1)
  have hr0 : 0 ≤ (t ^ 2 - s ^ 2) / t ^ 2 :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs hst 2)) (by positivity)
  rcases le_total s (t / 2) with hcase | hcase
  · have key {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ t) : ‖box ((τ : ℂ) • k) ν -
        box ((τ : ℂ) • InnerLight.realPart k) ν‖ ≤ A * q := by
      have h := hreal _ (hk.smul h0 (h1.trans ht)) ν
      rw [hsm, ← smul_sub, norm_scale h0, norm_scale h0] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hmono h0 h1) hA)
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (key ht0.le le_rfl) (key hs hst)).trans ?_)
    have h4 : 0 ≤ A * q := mul_nonneg hA hq0
    have h5 : 0 ≤ K * ((t ^ 2 - s ^ 2) / t ^ 2) * q := by positivity
    have h6 := mul_le_mul_of_nonneg_left (half_le_ratio hs ht0 hcase) h4
    linarith
  · refine (hpair k _ hk hk.realPart ν s t (2 * q) ht0 hcase hst ht (by positivity)
      fun τ hτ => ?_).trans ?_
    · have h0 := hs.trans hτ.1
      have h3 := relDist_real (hk.smul h0 (hτ.2.trans ht))
      rw [hsm, ← smul_sub, norm_scale h0, norm_scale h0] at h3
      refine (Real.sqrt_le_sqrt h3).trans ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hmono h0 hτ.2) (by norm_num)
    · have h3 : 0 ≤ A * ((t ^ 2 - s ^ 2) / t ^ 2) * q := by positivity
      linarith

/-- **The change of the light-by-light tensor when all momenta are scaled**, or when the mass of
the loop is changed. -/
theorem box_mass : ∃ C : ℝ, ∀ k, Tame k → ∀ ν j, ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ 1 →
    ‖box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν‖ ≤
      C * ((t ^ 2 - s ^ 2) / t ^ 2) * √(t * ‖k j‖ / (1 + t * ‖k‖)) := by
  obtain ⟨C, -, h⟩ := Wide.box_mass
  exact ⟨C, fun k hk ν j s t hs hst => h k hk.wide ν j s t hs.le hst (hs.trans_le hst)⟩

end QED.FourLoop.InnerLight

end
