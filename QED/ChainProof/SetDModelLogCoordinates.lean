/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftIterate
import QED.ChainProof.SetDModelLogIBP
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The logarithmic change of variables for Schwinger densities -/

public section

open MeasureTheory Set Matrix Complex
open scoped ContDiff
open QED.DimReg (posOrthant mem_posOrthant)

namespace QED.ChainProof.SetDModel

/-- Coordinatewise exponentiation identifies the full real coordinate space with the orthant. -/
@[expose] noncomputable def sdModelExpCoordinates {N : ℕ} (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i => Real.exp (u i)

private noncomputable def expDerivative {N : ℕ} (u : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => Real.exp (u i) • ContinuousLinearMap.proj i

private theorem hasFDerivAt_expCoordinates {N : ℕ} (u : Fin N → ℝ) :
    HasFDerivAt sdModelExpCoordinates (expDerivative u) u := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  exact (Real.hasDerivAt_exp (u i)).comp_hasFDerivAt u
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt

private theorem abs_det_expDerivative {N : ℕ} (u : Fin N → ℝ) :
    |(expDerivative u).det| = ∏ i, Real.exp (u i) := by
  have he : LinearMap.toMatrix' (expDerivative u : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) =
      diagonal (sdModelExpCoordinates u) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    by_cases h : i = j
    · subst j
      simp [expDerivative, sdModelExpCoordinates]
    · simp [expDerivative, h]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', he, det_diagonal]
  change |∏ i, Real.exp (u i)| = _
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos (u i)).le)]

private theorem image_expCoordinates {N : ℕ} :
    sdModelExpCoordinates '' (univ : Set (Fin N → ℝ)) = posOrthant N := by
  ext x
  constructor
  · rintro ⟨u, -, rfl⟩
    exact mem_posOrthant.mpr fun i => Real.exp_pos _
  · intro hx
    refine ⟨fun i => Real.log (x i), mem_univ _, ?_⟩
    funext i
    exact Real.exp_log (mem_posOrthant.mp hx i)

private theorem injective_expCoordinates {N : ℕ} :
    Function.Injective (sdModelExpCoordinates : (Fin N → ℝ) → Fin N → ℝ) := by
  intro u v h
  funext i
  exact Real.exp_injective (congrFun h i)

/-- A Schwinger density after multiplying by the coordinatewise exponential Jacobian. -/
@[expose] noncomputable def sdModelLogDensity {N : ℕ} (a : Fin N → ℕ)
    (G : (Fin N → ℝ) → ℂ) (u : Fin N → ℝ) : ℂ :=
  (∏ i, (Real.exp (u i) : ℂ) ^ a i / ((a i - 1).factorial : ℂ)) *
    G (sdModelExpCoordinates u)

private theorem logDensity_eq {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (G : (Fin N → ℝ) → ℂ) (u : Fin N → ℝ) :
    sdModelLogDensity a G u =
      |(expDerivative u).det| • (sdModelWeight a (sdModelExpCoordinates u) *
        G (sdModelExpCoordinates u)) := by
  simp only [sdModelLogDensity, sdModelWeight, abs_det_expDerivative,
    Complex.real_smul, ofReal_prod, sdModelExpCoordinates, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : (Real.exp (u i) : ℂ) ^ a i =
      (Real.exp (u i) : ℂ) ^ (a i - 1) * (Real.exp (u i) : ℂ) := by
    conv_lhs => rw [← show a i - 1 + 1 = a i by have := ha i; omega, pow_succ]
  rw [hp]
  ring

/-- Logarithmic coordinates preserve absolute integrability of the weighted density. -/
theorem sdModel_integrableOn_logDensity_iff {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (G : (Fin N → ℝ) → ℂ) :
    IntegrableOn (fun z => sdModelWeight a z * G z) (posOrthant N) ↔
      Integrable (sdModelLogDensity a G) := by
  rw [← image_expCoordinates,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun u _ => (hasFDerivAt_expCoordinates u).hasFDerivWithinAt)
      injective_expCoordinates.injOn, integrableOn_univ]
  rw [funext (logDensity_eq a ha G)]

/-- Logarithmic coordinates preserve the weighted integral. -/
theorem sdModel_integral_logDensity {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (G : (Fin N → ℝ) → ℂ) :
    (∫ z in posOrthant N, sdModelWeight a z * G z) = ∫ u, sdModelLogDensity a G u := by
  rw [← image_expCoordinates,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun u _ => (hasFDerivAt_expCoordinates u).hasFDerivWithinAt)
      injective_expCoordinates.injOn, setIntegral_univ]
  simp only [logDensity_eq a ha G]

private theorem expCoordinates_mem {N : ℕ} (u : Fin N → ℝ) :
    sdModelExpCoordinates u ∈ posOrthant N :=
  mem_posOrthant.mpr fun _ => Real.exp_pos _

private theorem isOpen_modelOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  have he : posOrthant N = ⋂ i : Fin N, (fun x : Fin N → ℝ => x i) ⁻¹' Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iInter, mem_preimage, mem_Ioi, mem_posOrthant]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

private theorem hasDerivAt_update_coordinate {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  have he (t : ℝ) : Function.update x i t = (t - x i) • Pi.single i (1 : ℝ) + x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  simpa only [he, id_eq, one_smul] using
    (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ))).add_const x

private theorem hasDerivAt_coordinate {N : ℕ} (i : Fin N) {G : (Fin N → ℝ) → ℂ}
    {x : Fin N → ℝ} (hG : DifferentiableAt ℝ G x) :
    HasDerivAt (fun t => G (Function.update x i t)) (fderiv ℝ G x (Pi.single i 1)) (x i) := by
  have h := hG.hasFDerivAt.comp_hasDerivAt_of_eq (x i) (hasDerivAt_update_coordinate x i)
    (Function.update_eq_self i x).symm
  exact h

theorem sdModel_contDiffOn_negativePartial {N : ℕ} (i : Fin N)
    {G : (Fin N → ℝ) → ℂ} (hG : ContDiffOn ℝ ∞ G (posOrthant N)) :
    ContDiffOn ℝ ∞ (sdModelNegativePartial i G) (posOrthant N) := by
  obtain ⟨hd, hfd⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_modelOrthant N)).mp hG
  refine (hfd.clm_apply (contDiffOn_const (c := Pi.single i 1))).neg.congr fun x hx => ?_
  have hh := (hd x hx).differentiableAt ((isOpen_modelOrthant N).mem_nhds hx)
  rw [sdModelNegativePartial, (hasDerivAt_coordinate i hh).deriv]

private theorem contDiff_logDensity {N : ℕ} (a : Fin N → ℕ)
    {G : (Fin N → ℝ) → ℂ} (hG : ContDiffOn ℝ ∞ G (posOrthant N)) :
    ContDiff ℝ ∞ (sdModelLogDensity a G) := by
  have hx : ContDiff ℝ ∞ (sdModelExpCoordinates : (Fin N → ℝ) → Fin N → ℝ) :=
    contDiff_pi.mpr fun i => Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin N => ℝ) i)
  refine ContDiff.mul ?_ (hG.comp_contDiff hx expCoordinates_mem)
  refine contDiff_prod fun i _ => ?_
  exact ((Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin N => ℝ) i))).pow _).div_const _

private noncomputable def logBaseWeight {N : ℕ} (a : Fin N → ℕ) (u : Fin N → ℝ) : ℂ :=
  ∏ i, (Real.exp (u i) : ℂ) ^ a i / ((a i - 1).factorial : ℂ)

private theorem logBaseWeight_raise {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (hi : 0 < a i) (u : Fin N → ℝ) :
    logBaseWeight (Function.update a i (a i + 1)) u =
      ((a i : ℂ)⁻¹ * (Real.exp (u i) : ℂ)) * logBaseWeight a u := by
  unfold logBaseWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (s := Finset.univ) (f := fun j =>
      (Real.exp (u j) : ℂ) ^ a j / ((a j - 1).factorial : ℂ)) (Finset.mem_univ i)]
  have he :
      (∏ j ∈ Finset.univ.erase i, (Real.exp (u j) : ℂ) ^ Function.update a i (a i + 1) j /
        ((Function.update a i (a i + 1) j - 1).factorial : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (Real.exp (u j) : ℂ) ^ a j / ((a j - 1).factorial : ℂ) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self, Nat.add_sub_cancel, pow_succ]
  have hf : (a i).factorial = a i * (a i - 1).factorial := by
    have h : a i - 1 + 1 = a i := by omega
    conv_lhs => rw [← h, Nat.factorial_succ]
    rw [h]
  rw [hf, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  ring

private theorem hasDerivAt_logBaseWeight {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (hi : 0 < a i) (u : Fin N → ℝ) :
    HasDerivAt (fun t => logBaseWeight a (Function.update u i t))
      ((a i : ℂ) * logBaseWeight a u) (u i) := by
  let c := ∏ j ∈ Finset.univ.erase i, (Real.exp (u j) : ℂ) ^ a j /
    ((a j - 1).factorial : ℂ)
  have he (t : ℝ) : logBaseWeight a (Function.update u i t) =
      (Real.exp t : ℂ) ^ a i / ((a i - 1).factorial : ℂ) * c := by
    unfold logBaseWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [he]
  have h := (((Real.hasDerivAt_exp (u i)).ofReal_comp.pow (a i)).div_const
    ((a i - 1).factorial : ℂ)).mul_const c
  have hval : logBaseWeight a u = (Real.exp (u i) : ℂ) ^ a i /
      ((a i - 1).factorial : ℂ) * c := by
    simpa only [Function.update_eq_self] using he (u i)
  rw [hval]
  have hp : (Real.exp (u i) : ℂ) ^ (a i - 1) * (Real.exp (u i) : ℂ) =
      (Real.exp (u i) : ℂ) ^ a i := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  convert h using 1
  rw [mul_assoc, hp]
  ring

private theorem expCoordinates_update {N : ℕ} (u : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    sdModelExpCoordinates (Function.update u i t) =
      Function.update (sdModelExpCoordinates u) i (Real.exp t) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [sdModelExpCoordinates, Function.update_self]
  · simp only [sdModelExpCoordinates, Function.update_of_ne hj]

private theorem fderiv_logDensity_axis {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (ha : ∀ j, 0 < a j) {G : (Fin N → ℝ) → ℂ} (hG : ContDiffOn ℝ ∞ G (posOrthant N))
    (u : Fin N → ℝ) :
    fderiv ℝ (sdModelLogDensity a G) u (Pi.single i 1) =
      (a i : ℂ) * sdModelLogDensity a G u +
        ((Real.exp (u i) : ℂ) * logBaseWeight a u) *
          deriv (fun t => G (Function.update (sdModelExpCoordinates u) i t)) (Real.exp (u i)) := by
  let x := sdModelExpCoordinates u
  have hdx : DifferentiableAt ℝ G x :=
    (hG.differentiableOn (by simp) x (expCoordinates_mem u)).differentiableAt
      ((isOpen_modelOrthant N).mem_nhds (expCoordinates_mem u))
  have hs : DifferentiableAt ℝ (fun t => G (Function.update x i t)) (Real.exp (u i)) :=
    (hasDerivAt_coordinate i hdx).differentiableAt
  have hh := hs.hasDerivAt.scomp (u i) (Real.hasDerivAt_exp (u i))
  have hprod := (hasDerivAt_logBaseWeight i a (ha i) u).mul hh
  have hfull := hasDerivAt_coordinate i ((contDiff_logDensity a hG).differentiable (by simp) u)
  have hfun : (fun t => sdModelLogDensity a G (Function.update u i t)) =
      fun t => logBaseWeight a (Function.update u i t) * G (Function.update x i (Real.exp t)) := by
    funext t
    rw [show sdModelLogDensity a G (Function.update u i t) =
      logBaseWeight a (Function.update u i t) * G (sdModelExpCoordinates (Function.update u i t))
      from rfl, expCoordinates_update]
  rw [hfun] at hfull
  rw [hfull.unique hprod]
  simp only [x, Function.comp_apply, Function.update_eq_self, Complex.real_smul]
  rw [show Function.update (sdModelExpCoordinates u) i (Real.exp (u i)) =
    sdModelExpCoordinates u from Function.update_eq_self i _]
  change ((a i : ℂ) * logBaseWeight a u) * G (sdModelExpCoordinates u) + _ =
    (a i : ℂ) * (logBaseWeight a u * G (sdModelExpCoordinates u)) + _
  ring


private theorem logStep_eq_raise {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (ha : ∀ j, 0 < a j) {G : (Fin N → ℝ) → ℂ} (hG : ContDiffOn ℝ ∞ G (posOrthant N)) :
    sdModelLogStep ((a i : ℝ)⁻¹, Pi.single i 1) (sdModelLogDensity a G) =
      sdModelLogDensity (Function.update a i (a i + 1)) (sdModelNegativePartial i G) := by
  funext u
  rw [sdModelLogStep]
  change sdModelLogDensity a G u - (((a i : ℝ)⁻¹ : ℝ) : ℂ) *
    fderiv ℝ (sdModelLogDensity a G) u (Pi.single i 1) = _
  rw [fderiv_logDensity_axis i a ha hG, ofReal_inv, ofReal_natCast]
  change _ = logBaseWeight (Function.update a i (a i + 1)) u *
    (sdModelNegativePartial i G) (sdModelExpCoordinates u)
  rw [logBaseWeight_raise i a (ha i), sdModelNegativePartial]
  change _ = _ * (-deriv (fun t => G
    (Function.update (sdModelExpCoordinates u) i t)) (Real.exp (u i)))
  have hn : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
  field_simp
  ring

private noncomputable def logSteps {N : ℕ} :
    (Fin N → ℕ) → List (Fin N) → List (ℝ × (Fin N → ℝ))
  | _, [] => []
  | a, i :: steps => ((a i : ℝ)⁻¹, Pi.single i 1) ::
      logSteps (Function.update a i (a i + 1)) steps

private theorem fold_logSteps_eq {N : ℕ} (steps : List (Fin N))
    (a : Fin N → ℕ) (ha : ∀ i, 0 < a i) {G : (Fin N → ℝ) → ℂ}
    (hG : ContDiffOn ℝ ∞ G (posOrthant N)) :
    (logSteps a steps).foldl (fun g s => sdModelLogStep s g) (sdModelLogDensity a G) =
      sdModelLogDensity (sdModelLiftPowers steps a) (sdModelLiftKernel steps G) := by
  induction steps generalizing a G with
  | nil =>
    have he : sdModelLiftPowers [] a = a := by
      funext i
      simp [sdModelLiftPowers]
    simp only [logSteps, List.foldl_nil, sdModelLiftKernel, he]
  | cons i steps ih =>
    let b := Function.update a i (a i + 1)
    have hb (j : Fin N) : 0 < b j := by
      by_cases hj : j = i
      · subst j
        simp [b]
      · simpa only [b, Function.update_of_ne hj] using ha j
    have he : sdModelLiftPowers (i :: steps) a = sdModelLiftPowers steps b := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [sdModelLiftPowers, b]
        omega
      · have hji : ¬ i = j := Ne.symm hj
        simp [sdModelLiftPowers, b, hj, hji]
    simp only [logSteps, List.foldl_cons, logStep_eq_raise i a ha hG, he, sdModelLiftKernel]
    exact ih b hb (sdModel_contDiffOn_negativePartial i hG)

/-- Lift any list of coordinate exponents using only absolute integrability of the endpoints.
The new exponents add the multiplicities of the listed negative partial derivatives. -/
theorem sdModel_integral_orthant_lift_endpoints {N : ℕ} (steps : List (Fin N))
    (a : Fin N → ℕ) (ha : ∀ i, 0 < a i) (G : (Fin N → ℝ) → ℂ)
    (hG : ContDiffOn ℝ ∞ G (posOrthant N))
    (hI : IntegrableOn (fun x => sdModelWeight a x * G x) (posOrthant N))
    (hEnd : IntegrableOn (fun x => sdModelWeight (sdModelLiftPowers steps a) x *
      sdModelLiftKernel steps G x) (posOrthant N)) :
    (∫ x in posOrthant N, sdModelWeight a x * G x) =
      ∫ x in posOrthant N, sdModelWeight (sdModelLiftPowers steps a) x *
        sdModelLiftKernel steps G x := by
  let b := sdModelLiftPowers steps a
  let F := sdModelLiftKernel steps G
  have hb (i : Fin N) : 0 < b i := (ha i).trans_le (Nat.le_add_right _ _)
  have he := fold_logSteps_eq steps a ha hG
  have h0 := (sdModel_integrableOn_logDensity_iff a ha G).mp hI
  have h1 := (sdModel_integrableOn_logDensity_iff b hb F).mp hEnd
  rw [sdModel_integral_logDensity a ha G, sdModel_integral_logDensity b hb F]
  have h := sdModel_integral_log_operators (logSteps a steps) (sdModelLogDensity a G)
    (contDiff_logDensity a hG) h0 (by rw [he]; exact h1)
  rw [he] at h
  exact h.symm

/-- The ordered derivatives for increasing `a` to `b`, with the largest coordinate first. -/
@[expose] def sdModelLiftStepsFor {N : ℕ} (a b : Fin N → ℕ) : List (Fin N) :=
  ((List.finRange N).flatMap fun i => List.replicate (b i - a i) i).reverse

private theorem liftPowers_for {N : ℕ} (a b : Fin N → ℕ) (hab : ∀ i, a i ≤ b i) :
    sdModelLiftPowers (sdModelLiftStepsFor a b) a = b := by
  funext i
  simp only [sdModelLiftPowers, sdModelLiftStepsFor, List.count_reverse, List.count_flatMap,
    Function.comp_def, List.count_replicate, beq_iff_eq, ← List.ofFn_eq_map, List.sum_ofFn,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hh := hab i
  omega

/-- Raise the exponent vector to a prescribed componentwise larger vector using only
absolute integrability of the original and final Schwinger densities. -/
theorem sdModel_integral_orthant_lift_to {N : ℕ} (a b : Fin N → ℕ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) (G : (Fin N → ℝ) → ℂ)
    (hG : ContDiffOn ℝ ∞ G (posOrthant N))
    (hI : IntegrableOn (fun x => sdModelWeight a x * G x) (posOrthant N))
    (hEnd : IntegrableOn (fun x => sdModelWeight b x *
      sdModelLiftKernel (sdModelLiftStepsFor a b) G x) (posOrthant N)) :
    (∫ x in posOrthant N, sdModelWeight a x * G x) =
      ∫ x in posOrthant N, sdModelWeight b x * sdModelLiftKernel (sdModelLiftStepsFor a b) G x := by
  have he := liftPowers_for a b hab
  have h := sdModel_integral_orthant_lift_endpoints (sdModelLiftStepsFor a b) a ha G hG hI
    (by rw [he]; exact hEnd)
  rwa [he] at h

private theorem foldr_replicate_negativePartial {N : ℕ} (i : Fin N)
    (n : ℕ) (G : (Fin N → ℝ) → ℂ) :
    (List.replicate n i).foldr sdModelNegativePartial G = (sdModelNegativePartial i)^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, Function.iterate_succ_apply', ih]

/-- The order chosen for vector lifting is the derivative order used in the merged density. -/
theorem sdModel_liftKernel_eq_schwingerDiff (a b : Fin 9 → ℕ) (G : (Fin 9 → ℝ) → ℂ) :
    sdModelLiftKernel (sdModelLiftStepsFor a b) G =
      sdModelSchwingerDiff (fun i => b i - a i) G := by
  rw [sdModelLiftKernel, sdModelLiftStepsFor, List.foldl_reverse, List.foldr_flatMap,
    sdModelSchwingerDiff]
  simp only [foldr_replicate_negativePartial]

end QED.ChainProof.SetDModel
