/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopJointSub

/-!
# The renormalized tensor of group IV(b) as one integral over both momenta

* `selfRen_eq`, `vertRen_eq`: the renormalized self-energy and vertex correction at the parameter
  `s` of the inner photon are the means of the subtracted integrands;
* `integral_subFive`: the loop with five sites is the integral of `subFive` over the
  momentum of the inner photon, next to the mass insertions;
* `integral_param`: the integral over the parameter gives the propagator of the inner photon;
* `renTensor_eq`: the renormalized tensor is one absolutely convergent integral over both momenta
  plus the number `massShift` times the one-loop tensor with a mass insertion.
-/

@[expose] public section

open MeasureTheory Set Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Joint

open QED.FourLoop.Ring

/-- The mass shift that is left, integrated over the photon parameter. -/
noncomputable def massShift : ℝ := ∫ s in Ioi (0 : ℝ), massRen s

/-! ### The subtracted corrections as means -/

section Mean

open scoped Matrix.Norms.Operator

private theorem tame_sub {F G : E4 → Mat} (hF : Tame F) (hG : Tame G) :
    Tame fun l => F l - G l := by
  obtain ⟨C, hC⟩ := hF.bound
  obtain ⟨D, hD⟩ := hG.bound
  exact ⟨fun i j => (hF.cont i j).sub (hG.cont i j), C + D, fun l =>
    (norm_sub_le _ _).trans (add_le_add (hC l) (hD l))⟩

private theorem tame_smul_sum {F : Fin 4 → E4 → Mat} (hF : ∀ μ, Tame (F μ)) (c : Fin 4 → ℂ) :
    Tame fun l => ∑ μ, c μ • F μ l := by
  choose C hC using fun μ => (hF μ).bound
  refine ⟨fun i j => ?_, ∑ μ, ‖c μ‖ * C μ, fun l => norm_sum_le_of_le _ fun μ _ => ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact continuous_finsetSum _ fun μ _ => ((hF μ).cont i j).const_smul (c μ)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC μ l) (norm_nonneg _)

private theorem tame_selfSub (p : E4) : Tame (selfSub p) := by
  have h7 (q : E4) : ‖propE q‖ ≤ 7 := (propE_le q).trans (by linarith [decay_le_one q])
  refine ⟨fun i j => ?_, ∑ _ν : Fin 4,
    1 * (7 * (4 * ‖p‖) * 7 * (4 * ‖p‖) * 7) * 1, fun l => norm_sum_le_of_le _ fun ν _ => ?_⟩
  · exact (continuous_selfSub.comp (f := fun l : E4 => (p, l)) (by fun_prop)).matrix_elem i j
  · exact norm_mul_le_of_le (norm_mul_le_of_le (gammaE_norm_le ν) (norm_mul_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (h7 l) (slashE_norm_le p)) (h7 l))
        (slashE_norm_le p)) (h7 _))) (gammaE_norm_le ν)

private theorem tame_vertSub (μ : Fin 4) (p q : E4) : Tame (vertSub (gammaE μ) p q) :=
  tame_sub (tame_vertE μ p q) (tame_vertE μ 0 0)

private theorem innerMean_smul_sum {F : Fin 4 → E4 → Mat} (hF : ∀ μ, Tame (F μ)) (c : Fin 4 → ℂ)
    {s : ℝ} (hs : 0 < s) :
    innerMean s (fun l => ∑ μ, c μ • F μ l) = ∑ μ, c μ • innerMean s (F μ) := by
  ext i j
  simp only [innerMean, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm _ (c _)]
  rw [integral_finsetSum _ fun μ _ => ((hF μ).integrable hs i j).const_mul (c μ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [integral_const_mul]
  ring

/-- **The renormalized vertex correction as a mean.** -/
theorem vertRen_eq {s : ℝ} (hs : 0 < s) (μ : Fin 4) (p q : E4) :
    vertRen s μ p q = innerMean s (vertSub (gammaE μ) p q) := by
  have h0 := vertRen_zero hs μ
  rw [vertRen] at h0
  have h1 := innerMean_sub (tame_vertE μ p q) (tame_vertE μ 0 0) hs
  change _ = innerMean s (vertSub (gammaE μ) p q) at h1
  rw [← h1, vertRen, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right h0]

/-- **The renormalized self-energy as a mean.** -/
theorem selfRen_eq {s : ℝ} (hs : 0 < s) (p : E4) : selfRen s p = innerMean s (selfSub p) := by
  set G : E4 → Mat := fun l => ∑ μ, (p μ : ℂ) • vertE (gammaE μ) 0 0 l with hG
  have t0 (μ : Fin 4) := tame_vertE μ 0 0
  have hz (μ : Fin 4) : innerMean s (vertE (gammaE μ) 0 0) = -((fieldLoop s : ℂ) • gammaE μ) := by
    have h0 := vertRen_zero hs μ
    rw [vertRen] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hm : innerMean s G = -((fieldLoop s : ℂ) • slashE (castE p)) := by
    rw [hG, innerMean_smul_sum t0 _ hs]
    simp only [hz, slashE, castE, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun μ _ => smul_comm _ _ _)
  have e (l : E4) : selfE p l - selfSub p l = selfE 0 l - G l := by
    have h1 : ∑ ν, gammaE ν * (propE l * slashE (castE p) * propE l) * gammaE ν = G l := by
      simp only [hG, vertE, slashE, castE, Finset.smul_sum, zero_add, Finset.mul_sum,
        Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_comm]
      simp only [Matrix.mul_assoc]
    rw [selfE_sub p l, h1]
    abel
  have h1 := innerMean_sub (tame_selfE p) (tame_selfSub p) hs
  have h2 := innerMean_sub (tame_selfE 0) (tame_smul_sum t0 fun μ => (p μ : ℂ)) hs
  simp only [e] at h1
  have h3 := h1.trans h2.symm
  rw [show (fun l => ∑ μ, (p μ : ℂ) • vertE (gammaE μ) 0 0 l) = G from rfl, hm] at h3
  have h4 := selfRen_zero hs
  have hs0 : slashE (castE 0) = 0 := by simp [slashE, castE]
  rw [selfRen, hs0, add_zero] at h4
  have h5 : innerMean s (selfE 0) = (fieldLoop s : ℂ) • 1 + (massLoop s : ℂ) • 1 := by
    rw [sub_sub, sub_eq_zero] at h4
    exact h4
  rw [h5] at h3
  rw [selfRen, sub_eq_iff_eq_add.1 h3, smul_add]
  abel

end Mean

/-! ### A loop as a function of one matrix -/

private theorem slot {f : Mat → ℂ} (X Y : Mat) (h : ∀ A, f A = trace (X * (A * Y))) :
    ∃ K, ∀ A, f A = trace (A * K) :=
  ⟨Y * X, fun A => by rw [h, trace_mul_comm, Matrix.mul_assoc]⟩

private theorem slot_line (N S : Fin 5 → Mat) (j : Fin 5) :
    ∃ K, ∀ A, five N (Function.update S j A) = trace (A * K) := by
  fin_cases j
  · refine slot (N 0) (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4)))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1) (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2) (N 3 * S 3 * (N 4 * S 4)) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3) (N 4 * S 4) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3 * S 3 * N 4) 1 fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]

private theorem slot_site (N S : Fin 5 → Mat) (j : Fin 5) :
    ∃ K, ∀ A, five (Function.update N j A) S = trace (A * K) := by
  fin_cases j
  · refine slot 1 (S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0) (S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4)))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1) (S 2 * (N 3 * S 3 * (N 4 * S 4))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2) (S 3 * (N 4 * S 4)) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3 * S 3) (S 4) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]

private theorem ne_next : ∀ j : Fin 5, j ≠ j + 1 := by decide

private theorem slot_pair (N S : Fin 5 → Mat) (j : Fin 5) :
    ∃ K, ∀ A, five (Function.update (Function.update N j A) (j + 1) 1) S = trace (A * K) := by
  obtain ⟨K, h⟩ := slot_site (Function.update N (j + 1) 1) S j
  refine ⟨K, fun A => ?_⟩
  rw [← h, Function.update_comm (ne_next j)]

/-- The inner photon around two sites as one matrix. -/
private theorem pair_move (N S : Fin 5 → Mat) (G X Y Z : Mat) (j : Fin 5) :
    five (Function.update (Function.update N j (G * X * N j)) (j + 1) (N (j + 1) * Z * G))
        (Function.update S j Y) =
      five (Function.update (Function.update N j (G * X * N j * Y * N (j + 1) * Z * G)) (j + 1) 1)
        (Function.update S j 1) := by
  fin_cases j
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · have h := trace_mul_comm (N 0 * Z * G)
      (S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (G * X * N 4 * Y)))))
    simpa [five_eq, Function.update, Matrix.mul_assoc] using h

private theorem pairFive_eq (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    pairFive (fun i => gammaE (m i)) P l j =
      five (Function.update (Function.update (fun i => gammaE (m i)) j
        (pairInt (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1)) l)) (j + 1) 1)
        (Function.update (props P) j 1) := by
  obtain ⟨K, h⟩ := slot_pair (fun i => gammaE (m i)) (Function.update (props P) j 1) j
  rw [h, pairInt, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← h]
  exact pair_move (fun i => gammaE (m i)) (props P) (gammaE ν) _ _ _ j

/-! ### The integral over the inner photon -/

private theorem mean_trace {s : ℝ} (hs : 0 < s) {A : E4 → Mat} (hA : Tame A) (K : Mat) :
    Integrable (fun l => (gaussE s l : ℂ) * trace (A l * K)) ∧
      ∫ l, (gaussE s l : ℂ) * trace (A l * K) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * trace (innerMean s A * K) := by
  have e (l : E4) : (gaussE s l : ℂ) * trace (A l * K) =
      ∑ i, ∑ j, (gaussE s l : ℂ) * A l i j * K j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have hi (i j : Fin 4) : Integrable fun l => (gaussE s l : ℂ) * A l i j * K j i :=
    (hA.integrable hs i j).mul_const _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [integral_mul_const, innerMean, Matrix.of_apply, mul_assoc _ _ (K j i), ← mul_assoc,
    mul_inv_cancel₀ hp, one_mul]

/-- **The integral over the momentum of the inner photon** at fixed momenta of the lines. -/
theorem integral_subFive {s : ℝ} (hs : 0 < s) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    radFive s m P = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (∫ l, (gaussE s l : ℂ) * subFive m P l) +
      (massRen s : ℂ) * massFive (fun i => gammaE (m i)) P := by
  set N : Fin 5 → Mat := fun i => gammaE (m i) with hN
  set c : ℂ := ((4 * Real.pi ^ 2 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h1 (j : Fin 5) : Integrable (fun l => (gaussE s l : ℂ) *
        five N (Function.update (props P) j (propE (P j) * selfSub (P j) l * propE (P j)))) ∧
      ∫ l, (gaussE s l : ℂ) *
        five N (Function.update (props P) j (propE (P j) * selfSub (P j) l * propE (P j))) =
          c * selfRad s m P j := by
    obtain ⟨K, h⟩ := slot_line N (props P) j
    have e (A : Mat) : five N (Function.update (props P) j (propE (P j) * A * propE (P j))) =
        trace (A * (propE (P j) * K * propE (P j))) := by
      rw [h, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hm := mean_trace hs (tame_selfSub (P j)) (propE (P j) * K * propE (P j))
    simp only [← e, ← selfRen_eq hs] at hm
    exact hm
  have h2 (j : Fin 5) : Integrable (fun l => (gaussE s l : ℂ) *
        five (Function.update N j (vertSub (gammaE (m j)) (P (j - 1)) (P j) l)) (props P)) ∧
      ∫ l, (gaussE s l : ℂ) *
        five (Function.update N j (vertSub (gammaE (m j)) (P (j - 1)) (P j) l)) (props P) =
          c * vertRad s m P j := by
    obtain ⟨K, h⟩ := slot_site N (props P) j
    have hm := mean_trace hs (tame_vertSub (m j) (P (j - 1)) (P j)) K
    simp only [← h, ← vertRen_eq hs] at hm
    exact hm
  have h3 (j : Fin 5) : Integrable (fun l => (gaussE s l : ℂ) * pairFive N P l j) ∧
      ∫ l, (gaussE s l : ℂ) * pairFive N P l j = c * pairRad s m P j := by
    obtain ⟨K, h⟩ := slot_pair N (Function.update (props P) j 1) j
    have hm := mean_trace hs (tame_pairInt (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1))) K
    simp only [← h] at hm
    simp only [hN, pairFive_eq]
    exact ⟨hm.1, hm.2⟩
  have h4 : ∫ l, (gaussE s l : ℂ) * subFive m P l =
      c * ∑ j, (selfRad s m P j + vertRad s m P j + pairRad s m P j) := by
    simp only [subFive, Finset.mul_sum, mul_add]
    rw [integral_finsetSum _ fun j _ => ((h1 j).1.fun_add (h2 j).1).fun_add (h3 j).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add ((h1 j).1.fun_add (h2 j).1) (h3 j).1, integral_add (h1 j).1 (h2 j).1,
      (h1 j).2, (h2 j).2, (h3 j).2]
  rw [h4, inv_mul_cancel_left₀ hc0, radFive]

/-- The subtracted loop next to a Gauss factor. -/
theorem integrable_gauss_subFive {s : ℝ} (hs : 0 < s) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    Integrable fun l => (gaussE s l : ℂ) * subFive m P l := by
  have h1 (j : Fin 5) := (mean_trace hs (tame_selfSub (P j))
    (propE (P j) * (slot_line (fun i => gammaE (m i)) (props P) j).choose * propE (P j))).1
  have h2 (j : Fin 5) := (mean_trace hs (tame_vertSub (m j) (P (j - 1)) (P j))
    (slot_site (fun i => gammaE (m i)) (props P) j).choose).1
  have h3 (j : Fin 5) := (mean_trace hs
    (tame_pairInt (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1)))
      (slot_pair (fun i => gammaE (m i)) (Function.update (props P) j 1) j).choose).1
  refine (integrable_finsetSum Finset.univ fun j _ => ((h1 j).add (h2 j)).add (h3 j)).congr
    (.of_forall fun l => ?_)
  simp only [subFive, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 := (slot_line (fun i => gammaE (m i)) (props P) j).choose_spec
    (propE (P j) * selfSub (P j) l * propE (P j))
  have e2 := (slot_site (fun i => gammaE (m i)) (props P) j).choose_spec
    (vertSub (gammaE (m j)) (P (j - 1)) (P j) l)
  have e3 := (slot_pair (fun i => gammaE (m i)) (Function.update (props P) j 1) j).choose_spec
    (pairInt (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1)) l)
  have e4 (A K : Mat) : trace (A * (propE (P j) * K * propE (P j))) =
      trace (propE (P j) * A * propE (P j) * K) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Pi.add_apply, Pi.add_apply, e1, e2, pairFive_eq, e3, mul_add, mul_add, e4]

/-! ### The integral over the parameter of the photon -/

/-- **The propagator of the inner photon as an integral over its parameter**, under an integral
over both momenta. -/
theorem integral_param {g : E4 × E4 → ℂ} (hg : Continuous g)
    (hi : Integrable fun x : E4 × E4 => (((sqE x.2)⁻¹ : ℝ) : ℂ) * g x) :
    (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable fun x => (gaussE s x.2 : ℂ) * g x) ∧
      IntegrableOn (fun s => ∫ x, (gaussE s x.2 : ℂ) * g x) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ∫ x, (gaussE s x.2 : ℂ) * g x =
        ∫ x, (((sqE x.2)⁻¹ : ℝ) : ℂ) * g x := by
  have hne : ∀ᵐ x : E4 × E4, 0 < sqE x.2 := by
    have h0 : ∀ᵐ l : E4, l ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with x hx
    have := norm_sq_le_sqE x.2
    exact (pow_pos (norm_pos_iff.2 hx) 2).trans_le this
  have hs {q : ℝ} (hq : 0 < q) : IntegrableOn (fun s : ℝ => Real.exp (-s * q)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-s * q) = q⁻¹ := by
    have e : (fun s : ℝ => Real.exp (-s * q)) = fun s => Real.exp (-q * s) := by
      funext s; congr 1; ring
    rw [e]
    refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.2 hq) 0, ?_⟩
    rw [integral_exp_mul_Ioi (neg_lt_zero.2 hq)]
    simp
  have hm : AEStronglyMeasurable (fun y : ℝ × E4 × E4 => (gaussE y.1 y.2.2 : ℂ) * g y.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    have h1 : Measurable fun y : ℝ × E4 × E4 => (gaussE y.1 y.2.2 : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_gaussE.comp
        (f := fun y : ℝ × E4 × E4 => (y.1, y.2.2)) (by fun_prop))
    exact (h1.mul (hg.measurable.comp measurable_snd)).aestronglyMeasurable
  have hj : Integrable (fun y : ℝ × E4 × E4 => (gaussE y.1 y.2.2 : ℂ) * g y.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff' hm).2 ⟨hne.mono fun x hx =>
      ((hs hx).1.ofReal (𝕜 := ℂ)).mul_const (g x), hi.norm.congr (hne.mono fun x hx => ?_)⟩
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussE_pos _ _).le]
    rw [integral_mul_const, Real.norm_of_nonneg (inv_nonneg.2 hx.le), ← (hs hx).2]
    rfl
  refine ⟨hj.prod_right_ae, hj.integral_prod_left, ?_⟩
  rw [integral_integral_swap hj]
  refine integral_congr_ae (hne.mono fun x hx => ?_)
  simp only
  rw [integral_mul_const, integral_complex_ofReal, ← (hs hx).2]
  rfl

/-! ### The tensor -/

/-- The integrand of both momenta converges absolutely. -/
theorem integrable_subRing (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable fun x : E4 × E4 =>
      ((room x * (sqE x.2)⁻¹ : ℝ) : ℂ) * subRing k₁ k₃ x.1 x.2 a u ρ := by
  simp only [subRing, Finset.mul_sum, mul_left_comm _ (wordCoeff _ _)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
    (integrable_subFive _ _).const_mul _

theorem continuous_subRing (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Continuous fun x : E4 × E4 => subRing k₁ k₃ x.1 x.2 a u ρ := by
  unfold subRing
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun t _ =>
    ((continuous_subFive _).comp (f := fun x : E4 × E4 =>
      ((fun j => x.1 + wordMom i t k₁ k₃ j : Fin 5 → E4), x.2)) (by fun_prop)).const_mul _

theorem one_le_room (x : E4 × E4) : 1 ≤ room x :=
  Real.one_le_rpow (by linarith [norm_nonneg x.1, norm_nonneg x.2]) (by norm_num)

/-- The convergence without the extra power. -/
theorem integrable_subRing_photon (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable fun x : E4 × E4 => (((sqE x.2)⁻¹ : ℝ) : ℂ) * subRing k₁ k₃ x.1 x.2 a u ρ := by
  have hs : Continuous sqE := by unfold sqE; fun_prop
  have hm : Measurable fun x : E4 × E4 => (((sqE x.2)⁻¹ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hs.measurable.comp measurable_snd).inv
  refine (integrable_subRing k₁ k₃ a u ρ).mono
    (hm.aestronglyMeasurable.mul (continuous_subRing k₁ k₃ a u ρ).aestronglyMeasurable)
      (.of_forall fun x => ?_)
  have h0 := inv_nonneg.2 (sqE_nonneg x.2)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) ?_) (norm_nonneg _)
  exact (one_le_room x).trans (Real.le_norm_self _)

/-- The mass shift is an absolutely convergent integral. -/
theorem integrableOn_massRen : IntegrableOn massRen (Ioi 0) := by
  obtain ⟨C, _, h⟩ := massRen_le
  exact (integrableOn_radWeight.const_mul C).mono' measurable_massRen
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => h s hs))

/-- **The renormalized two-loop tensor as one absolutely convergent integral over both loop
momenta**, plus a multiple of the one-loop tensor with a mass insertion. -/
theorem renTensor_eq (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    renTensor k₁ k₃ a u ρ = ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ *
        (∫ x : E4 × E4, (((sqE x.2)⁻¹ : ℝ) : ℂ) * subRing k₁ k₃ x.1 x.2 a u ρ) +
      (massShift : ℂ) * massTensor k₁ k₃ a u ρ := by
  obtain ⟨h1, h2, h3⟩ := integral_param (continuous_subRing k₁ k₃ a u ρ)
    (integrable_subRing_photon k₁ k₃ a u ρ)
  obtain ⟨K, _, hK⟩ := near_mass
  have hb : LoopBounds K fun m => massFive fun i => gammaE (m i) := ⟨measurable_massFive, hK⟩
  have hmass : Integrable fun L => massRing k₁ k₃ L a u ρ := by
    simp only [massRing_eq]
    exact hb.integrable_wordSum k₁ k₃ a u ρ
  -- the loop at a fixed parameter
  have hring {s : ℝ} (hs : 0 < s) (L : E4) : radRing s k₁ k₃ L a u ρ =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        (∫ l, (gaussE s l : ℂ) * subRing k₁ k₃ L l a u ρ) +
          (massRen s : ℂ) * massRing k₁ k₃ L a u ρ := by
    have hi (i : Fin 6) (t : Fin 4) : Integrable fun l => (gaussE s l : ℂ) *
        subFive (wordSite i t a u ρ) (fun j => L + wordMom i t k₁ k₃ j) l :=
      integrable_gauss_subFive hs _ _
    simp only [radRing, subRing, massRing_eq, integral_subFive hs, Finset.mul_sum,
      mul_left_comm _ (wordCoeff _ _)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => (hi i t).const_mul _]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun t _ => (hi i t).const_mul _, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul]
    ring
  have hrad : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), radTensor s k₁ k₃ a u ρ =
      ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ *
        (∫ x : E4 × E4, (gaussE s x.2 : ℂ) * subRing k₁ k₃ x.1 x.2 a u ρ) +
          (massRen s : ℂ) * massTensor k₁ k₃ a u ρ := by
    filter_upwards [h1, self_mem_ae_restrict measurableSet_Ioi] with s hs1 hs
    have hs1' : Integrable (fun x : E4 × E4 => (gaussE s x.2 : ℂ) * subRing k₁ k₃ x.1 x.2 a u ρ)
        (volume.prod volume) := hs1
    rw [radTensor_eq hs]
    simp only [hring hs]
    rw [integral_add (hs1'.integral_prod_left.const_mul _) (hmass.const_mul _),
      integral_const_mul, integral_const_mul, massTensor, Measure.volume_eq_prod,
      integral_prod _ hs1']
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  have hshift : Integrable (fun s => (massRen s : ℂ) * massTensor k₁ k₃ a u ρ)
      (volume.restrict (Ioi 0)) := (integrableOn_massRen.ofReal (𝕜 := ℂ)).mul_const _
  rw [renTensor, integral_congr_ae hrad, integral_add (h2.const_mul _) hshift,
    integral_const_mul, h3, integral_mul_const, integral_complex_ofReal, massShift]

end QED.FourLoop.LoopB.Joint

end
