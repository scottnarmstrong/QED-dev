/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerProj
public import QED.FourLoop.SetFour.InnerConj
public import QED.FourLoop.SetFour.InnerEpsTilt
public import QED.FourLoop.SetFour.InnerRingEps
public import QED.ChainProof.RegDecouple

/-!
# Group IV(d): the projection of the amplitude at the prescription zero

* `loopWeight`: the photons and the loops of several masses at the momenta `constPath κ a`;
* `seCovPauliValue_loop`: the projection of the integral, in units of the electron mass, in terms
  of `valueReg`;
* `limitVertex_unit`: `limitVertex` near rest, in units of the electron mass;
* `linkProj_limitVertex`: the projection of `limitVertex` is the Pauli-Villars combination of
  `valueReg`.
-/

public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)
open QED.ThreeLoopE.SetETrace (seCovPauliValue)
open QED.ChainProof.SetECtNumLink (axis linkProj seCovPauliValue_smul)
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.InnerLight

/-! ### The photons and the loops -/

/-- The photons and the loops of the masses `M i` with the coefficients `c i`. -/
@[expose] noncomputable def loopWeight {ι : Type*} [Fintype ι] (μ Λ : ℝ) (c : ι → ℂ) (M : ι → ℝ)
    (κ : Fin 3 → ℝ) (ν : Fin 4 → Fin 4) (a : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ j, photonReg μ Λ (sqC (photon (constPath κ a) j))) *
    ∑ i, c i * box ((((M i)⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) ν

variable {ι : Type*} [Fintype ι] {μ Λ : ℝ} {M : ι → ℝ} {κ : Fin 3 → ℝ}

theorem weight_loop (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hΛ : μ < Λ) (hM : ∀ i, 1 ≤ M i)
    (hκ : ∀ j, 0 < κ j ∧ κ j ≤ μ / 4) (c : ι → ℂ) : Weight (loopWeight μ Λ c M κ) := by
  have mp : Measurable fun a => photon (constPath κ a) :=
    measurable_photon.comp (measurable_constPath κ)
  refine ⟨fun ν => ?_, ?_⟩
  · refine Measurable.mul (Finset.measurable_fun_prod _ fun j _ => ?_)
      (Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _)
    · have h (ρ : Fin 4) : Measurable fun a => photon (constPath κ a) j ρ :=
        (measurable_pi_apply ρ).comp ((measurable_pi_apply j).comp mp)
      unfold photonReg sqC
      fun_prop
    · exact (measurable_box ν).comp (mp.const_smul (((M i)⁻¹ : ℝ) : ℂ))
  · obtain ⟨C₁, hC₁, H₁⟩ := photonReg_plain hμ hΛ.le
    obtain ⟨C₂, hC₂, H₂⟩ := box_photon_plain
    refine ⟨C₁ ^ 4 * ((∑ i, ‖c i‖) * C₂), mul_nonneg (by positivity)
      (mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) hC₂), fun ν a => ?_⟩
    have hA := adm_const hμ1 hκ a
    have q1 : ‖∏ j, photonReg μ Λ (sqC (photon (constPath κ a) j))‖ ≤
        C₁ ^ 4 * ∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => H₁ κ a hA j).trans_eq ?_
      rw [Finset.prod_mul_distrib]
      simp
    have q2 : ‖∑ i, c i * box ((((M i)⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) ν‖ ≤
        (∑ i, ‖c i‖) * (C₂ * (1 + ‖realPhoton a‖) ^ 4) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (H₂ μ κ a (M i) hA (hM i) ν) (norm_nonneg _)
    rw [loopWeight, norm_mul]
    refine (mul_le_mul q1 q2 (norm_nonneg _) (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => by positivity))).trans_eq (by ring)

/-- The complex integral of the integrand is real. -/
private theorem integral_kernel_eq (hμ : 0 < μ) (hΛ : μ < Λ) {N : ℝ} (hN : 1 ≤ N) :
    ∫ a : Fin 3 → Fin 4 → ℝ, kernelReg μ Λ N (fun j => path (a j)) =
      -(256 * (Real.pi : ℂ) ^ 6) * (valueReg μ Λ N : ℝ) := by
  have hi := integrable_kernelReg hμ hΛ.le hN
  have h1 := reCLM.integral_comp_comm hi
  have h2 := imCLM.integral_comp_comm hi
  simp only [reCLM_apply, imCLM_apply] at h1 h2
  rw [integral_kernelReg_im μ Λ hN] at h2
  have e : ∫ a : Fin 3 → Fin 4 → ℝ, kernelReg μ Λ N (fun j => path (a j)) =
      ((∫ a : Fin 3 → Fin 4 → ℝ, (kernelReg μ Λ N fun j => path (a j)).re : ℝ) : ℂ) :=
    Complex.ext (by rw [ofReal_re, h1]) (by rw [ofReal_im, ← h2])
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [e, valueReg]
  push_cast
  field_simp

/-- **The projection of the integral** in units of the electron mass. -/
theorem seCovPauliValue_loop (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hΛ : μ < Λ) (hM : ∀ i, 1 ≤ M i)
    (hκ : ∀ j, 0 < κ j ∧ κ j ≤ μ / 4) (c : ι → ℂ) :
    seCovPauliValue
      (fun ρ => Matrix.of fun α β => ∫ a, vertexKer (loopWeight μ Λ c M κ) κ 0 ρ a α β)
      (fun b ρ => Matrix.of fun α β => deriv (fun t : ℝ =>
        ∫ a, vertexKer (loopWeight μ Λ c M κ) κ (castE (t • axis b)) ρ a α β) 0) =
      -(256 * (Real.pi : ℂ) ^ 6) * ∑ i, c i * (valueReg μ Λ (M i) : ℝ) := by
  rw [(seCovPauliValue_integral (weight_loop hμ hμ1 hΛ hM hκ c) (fun j => (hκ j).1)
    fun j => (hκ j).2.trans (by linarith)).2]
  have e (a : Fin 3 → Fin 4 → ℝ) :
      ∑ ν, loopWeight μ Λ c M κ ν a * lineProj (constPath κ a) ν =
        ∑ i, c i * kernelReg μ Λ (M i) (constPath κ a) := by
    simp only [loopWeight, kernelReg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ν _ => by ring
  simp only [e]
  have h (i : ι) := integral_constPath hμ hμ1 hΛ (hM i) hκ
  rw [integral_finsetSum _ fun i _ => (h i).1.const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (h i).2, integral_kernel_eq hμ hΛ (hM i)]
  ring

/-! ### The units -/

private theorem sqC_scale (r : ℂ) (v : Fin 4 → ℂ) : sqC (r • v) = r ^ 2 * sqC v := by
  simp only [sqC, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem photon_scale (r : ℂ) (z : Fin 3 → Fin 4 → ℂ) :
    photon (fun j => r • z j) = r • photon z := by
  funext j
  fin_cases j <;> simp [photon, smul_sub]

private theorem photonAt_scale {m : ℝ} (hm : 0 < m) (μ Λ : ℝ) (s : ℂ) :
    photonAt μ Λ 0 ((m : ℂ) ^ 2 * s) = ((m : ℂ) ^ 2)⁻¹ * photonReg (μ / m) (Λ / m) s := by
  have h : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have e (x : ℝ) : (m : ℂ) ^ 2 * s + (((x ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) =
      (m : ℂ) ^ 2 * (s + ((x / m : ℝ) : ℂ) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [photonAt, e, e, mul_inv, mul_inv, photonReg, mul_sub]

private theorem propAt_scale {m : ℝ} (hm : 0 < m) (v : Fin 4 → ℂ) :
    propAt m (((m ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) ((m : ℂ) • v) =
      (m : ℂ)⁻¹ • ((sqC v + 1)⁻¹ • numE 1 v) := by
  have h : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have e1 : numE m ((m : ℂ) • v) = (m : ℂ) • numE 1 v := by
    simp only [numE, slashE, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, Finset.smul_sum]
    simp
  have e2 : sqC ((m : ℂ) • v) + (((m ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) =
      (m : ℂ) ^ 2 * (sqC v + 1) := by
    rw [sqC_scale]; push_cast; ring
  rw [propAt, e1, e2, smul_smul, smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

private theorem lineWord_smul (ν : Fin 4 → Fin 4) (r : Fin 3 → ℂ) (Y : Fin 3 → Spin) :
    lineWord ν (fun i => r i • Y i) = (∏ i, r i) • lineWord ν Y := by
  simp only [lineWord, mul_smul_comm, smul_mul_assoc, smul_smul, Fin.prod_univ_three]
  congr 1
  ring

private theorem lineAt_scale {m : ℝ} (hm : 0 < m) (q : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ)
    (ν : Fin 4 → Fin 4) (ρ : Fin 4) :
    lineAt m (((m ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) ((m : ℂ) • (restE 1 + (1 / 2 : ℂ) • q))
      ((m : ℂ) • (restE 1 + (-(1 / 2) : ℂ) • q)) (fun j => (m : ℂ) • z j) ν ρ =
      ((m : ℂ) ^ 4)⁻¹ • lineVertex z ν q ρ := by
  have e (c : ℂ) (i : Fin 3) : propAt m (((m ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I)
      ((m : ℂ) • (restE 1 + c • q) - (m : ℂ) • z i) = (m : ℂ)⁻¹ • electronAt (z i) (c • q) := by
    rw [← smul_sub, propAt_scale hm, electronAt, add_sub_right_comm]
  simp only [lineAt, lineVertex, e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ((m : ℂ) ^ 4)⁻¹ = ∏ i : Fin 3, if i = j then ((m : ℂ)⁻¹) ^ 2 else (m : ℂ)⁻¹ := by
    rw [Fin.prod_univ_three]
    fin_cases j <;> simp <;> ring
  rw [h, ← lineWord_smul]
  congr 1
  funext i
  by_cases h1 : i < j
  · simp [h1, h1.ne]
  · by_cases h2 : j < i
    · simp [h1, h2, h2.ne']
    · obtain rfl : i = j := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      simp only [lt_irrefl, ite_false, ite_true, smul_mul_assoc, mul_smul_comm, smul_smul, sq]

private theorem toE_shiftPt {m : ℝ} (hm : 0 < m) (c : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ)
    (j : Fin 3) : toE (ChainProof.SetECtProj.shiftPt I c (m • a) j) =
      (m : ℂ) • constPath (fun j => c j / m) a j := by
  have h : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  funext ρ
  refine Fin.cases ?_ (fun l => ?_) ρ
  · simp only [toE, ChainProof.SetECtProj.shiftPt, constPath, Fin.cons_zero, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    field_simp
    linear_combination (-(m : ℂ) * a j 0) * I_sq
  · simp [toE, ChainProof.SetECtProj.shiftPt, constPath]

private theorem realE_rest {m : ℝ} (hm : 0 < m) (b : Fin 3) (t s : ℝ) :
    realE (restMomentum m + (s * t) • axis b) =
      (m : ℂ) • (restE 1 + (s : ℂ) • castE ((m⁻¹ * t) • axis b)) := by
  have h : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have r (l : Fin 3) : restMomentum m l.succ = 0 := by fin_cases l <;> rfl
  have r' (l : Fin 3) : restE 1 l.succ = 0 := by fin_cases l <;> rfl
  have r0 : restMomentum m 0 = m := rfl
  have r0' : restE 1 0 = -(I * ((1 : ℝ) : ℂ)) := rfl
  have x0 : axis b 0 = 0 := by simp [axis]
  funext ρ
  refine Fin.cases ?_ (fun l => ?_) ρ
  · simp only [realE, toE, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castE, r0, r0',
      x0]
    push_cast
    ring
  · simp only [realE, toE, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castE, r, r']
    push_cast
    field_simp
    ring

/-! ### The amplitude near rest -/

variable {X : Params} {c : Fin 3 → ℝ}

/-- The photons and the loops of the parameters `X`, in units of the electron mass. -/
@[expose] noncomputable def unitWeight (X : Params) (c : Fin 3 → ℝ) :
    (Fin 4 → Fin 4) → (Fin 3 → Fin 4 → ℝ) → ℂ :=
  loopWeight (X.mγ / X.m) (X.Λ / X.m) (fun f => ((flavors X).coeff f : ℂ))
    (fun f => (flavors X).mass f / X.m) fun j => c j / X.m

private theorem unit_shift (h : Physical X) (hc : ∀ j, 0 < c j ∧ c j ≤ X.mγ / 4) (j : Fin 3) :
    0 < c j / X.m ∧ c j / X.m ≤ X.mγ / X.m / 4 :=
  ⟨div_pos (hc j).1 h.hm, (div_le_div_of_nonneg_right (hc j).2 h.hm.le).trans_eq (by ring)⟩

private theorem outerKer_unit (h : Physical X)
    (hc : ∀ j, 0 < c j ∧ c j ≤ X.mγ / 4) (hγ : X.mγ ≤ X.m) (b : Fin 3) (t : ℝ) (ρ : Fin 4)
    (a : Fin 3 → Fin 4 → ℝ) :
    outerKer X 0 (ChainProof.SetECtProj.shiftPt I c (X.m • a))
      (restMomentum X.m + (t / 2) • axis b) (restMomentum X.m - (t / 2) • axis b) ρ =
      ((X.m : ℂ) ^ 12)⁻¹ • vertexKer (unitWeight X c) (fun j => c j / X.m)
        (castE ((X.m⁻¹ * t) • axis b)) ρ a := by
  have hm := h.hm
  have hm0 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have e1 : realE (restMomentum X.m + (t / 2) • axis b) =
      (X.m : ℂ) • (restE 1 + (1 / 2 : ℂ) • castE ((X.m⁻¹ * t) • axis b)) := by
    rw [show t / 2 = 1 / 2 * t by ring, realE_rest hm]
    simp
  have e2 : realE (restMomentum X.m - (t / 2) • axis b) =
      (X.m : ℂ) • (restE 1 + (-(1 / 2) : ℂ) • castE ((X.m⁻¹ * t) • axis b)) := by
    rw [sub_eq_add_neg, ← neg_smul, show -(t / 2) = -(1 / 2) * t by ring, realE_rest hm]
    simp
  have hw := (adm_const ((div_le_one hm).mpr hγ) (unit_shift h hc) a).wide
  have e3 (ν : Fin 4 → Fin 4) :
      boxAt X 0 ((X.m : ℂ) • photon (constPath (fun j => c j / X.m) a)) ν =
        ∑ f, ((flavors X).coeff f : ℂ) * box (((((flavors X).mass f / X.m)⁻¹ : ℝ) : ℂ) •
          photon (constPath (fun j => c j / X.m) a)) ν := by
    rw [boxAt_zero h (by rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul])]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [smul_smul]
    congr 3
    push_cast
    rw [inv_div, div_eq_mul_inv, mul_comm]
  simp only [outerKer, e1, e2, toE_shiftPt hm, lineAt_scale hm, photon_scale, e3, Pi.smul_apply,
    sqC_scale, photonAt_scale hm, vertexKer, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  rw [Finset.prod_mul_distrib, unitWeight, loopWeight]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

/-- **The amplitude near rest** in units of the electron mass. -/
theorem limitVertex_unit (h : Physical X)
    (hc : ∀ j, 0 < c j ∧ c j ≤ X.mγ / 4) (hγ : X.mγ ≤ X.m) (b : Fin 3) (t : ℝ) (ρ α β : Fin 4) :
    limitVertex X c (restMomentum X.m + (t / 2) • axis b) (restMomentum X.m - (t / 2) • axis b)
      ρ α β = front X * I ^ 3 * ∫ a, vertexKer (unitWeight X c) (fun j => c j / X.m)
        (castE ((X.m⁻¹ * t) • axis b)) ρ a α β := by
  have hm := h.hm
  have hm0 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have s := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 3 → Fin 4 → ℝ))
    (fun ℓ => outerKer X 0 (ChainProof.SetECtProj.shiftPt I c ℓ)
      (restMomentum X.m + (t / 2) • axis b) (restMomentum X.m - (t / 2) • axis b) ρ α β) X.m
    (hR := hm.le)
  have d : Module.finrank ℝ (Fin 3 → Fin 4 → ℝ) = 12 := by
    simp [Module.finrank_pi_fintype]
  simp only [outerKer_unit h hc hγ, Matrix.smul_apply, smul_eq_mul] at s
  rw [integral_const_mul, d, real_smul] at s
  push_cast at s
  have s' := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 12 hm0)) s
  rw [s', limitVertex, Matrix.of_apply, mul_assoc]

/-! ### The projection -/

private theorem coeff_eq (h : Physical X) :
    X.c₁ = ChainProof.RegDecouple.pvC₁ X.m X.M₁ X.M₂ ∧
      X.c₂ = ChainProof.RegDecouple.pvC₂ X.m X.M₁ X.M₂ := by
  refine ChainProof.RegDecouple.eq_pvC_of_pv (fun e => ?_) h.ha h.hb
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.h₁
  have h4 := h.hm
  rw [← e] at h2
  have : X.m ^ 2 = X.M₁ ^ 2 := by linear_combination h2 - X.M₁ ^ 2 * h1
  nlinarith

/-- **The projection of the amplitude** at the prescription zero is the Pauli-Villars combination
of the values `valueReg` at fixed regulators, in units of the electron mass. -/
theorem linkProj_limitVertex (h : Physical X) (hc : ∀ j, 0 < c j ∧ c j ≤ X.mγ / 4)
    (hγ : X.mγ ≤ X.m) :
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m (limitVertex X c) / X.e) =
      (ChainProof.RegDecouple.pvValue X.m (fun μ Λ M =>
        valueReg (μ / X.m) (Λ / X.m) (M / X.m)) X.mγ X.Λ X.M₁ X.M₂ : ℂ) := by
  have hm := h.hm
  have hm0 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.he
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have loop := seCovPauliValue_loop (div_pos h.hγ hm) ((div_le_one hm).mpr hγ)
    (div_lt_div_of_pos_right h.hL hm) (M := fun f => (flavors X).mass f / X.m)
    (fun f => (one_le_div hm).mpr (mass_mem h f).1) (unit_shift h hc)
    fun f => ((flavors X).coeff f : ℂ)
  have e : linkProj X.m (limitVertex X c) = front X * I ^ 3 * (-(256 * (Real.pi : ℂ) ^ 6) *
      ∑ f, ((flavors X).coeff f : ℂ) *
        (valueReg (X.mγ / X.m) (X.Λ / X.m) ((flavors X).mass f / X.m) : ℝ)) := by
    rw [← loop, ← seCovPauliValue_smul, linkProj]
    congr 1
    · funext ρ
      ext α β
      have := limitVertex_unit h hc hγ 0 0 ρ α β
      simp only [zero_div, zero_smul, add_zero, sub_zero, mul_zero] at this
      rw [this, show castE (0 : Fin 4 → ℝ) = 0 by funext; simp [castE]]
      rfl
    · funext b ρ
      ext α β
      simp only [limitVertex_unit h hc hγ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [deriv_const_mul_field, deriv_comp_mul_left X.m⁻¹ (fun t : ℝ => ∫ a,
        vertexKer (unitWeight X c) (fun j => c j / X.m) (castE (t • axis b)) ρ a α β) 0, mul_zero,
        real_smul, ofReal_inv, mul_left_comm (front X * I ^ 3), mul_inv_cancel_left₀ hm0]
      rfl
  have sum : ∑ f, ((flavors X).coeff f : ℂ) *
      (valueReg (X.mγ / X.m) (X.Λ / X.m) ((flavors X).mass f / X.m) : ℝ) =
      (ChainProof.RegDecouple.pvValue X.m (fun μ Λ M =>
        valueReg (μ / X.m) (Λ / X.m) (M / X.m)) X.mγ X.Λ X.M₁ X.M₂ : ℂ) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, ChainProof.RegDecouple.pvValue, ← (coeff_eq h).1,
      ← (coeff_eq h).2]
    simp [flavors, Lepton.leptonFlavors, Params.loopCoeff, Params.mass]
  have i4 : I * I ^ 3 = 1 := by rw [← pow_succ']; exact I_pow_four
  have fr : front X * I ^ 3 = -((X.e : ℂ) ^ 9 * Real.pi ^ 2 / (2 * Real.pi) ^ 16) := by
    rw [front]
    linear_combination (-((X.e : ℂ) ^ 9 * Real.pi ^ 2 / (2 * Real.pi) ^ 16)) * i4
  rw [e, sum, fr]
  generalize (ChainProof.RegDecouple.pvValue X.m _ X.mγ X.Λ X.M₁ X.M₂ : ℂ) = V
  field_simp
  ring

end QED.FourLoop.InnerLight

end
