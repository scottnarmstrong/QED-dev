/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Integrals of positive functions over an orthant

* `lintegral_orth_perm`, `lintegral_orth_succ`: a permutation of the variables, and the integral
  over the first variable;
* `lintegral_cone`: **the change of the linear function in the exponent** for homogeneous functions
  (Cheng and Wu);
* `lintegral_exp_Ioi`, `lintegral_inv_sq_Ioi`, `lintegral_inversion`: integrals over one variable.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal

namespace QED.FourLoop.LoopD.Wheel

/-! ### The orthant -/

/-- A permutation of the variables. -/
theorem lintegral_orth_perm {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : (ι → ℝ) → ENNReal) :
    ∫⁻ x in orth ι, f (x ∘ e) = ∫⁻ x in orth ι, f x := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm)
  have h1 (x : ι → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm x = x ∘ e := by
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e.symm x (e i)
    simpa using this
  have h2 : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm ⁻¹' orth ι = orth ι := by
    ext x
    rw [mem_preimage, h1, mem_orth, mem_orth]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩
  have h3 := h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _) f (orth ι)
  rw [h2] at h3
  rw [← h3]
  exact lintegral_congr fun x => by rw [h1]

/-- The integral over the first variable. -/
theorem lintegral_orth_succ {n : ℕ} {f : (Fin (n + 1) → ℝ) → ENNReal} (hf : Measurable f) :
    ∫⁻ x in orth (Fin (n + 1)), f x =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ y in orth (Fin n), f (Fin.cons a y) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h1 (p : ℝ × (Fin n → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹'
      orth (Fin (n + 1)) = Ioi 0 ×ˢ orth (Fin n) := by
    ext p
    rw [mem_preimage, h1, mem_orth, Fin.forall_fin_succ, mem_prod, mem_orth]
    simp
  have h3 := h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _) f
    (orth (Fin (n + 1)))
  rw [h2] at h3
  rw [← h3, Measure.volume_eq_prod, setLIntegral_prod _ (by
    exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable)]
  exact lintegral_congr fun a => lintegral_congr fun y => by rw [h1]

/-- The integral over no variable. -/
theorem lintegral_orth_zero (f : (Fin 0 → ℝ) → ENNReal) :
    ∫⁻ x in orth (Fin 0), f x = f ![] := by
  have h : orth (Fin 0) = univ := by ext x; simp [mem_orth]
  rw [h, Measure.restrict_univ, volume_pi, Measure.pi_of_empty (x := ![]), lintegral_dirac]

/-! ### One variable -/

/-- The integral of an exponential function. -/
theorem lintegral_exp_Ioi {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * x))) = ENNReal.ofReal (1 / a) := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [← neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun x => (Real.exp_pos _).le), h]
  congr 1
  simp [neg_div_neg_eq]

/-- The variable `a / s`. -/
theorem lintegral_inversion {a : ℝ} (ha : 0 < a) (f : ℝ → ENNReal) :
    ∫⁻ x in Ioi (0 : ℝ), f x = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (a / s ^ 2) * f (a / s) := by
  have h1 : (fun s : ℝ => a / s) '' Ioi 0 = Ioi 0 := by
    ext x
    refine ⟨?_, fun hx => ⟨a / x, div_pos ha hx, ?_⟩⟩
    · rintro ⟨s, hs, rfl⟩
      exact div_pos ha hs
    · have : x ≠ 0 := ne_of_gt hx
      field_simp
  have h2 : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => a / s) (-(a / s ^ 2)) (Ioi 0) s := by
    intro s hs
    have h3 := ((hasDerivAt_inv (ne_of_gt hs)).const_mul a).hasDerivWithinAt (s := Ioi 0)
    refine (h3.congr_deriv (by ring)).congr (fun x _ => div_eq_mul_inv a x) (div_eq_mul_inv a s)
  have h3 : InjOn (fun s : ℝ => a / s) (Ioi 0) := by
    intro s hs t ht h
    have hs' : s ≠ 0 := ne_of_gt hs
    have ht' : t ≠ 0 := ne_of_gt ht
    simp only at h
    field_simp at h
    exact h.symm
  rw [← h1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi h2 h3, h1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [abs_neg, abs_of_pos (div_pos ha (pow_pos hs 2))]

/-- The integral of `(x + k) ^ (-2)` is `1 / k`. -/
theorem lintegral_inv_sq_Ioi {k : ℝ} (hk : 0 < k) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (((x + k) ^ 2)⁻¹) = ENNReal.ofReal (1 / k) := by
  have h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(x + k)⁻¹) (((x + k) ^ 2)⁻¹) x := by
    intro x hx
    have hx' : x + k ≠ 0 := by have : 0 ≤ x := hx; positivity
    refine ((((hasDerivAt_id x).add_const k).inv hx').neg).congr_deriv ?_
    simp [neg_div]
  have h2 : Filter.Tendsto (fun x : ℝ => -(x + k)⁻¹) Filter.atTop (nhds 0) := by
    have := (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop k
      Filter.tendsto_id)).neg
    simpa using this
  have h3 := integrableOn_Ioi_deriv_of_nonneg' h1 (fun x _ => by positivity) h2
  have h4 := integral_Ioi_of_hasDerivAt_of_nonneg' h1 (fun x _ => by positivity) h2
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun x => by positivity), h4]
  congr 1
  simp

/-! ### The change of the exponent -/

section Cone

variable {n : ℕ}

/-- **The change of the linear function.** If `F` is homogeneous of the degree `-n`, then
`∫ l e^(-t l) F = (1 / t) ∫ m e^(-m) F` for all positive functions `l`, `m` of the degree `1`. -/
theorem lintegral_cone {F : (Fin n → ℝ) → ENNReal} {l m : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (hl : Measurable l) (hm : Measurable m) (hl0 : ∀ x ∈ orth (Fin n), 0 < l x)
    (hm0 : ∀ x ∈ orth (Fin n), 0 < m x)
    (hFh : ∀ c : ℝ, 0 < c → ∀ x ∈ orth (Fin n), ENNReal.ofReal (c ^ n) * F (fun i => c * x i) = F x)
    (hlh : ∀ c : ℝ, 0 < c → ∀ x ∈ orth (Fin n), l (fun i => c * x i) = c * l x)
    (hmh : ∀ c : ℝ, 0 < c → ∀ x ∈ orth (Fin n), m (fun i => c * x i) = c * m x)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in orth (Fin n), ENNReal.ofReal (l x * Real.exp (-(t * l x))) * F x =
      ENNReal.ofReal (1 / t) *
        ∫⁻ x in orth (Fin n), ENNReal.ofReal (m x * Real.exp (-m x)) * F x := by
  have hsc (c : ℝ) (hc : 0 < c) (f : (Fin n → ℝ) → ENNReal) :
      ENNReal.ofReal (c ^ n) * ∫⁻ x in orth (Fin n), f (fun i => c * x i) =
        ∫⁻ x in orth (Fin n), f x := by
    have h := lintegral_dil (ι := Fin n) (fun _ => 1) hc f
    simpa using h
  have h1 : ∀ x ∈ orth (Fin n), ENNReal.ofReal (l x * Real.exp (-(t * l x))) * F x =
      ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (l x * Real.exp (-(t * l x))) * F x *
        (ENNReal.ofReal (m x) * ENNReal.ofReal (Real.exp (-(m x * c)))) := by
    intro x hx
    rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_exp_Ioi (hm0 x hx), ← ENNReal.ofReal_mul (hm0 x hx).le,
      mul_one_div_cancel (hm0 x hx).ne', ENNReal.ofReal_one, mul_one]
  have h2 : ∀ x ∈ orth (Fin n), ENNReal.ofReal (1 / t) *
      (ENNReal.ofReal (m x * Real.exp (-m x)) * F x) =
      ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (1 / c ^ 2) * (ENNReal.ofReal (l x) *
        ENNReal.ofReal (Real.exp (-(t * l x * (1 / c))))) *
          (ENNReal.ofReal (m x * Real.exp (-m x)) * F x) := by
    intro x hx
    rw [lintegral_mul_const _ (by fun_prop)]
    congr 1
    have h3 := lintegral_inversion one_pos fun y =>
      ENNReal.ofReal (l x) * ENNReal.ofReal (Real.exp (-(t * l x * y)))
    rw [← h3, lintegral_const_mul _ (by fun_prop), lintegral_exp_Ioi (mul_pos ht (hl0 x hx)),
      ← ENNReal.ofReal_mul (hl0 x hx).le]
    congr 1
    have := (hl0 x hx).ne'
    field_simp
  rw [setLIntegral_congr_fun measurableSet_orth h1, ← lintegral_const_mul _ (by fun_prop),
    setLIntegral_congr_fun measurableSet_orth h2]
  refine (lintegral_lintegral_swap (by fun_prop)).trans
    (Eq.trans ?_ (lintegral_lintegral_swap (by fun_prop)).symm)
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc => ?_
  have hc : 0 < c := hc
  rw [← hsc c⁻¹ (inv_pos.2 hc), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_orth fun x hx => ?_
  rw [hlh _ (inv_pos.2 hc) x hx, hmh _ (inv_pos.2 hc) x hx]
  have h5 := hFh _ (inv_pos.2 hc) x hx
  have h6 := (hl0 x hx).le
  have h7 := (hm0 x hx).le
  calc _ = ENNReal.ofReal (c⁻¹ * l x * Real.exp (-(t * (c⁻¹ * l x)))) *
        (ENNReal.ofReal (c⁻¹ * m x) * ENNReal.ofReal (Real.exp (-(c⁻¹ * m x * c)))) *
          (ENNReal.ofReal (c⁻¹ ^ n) * F fun i => c⁻¹ * x i) := by ring
    _ = _ := by
      have e1 : c⁻¹ * m x * c = m x := by field_simp
      have e2 : t * (c⁻¹ * l x) = t * l x * (1 / c) := by ring
      have g1 : 0 ≤ c⁻¹ * m x := by positivity
      have g2 : 0 ≤ c⁻¹ * l x * Real.exp (-(t * l x * (1 / c))) := by positivity
      have g3 : 0 ≤ 1 / c ^ 2 * (l x * Real.exp (-(t * l x * (1 / c)))) := by positivity
      rw [h5, e1, e2, ← ENNReal.ofReal_mul g1, ← ENNReal.ofReal_mul g2, ← ENNReal.ofReal_mul h6,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / c ^ 2),
        ← mul_assoc (ENNReal.ofReal (1 / c ^ 2 * _)), ← ENNReal.ofReal_mul g3]
      congr 2
      field_simp

end Cone

end QED.FourLoop.LoopD.Wheel

end
