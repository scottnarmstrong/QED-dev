/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardShares
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A covariant photon function on the rotated contour

`longitudinal_of_decay`: a function `φ` of the square of the momentum, holomorphic for `-g < Re s`
and with the decay `(1 + ‖s‖) ^ (-3)`, belongs to the class `Longitudinal` for every energy offset
`e` with `e ^ 2 < g`. The point is that the integral of the momentum itself vanishes. For the
spatial components this is a reflection. For the energy it is Cauchy's theorem: the offsets `e` and
`-e` give the same integral (`integral_odd`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology QED.ChainProof.RepsIntBB

namespace QED.FourLoop.SetThree.Ward

/-- **An odd holomorphic function has the integral zero along every vertical line** in a strip on
which it decays. -/
theorem integral_odd {f : ℂ → ℂ} {e C : ℝ} (hodd : ∀ s, f (-s) = -f s)
    (hd : ∀ s : ℂ, |s.re| ≤ |e| → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, |s.re| ≤ |e| → ‖f s‖ ≤ C * (1 + |s.im|)⁻¹)
    (hi : Integrable fun τ : ℝ => f (I * τ + e)) : ∫ τ : ℝ, f (I * τ + e) = 0 := by
  have hmem {x : ℝ} (hx : x ∈ Set.uIcc (-e) e) : |x| ≤ |e| := by
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx
    · exact abs_le_abs hx.2 (by linarith)
    · rw [abs_le]
      constructor <;> [linarith [neg_abs_le e]; linarith [neg_le_abs e]]
  have key (T : ℝ) : ‖∫ y in (-T)..T, f (I * y + e)‖ ≤ 2 * |e| * (C * (1 + |T|)⁻¹) := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨-e, -T⟩ ⟨e, T⟩ (fun s hs => (hd s (hmem hs.1)).differentiableWithinAt)
    simp only at h
    have h1 : ∫ y in (-T)..T, f (((-e : ℝ) : ℂ) + y * I) =
        -∫ y in (-T)..T, f ((e : ℂ) + y * I) := by
      have h2 := intervalIntegral.integral_comp_neg (a := -T) (b := T)
        fun y : ℝ => f (((-e : ℝ) : ℂ) + y * I)
      rw [neg_neg] at h2
      rw [← h2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← hodd]
      congr 1
      push_cast
      ring
    rw [h1] at h
    have bd (T' : ℝ) (hT : |T'| = |T|) :
        ‖∫ x in (-e)..e, f ((x : ℂ) + (T' : ℂ) * I)‖ ≤ C * (1 + |T|)⁻¹ * (2 * |e|) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -e) (b := e)
        (f := fun x : ℝ => f ((x : ℂ) + (T' : ℂ) * I)) (C := C * (1 + |T|)⁻¹) fun x hx => by
          have := hb ((x : ℂ) + (T' : ℂ) * I)
            (by simpa using hmem (Set.uIoc_subset_uIcc hx))
          simpa [hT] using this
      refine this.trans (le_of_eq ?_)
      rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have e2 : ∫ y in (-T)..T, f (I * y + e) = ∫ y in (-T)..T, f ((e : ℂ) + y * I) :=
      intervalIntegral.integral_congr fun y _ => by
        congr 1; ring
    have b1 := bd (-T) (abs_neg T)
    have b2 := bd T rfl
    rw [e2]
    set A := ∫ y in (-T)..T, f ((e : ℂ) + y * I)
    set B₁ := ∫ x in (-e)..e, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)
    set B₂ := ∫ x in (-e)..e, f ((x : ℂ) + (T : ℂ) * I)
    have h3 : 2 * (I * A) = B₂ - B₁ := by
      simp only [smul_eq_mul, mul_neg, sub_neg_eq_add] at h
      linear_combination h
    have h4 : 2 * ‖A‖ = ‖B₂ - B₁‖ := by
      rw [← h3, norm_mul, norm_mul, norm_I, one_mul]; simp
    have h5 := norm_sub_le B₂ B₁
    linarith
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun T : ℝ => 2 * |e| * (C * (1 + |T|)⁻¹)) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
    simpa using ((tendsto_inv_atTop_zero.comp this).const_mul C).const_mul (2 * |e|)
  exact tendsto_nhds_unique h1 (squeeze_zero_norm key h2)

/-- The reflection of the spatial components. -/
def mirror (z : Pt) : Pt := fun i => if i = 0 then z i else -z i

theorem mirror_preserving : MeasurePreserving mirror := by
  have h : ∀ i : Fin 4, MeasurePreserving (fun t : ℝ => if i = 0 then t else -t) := fun i => by
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact MeasurePreserving.id _
    · simp only [hi, ite_false]; exact Measure.measurePreserving_neg _
  exact volume_preserving_pi h

/-- The reflection as a homeomorphism. -/
def mirrorHomeomorph : Pt ≃ₜ Pt where
  toFun := mirror
  invFun := mirror
  left_inv z := by funext i; by_cases hi : i = 0 <;> simp [mirror, hi]
  right_inv z := by funext i; by_cases hi : i = 0 <;> simp [mirror, hi]
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0 <;> simp only [mirror, hi, ite_true, ite_false] <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0 <;> simp only [mirror, hi, ite_true, ite_false] <;> fun_prop

theorem dotC_turn_re (b : ℝ) (x : Pt) : (dotC (turn b x) (turn b x)).re =
    x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - b ^ 2 := by
  have h : 2 * (b : ℂ) * x 0 * I = ((2 * b * x 0 : ℝ) : ℂ) * I := by push_cast; ring
  rw [dotC_turn, h, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, sub_zero]

variable {φ : ℂ → ℂ} {g e C : ℝ}

/-- **A covariant photon function with the decay of the longitudinal part of a renormalized
photon.** -/
theorem longitudinal_of_decay (he : e ^ 2 < g) (hφ : DifferentiableOn ℂ φ {s | -g < s.re})
    (hC : ∀ s : ℂ, -e ^ 2 ≤ s.re → ‖φ s‖ * (1 + ‖s‖) ^ 3 ≤ C) :
    Longitudinal (fun z => φ (dotC (turn e z) (turn e z))) e := by
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ ‖φ 0‖ * (1 + ‖(0 : ℂ)‖) ^ 3).trans
    (hC 0 (by simp [sq_nonneg]))
  have hop : IsOpen {s : ℂ | -g < s.re} := isOpen_lt continuous_const continuous_re
  have hcont : Continuous fun z : Pt => dotC (turn e z) (turn e z) := by
    simp only [dotC_turn]; fun_prop
  have hre (z : Pt) : -e ^ 2 ≤ (dotC (turn e z) (turn e z)).re := by
    rw [dotC_turn_re]
    have : 0 ≤ z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by positivity
    linarith
  have hmem (z : Pt) : dotC (turn e z) (turn e z) ∈ {s : ℂ | -g < s.re} := by
    change -g < _
    linarith [hre z]
  have hm : Continuous fun z : Pt => φ (dotC (turn e z) (turn e z)) :=
    hφ.continuousOn.comp_continuous hcont hmem
  let R := 2 * (1 + e ^ 2)
  have hR : 0 < R := by positivity
  have hsize (z : Pt) : (1 + ‖z‖) ^ 2 ≤ R * (1 + ‖dotC (turn e z) (turn e z)‖) := by
    have h1 := norm_sq_le z
    have h2 := (le_abs_self _).trans (abs_re_le_norm (dotC (turn e z) (turn e z)))
    have h3 : (dotC (turn e z) (turn e z)).re =
        z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - e ^ 2 := dotC_turn_re e z
    rw [h3] at h2
    have h4 : ‖z‖ ^ 2 ≤ ‖dotC (turn e z) (turn e z)‖ + e ^ 2 := by linarith
    have h5 : 0 ≤ ‖dotC (turn e z) (turn e z)‖ := norm_nonneg _
    simp only [R]
    nlinarith [sq_nonneg (1 - ‖z‖), mul_nonneg (sq_nonneg e) h5, sq_nonneg e]
  have hdecay (z : Pt) : ‖φ (dotC (turn e z) (turn e z))‖ ≤
      C * R ^ 3 * ((1 + ‖z‖)⁻¹) ^ 6 := by
    set s := dotC (turn e z) (turn e z)
    have h1 := hC s (hre z)
    have h2 : (1 + ‖z‖) ^ 6 ≤ R ^ 3 * (1 + ‖s‖) ^ 3 := by
      calc (1 + ‖z‖) ^ 6 = ((1 + ‖z‖) ^ 2) ^ 3 := by ring
        _ ≤ (R * (1 + ‖s‖)) ^ 3 := pow_le_pow_left₀ (by positivity) (hsize z) 3
        _ = _ := by ring
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ ‖φ s‖ * (R ^ 3 * (1 + ‖s‖) ^ 3) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = R ^ 3 * (‖φ s‖ * (1 + ‖s‖) ^ 3) := by ring
      _ ≤ R ^ 3 * C := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hmom : Integrable fun z : Pt => ‖φ (dotC (turn e z) (turn e z))‖ * (1 + ‖z‖) := by
    refine (integrable_five.const_mul (C * R ^ 3)).mono'
      (hm.norm.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hz : (1 + ‖z‖) ≠ 0 := by positivity
    calc _ ≤ C * R ^ 3 * ((1 + ‖z‖)⁻¹) ^ 6 * (1 + ‖z‖) :=
          mul_le_mul_of_nonneg_right (hdecay z) (by positivity)
      _ = _ := by field_simp
  have base (μ : Fin 4) : Integrable fun z : Pt =>
      φ (dotC (turn e z) (turn e z)) * turn e z μ :=
    Longitudinal.moment_aux hm.aestronglyMeasurable hmom μ
  refine ⟨hm.aestronglyMeasurable, hmom, fun μ => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) μ
  · -- the energy
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
    rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    have hi := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (base 0)
    rw [Measure.volume_eq_prod]
    refine (integral_prod_symm _ hi).trans ?_
    have hae := hi.prod_left_ae
    refine integral_eq_zero_of_ae (hae.mono fun v hv => ?_)
    let ρ : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    have form (τ : ℝ) : φ (dotC (turn e ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin 4 => ℝ) 0).symm (τ, v))) (turn e ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin 4 => ℝ) 0).symm (τ, v)))) * turn e ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin 4 => ℝ) 0).symm (τ, v)) 0 =
        (fun s : ℂ => φ (ρ - s ^ 2) * s) (I * τ + e) := by
      have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm (τ, v) =
          Fin.cons τ v := by
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
        rfl
      have h1 : dotC (turn e (Fin.cons τ v : Pt)) (turn e (Fin.cons τ v : Pt)) =
          ρ - (I * τ + e) ^ 2 := by
        rw [dotC_turn]
        have a1 : (Fin.cons τ v : Pt) 1 = v 0 := rfl
        have a2 : (Fin.cons τ v : Pt) 2 = v 1 := rfl
        have a3 : (Fin.cons τ v : Pt) 3 = v 2 := rfl
        rw [a1, a2, a3, Fin.cons_zero]
        simp only [ρ]
        push_cast
        ring_nf
        simp only [I_sq]
        ring
      rw [h0]
      beta_reduce
      rw [h1]
      rfl
    have hrho : 0 ≤ ρ := by positivity
    have re_le (s : ℂ) (hs : |s.re| ≤ |e|) : -e ^ 2 + ρ + s.im ^ 2 ≤ ((ρ : ℂ) - s ^ 2).re := by
      have h1 : ((ρ : ℂ) - s ^ 2).re = ρ - s.re ^ 2 + s.im ^ 2 := by
        rw [sub_re, ofReal_re, pow_two, mul_re]; ring
      rw [h1]
      linarith [sq_le_sq.mpr hs]
    have hv' : Integrable fun τ : ℝ => (fun s : ℂ => φ (ρ - s ^ 2) * s) (I * τ + e) :=
      hv.congr (.of_forall form)
    change _ = (0 : ℂ)
    refine (integral_congr_ae (.of_forall form)).trans
      (integral_odd (f := fun s : ℂ => φ (ρ - s ^ 2) * s) (C := C * (2 * (1 + |e|) ^ 3))
        (fun s => by rw [neg_sq, mul_neg]) (fun s hs => ?_)
        (fun s hs => ?_) hv')
    · have hx : ((ρ : ℂ) - s ^ 2) ∈ {s : ℂ | -g < s.re} := by
        change -g < _
        nlinarith [re_le s hs, sq_nonneg s.im]
      have h1 := (hφ.differentiableAt (hop.mem_nhds hx))
      exact (h1.comp s (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (ρ : ℂ) - s ^ 2) s)).mul
        differentiableAt_id
    · set t := (ρ : ℂ) - s ^ 2
      have h1 := re_le s hs
      have h2 := hC t (by nlinarith [sq_nonneg s.im])
      have h3 : s.im ^ 2 ≤ ‖t‖ + e ^ 2 := by
        have := (le_abs_self _).trans (abs_re_le_norm t)
        linarith
      have h4 : ‖s‖ ≤ |e| + |s.im| := (norm_le_abs_re_add_abs_im s).trans (by linarith)
      have ht : 0 ≤ ‖t‖ := norm_nonneg t
      have hy : 0 ≤ |s.im| := abs_nonneg _
      have hy2 : |s.im| ^ 2 = s.im ^ 2 := sq_abs _
      have he0 := abs_nonneg e
      have he2 : |e| ^ 2 = e ^ 2 := sq_abs _
      have h5 : ‖s‖ * (1 + |s.im|) ≤ (2 * (1 + |e|) ^ 3) * (1 + ‖t‖) ^ 3 := by
        have k1 : ‖s‖ * (1 + |s.im|) ≤ (|e| + |s.im|) * (1 + |s.im|) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have k2 : (|e| + |s.im|) * (1 + |s.im|) ≤ 2 * (1 + |e|) ^ 3 * (1 + ‖t‖) := by
          have k3 : |s.im| ^ 2 ≤ ‖t‖ + |e| ^ 2 := by rw [hy2, he2]; exact h3
          have k4 : 2 * |s.im| ≤ 1 + |s.im| ^ 2 := by nlinarith [sq_nonneg (1 - |s.im|)]
          have k5 : 2 * (|e| * |s.im|) ≤ |e| * (1 + (‖t‖ + |e| ^ 2)) := by
            nlinarith [mul_le_mul_of_nonneg_left (k4.trans (add_le_add_right k3 1)) he0]
          have k6 := mul_nonneg he0 ht
          have k7 := mul_nonneg (sq_nonneg |e|) ht
          have k8 := mul_nonneg (pow_nonneg he0 3) ht
          have k9 := pow_nonneg he0 3
          nlinarith [sq_nonneg |e|]
        have k10 : (1 + ‖t‖) ≤ (1 + ‖t‖) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        exact (k1.trans k2).trans (mul_le_mul_of_nonneg_left k10 (by positivity))
      rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc _ = ‖φ t‖ * (‖s‖ * (1 + |s.im|)) := by ring
        _ ≤ ‖φ t‖ * ((2 * (1 + |e|) ^ 3) * (1 + ‖t‖) ^ 3) :=
            mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = (‖φ t‖ * (1 + ‖t‖) ^ 3) * (2 * (1 + |e|) ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  · -- the spatial components
    have h1 := mirror_preserving.integral_comp mirrorHomeomorph.measurableEmbedding
      fun z : Pt => φ (dotC (turn e z) (turn e z)) * turn e z j.succ
    have h2 (z : Pt) : φ (dotC (turn e (mirror z)) (turn e (mirror z))) *
        turn e (mirror z) j.succ = -(φ (dotC (turn e z) (turn e z)) * turn e z j.succ) := by
      have e1 : dotC (turn e (mirror z)) (turn e (mirror z)) = dotC (turn e z) (turn e z) := by
        rw [dotC_turn, dotC_turn]
        simp [mirror]
      have e2 : turn e (mirror z) j.succ = -turn e z j.succ := by
        simp [turn, mirror, Fin.succ_ne_zero]
      rw [e1, e2, mul_neg]
    simp only [h2, integral_neg] at h1
    exact self_eq_neg.mp h1.symm

end QED.FourLoop.SetThree.Ward
end
