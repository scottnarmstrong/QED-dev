/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardOdd
public import QED.FourLoop.SetThree.RotatePhoton
public import QED.FourLoop.SetThree.ShareLevels
import QED.DimReg.OneLoopBridgeNum
import QED.FourLoop.SetFour.RestValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The longitudinal part of the renormalized photon on the rotated contour

`longFun X D e z = -photC ^ 2 * transC` at `ε = 0`, at the square of the momentum `turn e z`.

* `longFun_longitudinal`: for `|e| < m_γ / 2` it belongs to the class `Longitudinal`, so the results
  of `WardShares` apply;
* `longFun_total`: `-(e ^ 2 / (2 π) ^ 4) ∫ longFun = longShare X`, for every such offset. The factor
  is `e ^ 2 / (i (2 π) ^ 4)` of a photon times the `i` of the rotation. So the shares `-H (1, 1, 1)`
  and `-H (d₁, d₂, d_m)` of `WardShares` are `longShare X` times `(1, 1, 1)` and `(d₁, d₂, d_m)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology QED.ChainProof.RepsIntBB
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical onePol)
open QED.TwoLoop.UnitVPLink (photonD)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree.Ward

/-- **The shift of a vertical line of integration.** -/
theorem integral_shift_line {f : ℂ → ℂ} {e C : ℝ}
    (hd : ∀ s : ℂ, |s.re| ≤ |e| → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, |s.re| ≤ |e| → ‖f s‖ ≤ C * (1 + |s.im|)⁻¹)
    (hi : Integrable fun τ : ℝ => f (I * τ + e))
    (h0 : Integrable fun τ : ℝ => f (I * τ + (0 : ℝ))) :
    ∫ τ : ℝ, f (I * τ + e) = ∫ τ : ℝ, f (I * τ + (0 : ℝ)) := by
  have hmem {x : ℝ} (hx : x ∈ Set.uIcc 0 e) : |x| ≤ |e| := by
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx
    · exact abs_le_abs hx.2 (by linarith)
    · exact abs_le_abs_of_nonpos hx.2 hx.1
  have key (T : ℝ) : ‖(∫ y in (-T)..T, f (I * y + e)) - ∫ y in (-T)..T, f (I * y + (0 : ℝ))‖ ≤
      2 * |e| * (C * (1 + |T|)⁻¹) := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨0, -T⟩ ⟨e, T⟩ (fun s hs => (hd s (hmem hs.1)).differentiableWithinAt)
    simp only at h
    have bd (T' : ℝ) (hT : |T'| = |T|) :
        ‖∫ x in (0 : ℝ)..e, f ((x : ℂ) + (T' : ℂ) * I)‖ ≤ C * (1 + |T|)⁻¹ * |e| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := e)
        (f := fun x : ℝ => f ((x : ℂ) + (T' : ℂ) * I)) (C := C * (1 + |T|)⁻¹) fun x hx => by
          have := hb ((x : ℂ) + (T' : ℂ) * I)
            (by simpa using hmem (Set.uIoc_subset_uIcc hx))
          simpa [hT] using this
      simpa using this
    have e2 (r : ℝ) : ∫ y in (-T)..T, f (I * y + r) = ∫ y in (-T)..T, f ((r : ℂ) + y * I) :=
      intervalIntegral.integral_congr fun y _ => by congr 1; ring
    have b1 := bd (-T) (abs_neg T)
    have b2 := bd T rfl
    rw [e2 e, e2 0]
    set A := ∫ y in (-T)..T, f ((e : ℂ) + y * I)
    set A₀ := ∫ y in (-T)..T, f (((0 : ℝ) : ℂ) + y * I)
    set B₁ := ∫ x in (0 : ℝ)..e, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)
    set B₂ := ∫ x in (0 : ℝ)..e, f ((x : ℂ) + (T : ℂ) * I)
    have h3 : I * (A - A₀) = B₂ - B₁ := by
      simp only [smul_eq_mul] at h
      linear_combination h
    have h4 : ‖A - A₀‖ = ‖B₂ - B₁‖ := by rw [← h3, norm_mul, norm_I, one_mul]
    have h5 := norm_sub_le B₂ B₁
    linarith
  have h1 := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id)
  have h2 : Tendsto (fun T : ℝ => 2 * |e| * (C * (1 + |T|)⁻¹)) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
    simpa using ((tendsto_inv_atTop_zero.comp this).const_mul C).const_mul (2 * |e|)
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 (squeeze_zero_norm key h2))

variable {φ : ℂ → ℂ} {g e C : ℝ}

/-- The square of the momentum in terms of its energy and its spatial part. -/
theorem dotC_cons (b τ : ℝ) (v : Fin 3 → ℝ) :
    dotC (turn b (Fin.cons τ v : Pt)) (turn b (Fin.cons τ v : Pt)) =
      ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ) - (I * τ + b) ^ 2 := by
  rw [dotC_turn]
  have a1 : (Fin.cons τ v : Pt) 1 = v 0 := rfl
  have a2 : (Fin.cons τ v : Pt) 2 = v 1 := rfl
  have a3 : (Fin.cons τ v : Pt) 3 = v 2 := rfl
  rw [a1, a2, a3, Fin.cons_zero]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

/-- An integral over the momenta, the energy first. -/
theorem integral_energy {F : Pt → ℂ} (hF : Integrable F) :
    ∫ z, F z = ∫ v : Fin 3 → ℝ, ∫ τ : ℝ, F (Fin.cons τ v) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have hi := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  have e : ∀ τ v, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm (τ, v) =
      Fin.cons τ v := fun τ v => by
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
    rfl
  rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod]
  refine (integral_prod_symm _ hi).trans ?_
  simp only [Function.comp_apply, e]

theorem integrable_energy {F : Pt → ℂ} (hF : Integrable F) :
    ∀ᵐ v : Fin 3 → ℝ, Integrable fun τ : ℝ => F (Fin.cons τ v) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have hi := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  refine hi.prod_left_ae.mono fun v hv => hv.congr (.of_forall fun τ => ?_)
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_zero]
  rfl

/-- **The integral of a covariant function does not depend on the energy offset.** -/
theorem integral_offset (he : e ^ 2 < g) (hφ : DifferentiableOn ℂ φ {s | -g < s.re})
    (hC : ∀ s : ℂ, -e ^ 2 ≤ s.re → ‖φ s‖ * (1 + ‖s‖) ^ 3 ≤ C) :
    ∫ z, φ (dotC (turn e z) (turn e z)) = ∫ z, φ (dotC (turn 0 z) (turn 0 z)) := by
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ ‖φ 0‖ * (1 + ‖(0 : ℂ)‖) ^ 3).trans
    (hC 0 (by simp [sq_nonneg]))
  have hop : IsOpen {s : ℂ | -g < s.re} := isOpen_lt continuous_const continuous_re
  have i1 := (longitudinal_of_decay he hφ hC).integrable
  have i0 := (longitudinal_of_decay (e := 0) (C := C) (by nlinarith [sq_nonneg e]) hφ
    fun s hs => hC s (by nlinarith [sq_nonneg e])).integrable
  rw [integral_energy i1, integral_energy i0]
  refine integral_congr_ae ?_
  filter_upwards [integrable_energy i1, integrable_energy i0] with v h1 h0
  simp only [dotC_cons] at h1 h0 ⊢
  set ρ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  have hrho : 0 ≤ ρ := by positivity
  have re_le (s : ℂ) (hs : |s.re| ≤ |e|) : -e ^ 2 + ρ + s.im ^ 2 ≤ ((ρ : ℂ) - s ^ 2).re := by
    have h1 : ((ρ : ℂ) - s ^ 2).re = ρ - s.re ^ 2 + s.im ^ 2 := by
      rw [sub_re, ofReal_re, pow_two, mul_re]; ring
    rw [h1]
    linarith [sq_le_sq.mpr hs]
  refine integral_shift_line (f := fun s : ℂ => φ (ρ - s ^ 2)) (C := C * (2 * (1 + e ^ 2)))
    (fun s hs => ?_) (fun s hs => ?_) h1 h0
  · have hx : ((ρ : ℂ) - s ^ 2) ∈ {s : ℂ | -g < s.re} := by
      change -g < _
      nlinarith [re_le s hs, sq_nonneg s.im]
    exact (hφ.differentiableAt (hop.mem_nhds hx)).comp s
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (ρ : ℂ) - s ^ 2) s)
  · set t := (ρ : ℂ) - s ^ 2
    have h1 := re_le s hs
    have h2 := hC t (by nlinarith [sq_nonneg s.im])
    have h3 : |s.im| ^ 2 ≤ ‖t‖ + e ^ 2 := by
      have := (le_abs_self _).trans (abs_re_le_norm t)
      rw [sq_abs]; linarith
    have ht : 0 ≤ ‖t‖ := norm_nonneg t
    have h5 : 1 + |s.im| ≤ 2 * (1 + e ^ 2) * (1 + ‖t‖) ^ 3 := by
      have k1 : 1 + |s.im| ≤ 2 * (1 + e ^ 2) * (1 + ‖t‖) := by
        nlinarith [sq_nonneg (1 - |s.im|), mul_nonneg (sq_nonneg e) ht, sq_nonneg e]
      have k2 : (1 + ‖t‖) ≤ (1 + ‖t‖) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      exact k1.trans (mul_le_mul_of_nonneg_left k2 (by positivity))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ ‖φ t‖ * (2 * (1 + e ^ 2) * (1 + ‖t‖) ^ 3) :=
          mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ = (‖φ t‖ * (1 + ‖t‖) ^ 3) * (2 * (1 + e ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-! ### The photon -/

variable {X : Params} {D : Ct}

/-- The longitudinal part of the renormalized photon, without the factor `1 / i` of a photon. -/
noncomputable def longScalarFun (X : Params) (D : Ct) (s : ℂ) : ℂ :=
  -(photC X 0 s ^ 2 * transC X D 0 s)

/-- The same on the rotated contour with the energy offset `e`. -/
noncomputable def longFun (X : Params) (D : Ct) (e : ℝ) (z : Pt) : ℂ :=
  longScalarFun X D (dotC (turn e z) (turn e z))

theorem longScalar_diff (h : Physical X) (D : Ct) :
    DifferentiableOn ℂ (longScalarFun X D) {s | -(X.mγ ^ 2 / 2) < s.re} :=
  (((differentiableOn_photC h).pow 2).mul (differentiableOn_transC h D)).neg

theorem longScalar_decay (h : Physical X) (D : Ct) : ∃ C, ∀ s : ℂ, -(X.mγ / 2) ^ 2 ≤ s.re →
    ‖longScalarFun X D s‖ * (1 + ‖s‖) ^ 3 ≤ C := by
  obtain ⟨K₀, h0⟩ := (fast_gauge h D 0 (by norm_num)).flat
  obtain ⟨K₃, h3⟩ := (fast_gauge h D 3 le_rfl).flat
  refine ⟨4 * (K₀ + K₃), fun s hs => ?_⟩
  have a := h0 0 le_rfl zero_le_one s hs
  have b := h3 0 le_rfl zero_le_one s hs
  rw [pow_zero, one_mul] at a
  rw [norm_mul, norm_pow] at b
  have ht : 0 ≤ ‖s‖ := norm_nonneg s
  have k : (1 + ‖s‖) ^ 3 ≤ 4 * (1 + ‖s‖ ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg zero_le_one ht) (sq_nonneg (1 - ‖s‖))]
  rw [longScalarFun, norm_neg]
  calc _ ≤ ‖photC X 0 s ^ 2 * transC X D 0 s‖ * (4 * (1 + ‖s‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left k (norm_nonneg _)
    _ = 4 * (‖photC X 0 s ^ 2 * transC X D 0 s‖ +
        ‖s‖ ^ 3 * ‖photC X 0 s ^ 2 * transC X D 0 s‖) := by ring
    _ ≤ _ := by linarith

private theorem offset (h : Physical X) (he : |e| < X.mγ / 2) :
    e ^ 2 < X.mγ ^ 2 / 2 ∧ -(X.mγ / 2) ^ 2 ≤ -e ^ 2 := by
  have h1 := h.hγ
  have h2 : e ^ 2 < (X.mγ / 2) ^ 2 := sq_lt_sq' (by linarith [neg_abs_le e])
    ((le_abs_self e).trans_lt he)
  constructor <;> nlinarith

/-- **The longitudinal part of the renormalized photon is in the class.** -/
theorem longFun_longitudinal (h : Physical X) (D : Ct) (he : |e| < X.mγ / 2) :
    Longitudinal (longFun X D e) e := by
  obtain ⟨C, hC⟩ := longScalar_decay h D
  exact longitudinal_of_decay (offset h he).1 (longScalar_diff h D)
    fun s hs => hC s ((offset h he).2.trans hs)

/-- **The integral of the longitudinal photon is the share `longShare X`**, for every energy
offset. -/
theorem longFun_total (h : Physical X) (hd : lower X D) (he : |e| < X.mγ / 2) :
    -(((X.e ^ 2 / (2 * Real.pi) ^ 4 : ℝ) : ℂ) * ∫ z, longFun X D e z) = (longShare X : ℂ) := by
  obtain ⟨C, hC⟩ := longScalar_decay h D
  have e1 : ∫ z, longFun X D e z = ∫ z, longScalarFun X D (dotC (turn 0 z) (turn 0 z)) :=
    integral_offset (offset h he).1 (longScalar_diff h D)
      fun s hs => hC s ((offset h he).2.trans hs)
  let f : ℝ → ℝ := fun s => photonD X.mγ X.Λ s ^ 2 * onePol X s
  have e2 (z : Pt) : longScalarFun X D (dotC (turn 0 z) (turn 0 z)) =
      ((-f (∑ k, z k ^ 2) : ℝ) : ℂ) := by
    have h1 : dotC (turn 0 z) (turn 0 z) = ((∑ k, z k ^ 2 : ℝ) : ℂ) := by
      rw [dotC_turn, Fin.sum_univ_four]; push_cast; ring
    rw [h1, longScalarFun, QED.FourLoop.Link.photC_real, transC_zero h hd (by positivity)]
    simp only [f]
    push_cast
    ring
  have e3 := QED.DimReg.OneLoopBridgeNum.integral_radial (D := 4) (by norm_num) f
  have e4 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  rw [e4, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, div_one] at e3
  simp only [Real.rpow_one, smul_eq_mul] at e3
  rw [e1]
  simp only [e2]
  rw [integral_complex_ofReal, integral_neg, e3, longShare, loopUnit]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← ofReal_mul, ← ofReal_neg]
  congr 1
  have e5 : Real.pi ^ (2 : ℝ) = Real.pi ^ 2 := by norm_cast
  rw [e5, show (∫ s in Set.Ioi (0 : ℝ), s * (photonD X.mγ X.Λ s ^ 2 * onePol X s)) =
    ∫ t in Set.Ioi (0 : ℝ), t * f t from rfl]
  field_simp
  ring

end QED.FourLoop.SetThree.Ward
end
