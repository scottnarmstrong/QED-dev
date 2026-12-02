/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLBoundary
public import QED.ThreeLoopD.SetDMastersI5C2MPLCollapse
public import QED.Polylog.HPLValues
import QED.Polylog.ExtraIntegrals
import QED.Polylog.HPLShuffle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Low-weight endpoint values of the pole above one

The deletion rule evaluates the words with the pole above one at their head.
The constants are determined at parameter one where that pole escapes.
-/

public section

open Set Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- An HPL evaluated at the radial variable `ξ=s²`. -/
@[expose] noncomputable def i5HplSq (w : List Letter) (s : ℝ) : ℂ :=
  (hpl w (s ^ 2) : ℂ)

/-- The radial logarithmic derivative of `ξ`. -/
@[expose] noncomputable def i5RadialZero (s : ℝ) : ℂ :=
  ((2 / s : ℝ) : ℂ)

/-- The radial logarithmic derivative of `1/(1-ξ)`. -/
@[expose] noncomputable def i5RadialOne (s : ℝ) : ℂ :=
  ((2 * s / (1 - s ^ 2) : ℝ) : ℂ)

/-- The weight-two endpoint constant. -/
@[expose] noncomputable def i5ZetaTwo : ℂ := ((Real.pi ^ 2 / 6 : ℝ) : ℂ)

theorem hasDerivAt_i5HplSq_zero {s : ℝ} (hs : s ∈ Ioo 0 1) (w : List Letter) :
    HasDerivAt (i5HplSq (.zero :: w)) (i5RadialZero s * i5HplSq w s) s := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hsq : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id s).fun_pow 2
  have h := (hasDerivAt_hpl_cons Letter.zero w hsq).comp s (h := fun x : ℝ => x ^ 2) hd
  refine h.ofReal_comp.congr_deriv ?_
  unfold i5RadialZero i5HplSq
  rw [← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [Letter.kernel_zero]
  field_simp

theorem hasDerivAt_i5HplSq_one {s : ℝ} (hs : s ∈ Ioo 0 1) (w : List Letter) :
    HasDerivAt (i5HplSq (.one :: w)) (i5RadialOne s * i5HplSq w s) s := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hsq : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id s).fun_pow 2
  have h := (hasDerivAt_hpl_cons Letter.one w hsq).comp s (h := fun x : ℝ => x ^ 2) hd
  refine h.ofReal_comp.congr_deriv ?_
  unfold i5RadialOne i5HplSq
  rw [← Complex.ofReal_mul, Complex.ofReal_inj, Letter.kernel_one]
  ring

@[simp] theorem i5HplSq_nil (s : ℝ) : i5HplSq [] s = 1 := by simp [i5HplSq]

@[simp] theorem edge_self (s : ℝ) (a : I5C2Pole) : edge s a a = 0 := by simp [edge]

@[simp] theorem edge_zero_one (s : ℝ) : edge s .zero .one = 0 := by simp [edge, speed]

@[simp] theorem edge_one_zero (s : ℝ) : edge s .one .zero = 0 := by
  rw [edge_symm, edge_zero_one]

@[simp] theorem edge_aboveOne_zero {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .aboveOne .zero = i5RadialOne s := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hsq : 1 - s ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - s ^ 2).ne'
  simp only [edge, speed, position, sub_zero, i5RadialOne, ← Complex.ofReal_div,
    Complex.ofReal_inj]
  field_simp

@[simp] theorem edge_aboveOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .aboveOne .one = i5RadialZero s + i5RadialOne s := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hsq : 1 - s ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - s ^ 2).ne'
  have he : (1 - s ^ 2)⁻¹ - 1 = s ^ 2 / (1 - s ^ 2) := by
    field_simp
    ring
  simp only [edge, speed, position, sub_zero, i5RadialOne, i5RadialZero,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    ← Complex.ofReal_add, Complex.ofReal_inj]
  rw [he]
  field_simp
  ring

@[simp] theorem boundary_aboveOne_at_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    boundary s .aboveOne 1 = i5RadialZero s + i5RadialOne s := by
  have he : boundary s .aboveOne 1 = edge s .aboveOne .one := by
    simp only [boundary, kernel, edge, show speed s .one = 0 from rfl,
      show position s .one = 1 from rfl, Complex.ofReal_one, sub_zero, div_eq_mul_inv]
    rw [show position s .aboveOne - 1 = -(1 - position s .aboveOne) by ring, inv_neg,
      neg_mul, mul_neg]
  rw [he, edge_aboveOne_one hs]

theorem eq_of_deriv_eq_of_tendsto_param_one {F G : ℝ → ℂ}
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d : ℂ, HasDerivAt F d s ∧ HasDerivAt G d s)
    (hF : Tendsto F (𝓝[<] 1) (𝓝 0)) (hG : Tendsto G (𝓝[<] 1) (𝓝 0))
    {s : ℝ} (hs : s ∈ Ioo 0 1) : F s = G s := by
  apply sub_eq_zero.mp
  have h : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (F - G) 0 s := by
    intro x hx
    obtain ⟨d, h1, h2⟩ := hd x hx
    simpa only [sub_self] using h1.sub h2
  have hC : ∀ y ∈ Ioo (0 : ℝ) 1, (F - G) y = (F - G) s := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h z hz).deriv) hy hs
  have ht : Tendsto (F - G) (𝓝[<] 1) (𝓝 0) := by
    change Tendsto (fun x => F x - G x) (𝓝[<] 1) (𝓝 0)
    simpa only [sub_self] using hF.sub hG
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy using (hC y hy).symm

theorem tendsto_i5Sq_param_one : Tendsto (fun s : ℝ => s ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : ContinuousAt (fun s : ℝ => s ^ 2) 1 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact show s ^ 2 < 1 by nlinarith [hs.1, hs.2]

theorem tendsto_i5HplSq_of_limit {w : List Letter} {c : ℝ}
    (h : Tendsto (hpl w) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (i5HplSq w) (𝓝[<] 1) (𝓝 (c : ℂ)) :=
  Filter.tendsto_ofReal_iff.2 (h.comp tendsto_i5Sq_param_one)

private theorem iterated_zero_endpoint (s : ℝ) : iterated s [.zero] 1 = 0 := by
  rw [iterated_of_allZero (by decide : AllZero ([I5C2Pole.zero].map shadow))]
  simp [shadow, hpl_zero_at_one]

private theorem tendsto_i5HplSq_ten :
    Tendsto (i5HplSq [.one, .zero]) (𝓝[<] 1) (𝓝 (-i5ZetaTwo)) := by
  have hprod : Tendsto (fun x => hpl [.zero] x * hpl [.one] x) (𝓝[<] 1) (𝓝 0) := by
    have hc : Tendsto (fun x => Real.log x * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) :=
      QED.Polylog.tendsto_log_mul_log_one_sub_one
    have hh := hc.neg
    rw [neg_zero] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [hpl_zero, hpl_one hx]
    ring
  have hL := hpl_zero_one_at_one
  have h01 := tendsto_hpl_one (a := Letter.zero) (by decide) [.one]
  rw [hL] at h01
  have h10 : Tendsto (hpl [.one, .zero]) (𝓝[<] 1) (𝓝 (-(Real.pi ^ 2 / 6))) := by
    have h := hprod.sub h01
    rw [zero_sub] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have he := hpl_mul_hpl [Letter.zero] [Letter.one] hx
    simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero] at he
    linarith
  simpa only [i5ZetaTwo, Complex.ofReal_neg] using tendsto_i5HplSq_of_limit h10

theorem iterated_aboveOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne] 1 = i5HplSq [.zero] s := by
  have h0 : Tendsto (hpl [.zero]) (𝓝[<] 1) (𝓝 0) :=
    tendsto_hpl_allZero_one (by decide) (by decide)
  have ht := tendsto_i5HplSq_of_limit h0
  rw [Complex.ofReal_zero] at ht
  apply eq_of_deriv_eq_of_tendsto_param_one _ (tendsto_iterated_aboveOne_param_one (by simp)) ht hs
  intro x hx
  have hi := hasDerivAt_iterated_param_one [.aboveOne] hx (by simp_all)
  have hh := hasDerivAt_i5HplSq_zero hx []
  rw [iteratedOneDerivative_singleton hx (by decide), boundary_aboveOne_at_one hx,
    edge_aboveOne_zero hx, add_sub_cancel_right] at hi
  rw [i5HplSq_nil, mul_one] at hh
  exact ⟨_, hi, hh⟩

theorem iterated_aboveOne_zero_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .zero] 1 = i5ZetaTwo + i5HplSq [.one, .zero] s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .zero] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide), iterated_zero_endpoint,
      edge_aboveOne_zero hx, mul_zero, zero_add] at hi
    simp only [edgeDeletions, edge_self, neg_zero, List.map_cons, List.map_nil, evalDeletions,
      List.sum_cons, List.sum_nil, zero_mul, add_zero, iterated_aboveOne_one hx] at hi
    exact ⟨_, hi, (hasDerivAt_i5HplSq_one hx [.zero]).const_add i5ZetaTwo⟩
  · simpa only [add_neg_cancel] using tendsto_i5HplSq_ten.const_add i5ZetaTwo

theorem iterated_aboveOne_fixedOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .one] 1 =
      i5ZetaTwo + i5HplSq [.zero, .zero] s + i5HplSq [.one, .zero] s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .one] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide), boundary_aboveOne_at_one hx,
      edge_aboveOne_one hx, sub_self, zero_mul, zero_add] at hi
    simp only [edgeDeletions, edge_one_zero, neg_zero, List.map_cons, List.map_nil, evalDeletions,
      List.sum_cons, List.sum_nil, zero_mul, add_zero, iterated_aboveOne_one hx] at hi
    refine ⟨_, hi, ?_⟩
    exact (((hasDerivAt_i5HplSq_zero hx [.zero]).const_add i5ZetaTwo).add
      (hasDerivAt_i5HplSq_one hx [.zero])).congr_deriv (by ring)
  · have h := tendsto_i5HplSq_of_limit (tendsto_hpl_allZero_one (by decide) (by decide) :
      Tendsto (hpl [.zero, .zero]) (𝓝[<] 1) (𝓝 0))
    simpa only [Complex.ofReal_zero, add_zero, add_neg_cancel] using
      (h.const_add i5ZetaTwo).add tendsto_i5HplSq_ten

end QED.ThreeLoopD.I5C2Pole
