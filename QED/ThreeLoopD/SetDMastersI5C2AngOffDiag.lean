/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLLogs
public import QED.ThreeLoopD.SetDMastersI5C2AngDiff
import QED.ThreeLoopD.SetDMastersI5C2AngClosed
import QED.ThreeLoopD.SetDMastersI5C2MPLLimit
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Off-diagonal correction in the outer variable

The partial fractions of the derivative in the angular logarithm parameter
are simple after integrating the double pole at zero by parts against
`log(1+s²v²)`.
-/

public section

open Set Real Filter Topology
open QED.ThreeLoopD.I5C2Pole

namespace QED.ThreeLoopD

/-- Pair of words ending in the conjugate imaginary poles. -/
@[expose] noncomputable def i5C2AngImagPair (s : ℝ) (a : I5C2Pole) (v : ℝ) : ℂ :=
  iterated s [a, .posImag] v + iterated s [a, .negImag] v

/-- Elementary part of the angular primitive after the integration by parts. -/
@[expose] noncomputable def i5C2AngOffBase (s v : ℝ) : ℝ :=
  i5C2AngularW2 s + (4 * log 2 + 6) * v - 4 * (v + 1 / (s ^ 2 * v)) * log (1 + s ^ 2 * v ^ 2)

/-- The off-diagonal angular correction in terms of iterated pole integrals. -/
@[expose] noncomputable def i5C2AngularOffDiagonal (s v : ℝ) : ℂ :=
  let C := ((1 + s ^ 2) / s ^ 2 : ℝ)
  (i5C2AngOffBase s v : ℂ) - (4 * log 2 * C : ℝ) * iterated s [.negInv] v +
    (2 * C : ℝ) * (iterated s [.negInv, .negInv] v + iterated s [.one, .negInv] v +
      (log (1 + s ^ 2) : ℂ) * (iterated s [.negInv] v + iterated s [.one] v)) +
    (4 * C : ℝ) * (i5C2AngImagPair s .negInv v - i5C2AngImagPair s .one v) +
    (4 * (1 / s ^ 2 - 1) : ℝ) * i5C2AngImagPair s .zero v

private theorem hasDerivAt_i5C2AngOffBase {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    HasDerivAt (i5C2AngOffBase s)
      (4 * log 2 - 2 + (-4 + 4 / (s ^ 2 * v ^ 2)) * log (1 + s ^ 2 * v ^ 2)) v := by
  let p := s ^ 2
  have hp : 0 < p := sq_pos_of_pos hs
  have hV : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id' v
  have h := (hV.const_mul p).fun_inv (mul_ne_zero hp.ne' hv.ne')
  have hR := (hV.add h).const_mul 4
  have hQ := ((hV.fun_pow 2).const_mul p).const_add 1
  have hL := hQ.log (show 1 + p * v ^ 2 ≠ 0 by positivity)
  have hd := ((hV.const_mul (4 * log 2 + 6)).const_add (i5C2AngularW2 s)).sub (hR.mul hL)
  have he : i5C2AngOffBase s = fun x =>
      i5C2AngularW2 s + (4 * log 2 + 6) * x -
        (4 * (x + (p * x)⁻¹)) * log (1 + p * x ^ 2) := by
    funext x
    unfold i5C2AngOffBase p
    rw [one_div]
  rw [he]
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.add_apply]
  change 4 * log 2 + 6 -
    (4 * (1 + -p / (p * v) ^ 2) * log (1 + p * v ^ 2) +
      (4 * (v + (p * v)⁻¹)) * (p * (2 * v) / (1 + p * v ^ 2))) =
    4 * log 2 - 2 + (-4 + 4 / (p * v ^ 2)) * log (1 + p * v ^ 2)
  have hP : 0 < 1 + p * v ^ 2 := by positivity
  field_simp [hp.ne', hv.ne', hP.ne']
  ring

private theorem tendsto_i5C2AngOffBase_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (i5C2AngOffBase s) (𝓝[>] 0) (𝓝 (i5C2AngularW2 s)) := by
  have hp : 0 < s ^ 2 := sq_pos_of_pos hs
  have hq : Tendsto (fun v : ℝ => s ^ 2 * v ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (i5C2_tendsto_sq_zero.mono_right nhdsWithin_le_nhds).const_mul (s ^ 2)
      simpa only [mul_zero] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hp (sq_pos_of_pos hx)
  have hL := i5C2_tendsto_log_one_add_div.comp hq
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hL' := (hL.mul hv)
  have hL'' := (hL.mul ((hq.mono_right nhdsWithin_le_nhds).mul hv))
  have ht := (((hv.const_mul (4 * log 2 + 6)).const_add (i5C2AngularW2 s)).sub
    ((hL'.add hL'').const_mul 4))
  simp only [mul_zero, add_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  unfold i5C2AngOffBase
  simp only [Function.comp_def]
  field_simp [hp.ne', hx.ne']
  ring

private theorem hasDerivAt_i5C2AngImagPair {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2Pole) :
    HasDerivAt (i5C2AngImagPair s a)
      (kernel s a v * (log (1 + s ^ 2 * v ^ 2) : ℂ)) v := by
  have h := (hasDerivAt_iterated_cons hs hv a [.posImag]).add
    (hasDerivAt_iterated_cons hs hv a [.negImag])
  rw [← mul_add, iterated_imagPair_log hs hv] at h
  exact h

private theorem i5C2_AngOff_coefficients {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    s * i5C2AngularA s (s * v) = s ^ 2 / (1 + s ^ 2 * v) + 1 / (v - 1) ∧
    s * i5C2AngularB s (s * v) = -1 + 1 / (1 + s ^ 2 * v) - 1 / (v - 1) := by
  have hs0 := hs.1
  have hv0 := hv.1
  have hv1 := hv.2
  have h0 : s - s * v ≠ 0 := by
    rw [show s - s * v = s * (1 - v) by ring]
    exact mul_ne_zero hs0.ne' (sub_pos.mpr hv1).ne'
  have h1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv1.ne
  have h2 : (1 : ℝ) + s ^ 2 * v ≠ 0 := by positivity
  have he : 1 + s * v * s = 1 + s ^ 2 * v := by ring
  constructor <;> simp only [i5C2AngularA, i5C2AngularB, he] <;> field_simp [h0, h1, h2] <;> ring

private theorem kernel_negInv_eq {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    kernel s .negInv v = ((s ^ 2 / (1 + s ^ 2 * v) : ℝ) : ℂ) := by
  rw [kernel, position, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_inj]
  have h : 0 < 1 + s ^ 2 * v := by positivity
  rw [show v - -(s ^ 2)⁻¹ = (1 + s ^ 2 * v) / s ^ 2 by
    field_simp
    ring, inv_div]

private theorem hasDerivAt_i5C2AngularOffDiagonal {s v : ℝ} (hs : s ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) :
    HasDerivAt (i5C2AngularOffDiagonal s)
      ((2 * (s * i5C2AngularA s (s * v) * (i5C2AngularJ s (s * v) + i5C2AngularW s) +
        s * i5C2AngularB s (s * v) * (i5C2AngularJ (s * v) (s * v) + i5C2AngularW (s * v))) : ℝ)
        : ℂ) v := by
  let C := ((1 + s ^ 2) / s ^ 2 : ℝ)
  have h0 := (hasDerivAt_i5C2AngOffBase hs.1 hv.1).ofReal_comp
  have hN := hasDerivAt_iterated_cons hs hv .negInv []
  have hU := hasDerivAt_iterated_cons hs hv .one []
  rw [iterated_nil, mul_one] at hN hU
  have h1 := hN.const_mul ((4 * log 2 * C : ℝ) : ℂ)
  have h2 := (((hasDerivAt_iterated_cons hs hv .negInv [.negInv]).add
    (hasDerivAt_iterated_cons hs hv .one [.negInv])).add
    ((hN.add hU).const_mul (log (1 + s ^ 2) : ℂ))).const_mul ((2 * C : ℝ) : ℂ)
  have h3 := ((hasDerivAt_i5C2AngImagPair hs hv .negInv).sub
    (hasDerivAt_i5C2AngImagPair hs hv .one)).const_mul ((4 * C : ℝ) : ℂ)
  have h4 := (hasDerivAt_i5C2AngImagPair hs hv .zero).const_mul
    ((4 * (1 / s ^ 2 - 1) : ℝ) : ℂ)
  have h := ((((h0.sub h1).add h2).add h3).add h4)
  refine h.congr_deriv ?_
  obtain ⟨hA, hB⟩ := i5C2_AngOff_coefficients hs hv
  rw [hA, hB, iterated_negInv_log hs hv, kernel_negInv_eq hs.1 hv.1]
  have hK0 : kernel s .zero v = (v⁻¹ : ℝ) := by
    rw [kernel, position, sub_zero, Complex.ofReal_inv]
  have hK1 : kernel s .one v = (((v - 1)⁻¹ : ℝ) : ℂ) := by
    rw [kernel, position, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hK0, hK1]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_inj]
  unfold i5C2AngularJ i5C2AngularW C
  have hs0 := hs.1
  have hv0 := hv.1
  have hv1 := hv.2
  have hp : 1 + s ^ 2 * v ≠ 0 := by positivity
  rw [show s * (s * v) = s ^ 2 * v by ring, show (s * v) ^ 2 = s ^ 2 * v ^ 2 by ring]
  field_simp [hs0.ne', hv0.ne', sub_ne_zero.mpr hv1.ne, hp]
  ring

private theorem tendsto_i5C2AngImagPair_zero {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2Pole) :
    Tendsto (i5C2AngImagPair s a) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_iterated_zero hs (w := [a, .posImag]) (by simp [shadow])).add
    (tendsto_iterated_zero hs (w := [a, .negImag]) (by simp [shadow]))
  change Tendsto (fun x => iterated s [a, .posImag] x + iterated s [a, .negImag] x) _ _
  simpa only [add_zero] using h

private theorem tendsto_i5C2AngularOffDiagonal_zero {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Tendsto (i5C2AngularOffDiagonal s) (𝓝[>] 0) (𝓝 (i5C2AngularW2 s : ℂ)) := by
  let C := ((1 + s ^ 2) / s ^ 2 : ℝ)
  have h0 := Filter.tendsto_ofReal_iff.2 (tendsto_i5C2AngOffBase_zero hs.1)
  have hN := tendsto_iterated_zero hs (w := [.negInv]) (by decide)
  have hU := tendsto_iterated_zero hs (w := [.one]) (by decide)
  have h1 := hN.const_mul ((4 * log 2 * C : ℝ) : ℂ)
  have h2 := (((tendsto_iterated_zero hs (w := [.negInv, .negInv]) (by decide)).add
    (tendsto_iterated_zero hs (w := [.one, .negInv]) (by decide))).add
    ((hN.add hU).const_mul (log (1 + s ^ 2) : ℂ))).const_mul ((2 * C : ℝ) : ℂ)
  have h3 := ((tendsto_i5C2AngImagPair_zero hs .negInv).sub
    (tendsto_i5C2AngImagPair_zero hs .one)).const_mul ((4 * C : ℝ) : ℂ)
  have h4 := (tendsto_i5C2AngImagPair_zero hs .zero).const_mul ((4 * (1 / s ^ 2 - 1) : ℝ) : ℂ)
  have h := ((((h0.sub h1).add h2).add h3).add h4)
  simp only [mul_zero, sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [] with x
  rfl

theorem i5C2_angularCorrection_offDiagonal {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2AngularCorrection s (s * v) : ℂ) = i5C2AngularOffDiagonal s v := by
  have hscale : Tendsto (fun v : ℝ => s * v) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using h.const_mul s
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hs.1 hx
  have h0 := Filter.tendsto_ofReal_iff.2 ((tendsto_i5C2AngularCorrection_zero hs).comp hscale)
  apply i5C2_eq_of_deriv_eq_of_tendsto_zero _ h0 (tendsto_i5C2AngularOffDiagonal_zero hs) hv
  intro x hx
  have hx' : s * x ∈ Ioo 0 s := ⟨mul_pos hs.1 hx.1, by nlinarith [mul_pos hs.1 (sub_pos.mpr hx.2)]⟩
  have h := ((hasDerivAt_i5C2AngularCorrection hs hx').comp x (h := fun y => s * y)
    ((hasDerivAt_id' x).const_mul s)).ofReal_comp
  refine ⟨_, ?_, hasDerivAt_i5C2AngularOffDiagonal hs hx⟩
  exact h.congr_deriv (by rw [Complex.ofReal_inj]; ring)

end QED.ThreeLoopD
