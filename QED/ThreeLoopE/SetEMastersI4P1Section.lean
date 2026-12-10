/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OU
public import QED.ThreeLoopE.SetEMastersI4P2TauValue

/-!
# Set (e), master I₄: a common section for the linear and quadratic coefficients

The linear bracket from `QED/ThreeLoopE/SetEMastersI4P1STau.lean` can be written
in the same form as the quadratic bracket. The affine and radial changes of
variables then use the same section for both moments.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- The antiderivative of the first photon moment in the bounded section. -/
noncomputable def i4P1SectionPrim (Z x : ℝ) : ℝ :=
  Z * x - i4P2LogPrim x + i4P2LogPrim (1 - x)

/-- The first photon moment integrated over a bounded section. -/
noncomputable def i4P1SectionValue (A r lo hi : ℝ) : ℝ :=
  let Z := A + 4 + 3 * ((1 - r) / r) * log (1 - r)
  i4P1SectionPrim Z hi - i4P1SectionPrim Z lo

/-- The first moment in the scaled coordinates used for the second moment. -/
noncomputable def i4P1TauSection (a c τ : ℝ) : ℝ :=
  let k := 1 - a
  let N := c + k * τ
  if 0 < k * (a + c) * τ + c ^ 2 then
    ((1 + τ) * (c + τ) * k * N)⁻¹ *
      i4P1SectionValue (log (k * N * (c + τ))) ((c + τ) / (1 + τ))
        (if 0 ≤ τ then 0 else -(k * τ / c))
        (if 0 < a - c - k * τ then N / a else 1)
  else 0

private theorem i4P1_up_prim {a c t : ℝ} (ha : 0 < a) (hk : 0 < 1 - a)
    (hN : 0 < i4TNt a c t) :
    let k := 1 - a
    let N := i4TNt a c t
    let Z := i4TAt c t + log k + log N
    let hi := if 0 < i4TDel a c t then N / a else 1
    i4TUp a c t = (i4P1SectionPrim Z hi - (Z + 1 - log k)) / (k * N) := by
  dsimp only
  unfold i4TUp
  by_cases hd : 0 < i4TDel a c t
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hcomp : 1 - i4TNt a c t / a = i4TDel a c t / a := by
      unfold i4TNt i4TDel
      field_simp
      ring
    unfold i4P1SectionPrim i4P2LogPrim
    rw [hcomp, log_div hN.ne' ha.ne', log_div hd.ne' ha.ne',
      log_div hN.ne' (mul_pos hk ha).ne', log_mul hk.ne' ha.ne']
    have hv : i4TNt a c t + i4TDel a c t = a := by unfold i4TNt i4TDel; ring
    generalize i4TAt c t = A
    generalize log (1 - a) = K
    generalize log (i4TNt a c t) = L
    generalize log (i4TDel a c t) = D
    generalize log a = B
    field_simp
    linear_combination -(A + K + B + 1) * hv
  · rw [ite_eq_right hd, ite_eq_right hd]
    simp only [i4P1SectionPrim, i4P2LogPrim, log_one, mul_one, sub_self, zero_mul,
      add_zero, zero_sub]
    congr 1
    ring

private theorem i4P1_lo_prim {a c t : ℝ} (hc : 0 < c) (hk : 0 < 1 - a)
    (hN : 0 < i4TNt a c t) :
    let k := 1 - a
    let N := i4TNt a c t
    let Z := i4TAt c t + log k + log N
    let lo := if 0 ≤ t then 0 else -(k * t / c)
    i4TLo a c t = (i4P1SectionPrim Z lo - (Z + 1 - log k)) / (k * N) := by
  dsimp only
  unfold i4TLo
  by_cases ht : 0 ≤ t
  · rw [ite_eq_right (not_lt.mpr ht), ite_eq_left ht]
    simp only [i4P1SectionPrim, i4P2LogPrim, mul_zero, zero_mul, sub_zero, log_one,
      one_mul, zero_sub]
    ring
  · rw [ite_eq_left (lt_of_not_ge ht), ite_eq_right ht]
    have e : -((1 - a) * t / c) = (1 - a) * (-t) / c := by ring
    have e' : 1 - (1 - a) * (-t) / c = i4TNt a c t / c := by
      unfold i4TNt
      field_simp
      ring
    have hp : 0 < -t := neg_pos.mpr (lt_of_not_ge ht)
    unfold i4P1SectionPrim i4P2LogPrim
    rw [e, e', log_div (mul_pos hk hp).ne' hc.ne', log_mul hk.ne' hp.ne',
      log_div hN.ne' hc.ne']
    have hv : i4TNt a c t + (1 - a) * (-t) = c := by unfold i4TNt; ring
    generalize i4TAt c t = A
    generalize log (1 - a) = K
    generalize log (i4TNt a c t) = L
    generalize log (-t) = T
    generalize log c = C
    field_simp
    linear_combination (-A - C - 1 + T - L) * hv

/-- The existing linear bracket expressed with the bounded section endpoints. -/
theorem i4TBr_eq_i4P1TauSection {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) (τ : ℝ) :
    i4TBr a c τ = i4P1TauSection a c τ := by
  let k := 1 - a
  let N := i4TNt a c τ
  let r := (c + τ) / (1 + τ)
  have hk : 0 < k := by dsimp [k]; linarith
  by_cases hτ : 0 < k * (a + c) * τ + c ^ 2
  · have h0 : i4OT0 a c ≤ τ := by
      unfold i4OT0
      rw [← neg_div, div_le_iff₀ (mul_pos hk (add_pos ha hc))]
      linarith only [hτ]
    obtain ⟨h1, h2, h3⟩ := i4O_pos ha hc hac h0
    have hN : 0 < N := by
      have h := mul_pos hk h3
      unfold N i4TNt
      rwa [mul_add, mul_div_cancel₀ _ hk.ne', add_comm] at h
    have hct : 0 < c + τ := by simpa only [add_comm] using h2
    have h1t : 0 < 1 + τ := by simpa only [add_comm] using h1
    have hc1 : 0 < 1 - c := by linarith
    have e₁ : 1 - r = (1 - c) / (1 + τ) := by
      dsimp [r]
      field_simp
      ring
    have e₂ : (1 - r) / r = (1 - c) / (c + τ) := by
      rw [e₁]
      dsimp [r]
      field_simp
    have eZ : log (k * N * (c + τ)) + 4 + 3 * ((1 - r) / r) * log (1 - r) =
        i4TAt c τ + log k + log N := by
      unfold i4TAt
      rw [e₂, e₁, log_div hc1.ne' h1t.ne', log_mul (mul_pos hk hN).ne' hct.ne',
        log_mul hk.ne' hN.ne']
      ring
    unfold i4TBr i4P1TauSection
    change (if k * (a + c) * τ + c ^ 2 ≤ 0 then 0 else
        (i4TUp a c τ - i4TLo a c τ) / ((1 + τ) * (c + τ))) =
      (if 0 < k * (a + c) * τ + c ^ 2 then
        ((1 + τ) * (c + τ) * k * N)⁻¹ * i4P1SectionValue (log (k * N * (c + τ))) r
          (if 0 ≤ τ then 0 else -(k * τ / c)) (if 0 < i4TDel a c τ then N / a else 1)
       else 0)
    rw [ite_eq_left hτ, ite_eq_right (not_le.mpr hτ), i4P1SectionValue, eZ,
      i4P1_up_prim ha hk hN, i4P1_lo_prim hc hk hN]
    dsimp only [k, N]
    rw [← sub_div, sub_sub_sub_cancel_right, div_div, div_eq_mul_inv, mul_comm]
    congr 2
    ring
  · unfold i4TBr i4P1TauSection
    rw [ite_eq_left (le_of_not_gt hτ), ite_eq_right hτ]

/-- The first derivative using the section kernel, with integrability on the triangle. -/
theorem i4P1_TauSection :
    (∀ᵐ q ∂(volume.restrict i4STri),
      Integrable (i4P1TauSection q.1 (1 - q.1 - q.2))) ∧
    IntegrableOn (fun q : ℝ × ℝ =>
      ∫ τ, i4P1TauSection q.1 (1 - q.1 - q.2) τ) i4STri ∧
    iteratedDeriv 1 i4PInt 0 =
      ((∫ q in i4STri, ∫ τ, i4P1TauSection q.1 (1 - q.1 - q.2) τ : ℝ) : ℂ) := by
  obtain ⟨hae, hI, hE⟩ := i4P1_Br
  have he : ∀ᵐ q ∂(volume.restrict i4STri),
      i4TBr q.1 (1 - q.1 - q.2) = i4P1TauSection q.1 (1 - q.1 - q.2) := by
    filter_upwards [ae_restrict_mem measurableSet_i4STri] with q hq
    obtain ⟨ha, hb, hab⟩ := hq
    exact funext (i4TBr_eq_i4P1TauSection ha (by linarith) (by linarith))
  refine ⟨?_, hI.congr_fun_ae (he.mono fun _ eq => by dsimp only; rw [eq]), ?_⟩
  · filter_upwards [hae, he] with q hi eq
    rwa [eq] at hi
  · rw [hE]
    exact congrArg Complex.ofReal (integral_congr_ae (he.mono fun _ eq => by dsimp only; rw [eq]))

end QED.ThreeLoopE

end
