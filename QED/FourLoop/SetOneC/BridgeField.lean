/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeSides

/-!
# The root on the closed triangle

On the closed triangle `0 ≤ a`, `0 ≤ d`, `a + d ≤ 1` the root `rootA K (a, d) L` is a smooth
function of both weights, also on the edges. The file has its algebraic relations, its partial
derivatives, and the theorem of Gauss for the triangle in the form that is used later
(`integral_div_tri`).
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The closed triangle. -/
def closedTri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem tri_subset : ksUTri ⊆ closedTri := fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem isCompact_closedTri : IsCompact closedTri := by
  have h : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩

theorem integrableOn_tri_of_continuousOn {F : ℝ × ℝ → ℝ} (h : ContinuousOn F closedTri) :
    IntegrableOn F ksUTri :=
  (h.integrableOn_compact isCompact_closedTri).mono_set tri_subset

/-- The derivative of the root of `Y q² - D q + L = 0` in a parameter. -/
theorem hasDerivAt_quadRoot {D Y : ℝ → ℝ} {D' Y' x L : ℝ} (hD : HasDerivAt D D' x)
    (hY : HasDerivAt Y Y' x) (h1 : 0 < D x) (h2 : 0 < D x ^ 2 - 4 * Y x * L) :
    HasDerivAt (fun x => 2 * L / (D x + √(D x ^ 2 - 4 * Y x * L)))
      (2 * L / (D x + √(D x ^ 2 - 4 * Y x * L)) *
        (Y' * (2 * L / (D x + √(D x ^ 2 - 4 * Y x * L))) - D') / √(D x ^ 2 - 4 * Y x * L)) x := by
  have hg := Real.sqrt_pos.2 h2
  have dg := (((hD.fun_pow 2).fun_sub ((hY.const_mul 4).mul_const L)).sqrt h2.ne')
  refine ((hasDerivAt_const x (2 * L)).fun_div (hD.fun_add dg) (by positivity)).congr_deriv ?_
  generalize √(D x ^ 2 - 4 * Y x * L) = g at hg ⊢
  have h3 : D x + g ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp
  ring

section Tri

variable {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d ≤ 1)
include hK hL ha hd had

theorem den_pos : 1 ≤ coefN d K + a * (1 - a) * L := by
  have h1 : 0 ≤ 1 - a := by linarith
  have h2 : 0 ≤ 1 - d := by linarith
  unfold coefN
  have : 0 ≤ d * (1 - d) * K + a * (1 - a) * L := by positivity
  linarith

theorem disc_pos : 0 < (coefN d K + a * (1 - a) * L) ^ 2 - 4 * (K * (a * d) ^ 2) * L := by
  have h1 : 0 ≤ 1 - a := by linarith
  have h2 : 0 ≤ 1 - d := by linarith
  have h3 : a * d ≤ (1 - d) * (1 - a) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ a * d * (K * L))
  have h5 : 0 ≤ d * (1 - d) * K := by positivity
  have h6 : 0 ≤ a * (1 - a) * L := by positivity
  unfold coefN
  nlinarith [sq_nonneg (d * (1 - d) * K - a * (1 - a) * L)]

theorem gapA_pos : 0 < gapA K (a, d) L := Real.sqrt_pos.2 (disc_pos hK hL ha hd had)

theorem rootA_pos : 0 < rootA K (a, d) L := by
  have h1 := den_pos hK hL ha hd had
  have h2 := gapA_pos hK hL ha hd had
  exact div_pos (by linarith) (by unfold gapA at h2; simp only at h2 ⊢; linarith)

theorem rootA_eq : K * (a * d * rootA K (a, d) L) ^ 2 -
    (1 + d * (1 - d) * K + a * (1 - a) * L) * rootA K (a, d) L + L = 0 := by
  have h1 := den_pos hK hL ha hd had
  have h2 := gapA_pos hK hL ha hd had
  have h3 : gapA K (a, d) L ^ 2 = _ := Real.sq_sqrt (disc_pos hK hL ha hd had).le
  have e : rootA K (a, d) L = 2 * L / (coefN d K + a * (1 - a) * L + gapA K (a, d) L) := rfl
  have e' : 1 + d * (1 - d) * K = coefN d K := by unfold coefN; ring
  rw [e, e']
  generalize gapA K (a, d) L = g at *
  generalize coefN d K + a * (1 - a) * L = D at *
  have h4 : D + g ≠ 0 := by linarith
  simp only at h3
  field_simp
  linear_combination L * h3

theorem rootA_mul_gapA : rootA K (a, d) L * gapA K (a, d) L =
    L - K * (a * d * rootA K (a, d) L) ^ 2 := by
  have h1 := den_pos hK hL ha hd had
  have h2 := gapA_pos hK hL ha hd had
  have h0 := rootA_eq hK hL ha hd had
  have e : rootA K (a, d) L = 2 * L / (coefN d K + a * (1 - a) * L + gapA K (a, d) L) := rfl
  have e' : 1 + d * (1 - d) * K = coefN d K := by unfold coefN; ring
  have h5 : rootA K (a, d) L * (coefN d K + a * (1 - a) * L + gapA K (a, d) L) = 2 * L := by
    rw [e]
    exact div_mul_cancel₀ _ (by linarith)
  rw [e'] at h0
  linear_combination h5 + h0

theorem minus_pos : 0 < L - K * (a * d * rootA K (a, d) L) ^ 2 := by
  rw [← rootA_mul_gapA hK hL ha hd had]
  exact mul_pos (rootA_pos hK hL ha hd had) (gapA_pos hK hL ha hd had)

omit hK ha hd had in
theorem plus_pos (hK : 0 ≤ K) (t : ℝ) : 0 < L + K * t ^ 2 := by positivity

/-- The derivative of the root in the first weight. -/
theorem hasDerivAt_rootA_fst : HasDerivAt (fun a => rootA K (a, d) L)
    (rootA K (a, d) L ^ 2 * (2 * K * a * d ^ 2 * rootA K (a, d) L - (1 - 2 * a) * L) /
      (L - K * (a * d * rootA K (a, d) L) ^ 2)) a := by
  have h1 := den_pos hK hL ha hd had
  have h2 := gapA_pos hK hL ha hd had
  have h3 := rootA_pos hK hL ha hd had
  have i := hasDerivAt_id' a
  have dD : HasDerivAt (fun a => coefN d K + a * (1 - a) * L) ((1 - 2 * a) * L) a :=
    (((i.fun_mul (i.const_sub 1)).mul_const L).const_add _).congr_deriv (by ring)
  have dY : HasDerivAt (fun a => K * (a * d) ^ 2) (2 * K * a * d ^ 2) a :=
    (((i.mul_const d).fun_pow 2).const_mul K).congr_deriv (by simp; ring)
  refine (hasDerivAt_quadRoot (L := L) dD dY (by linarith)
    (disc_pos hK hL ha hd had)).congr_deriv ?_
  rw [← rootA_mul_gapA hK hL ha hd had]
  change rootA K (a, d) L * (2 * K * a * d ^ 2 * rootA K (a, d) L - (1 - 2 * a) * L) /
    gapA K (a, d) L = _
  field_simp

/-- The derivative of the root in the second weight. -/
theorem hasDerivAt_rootA_snd : HasDerivAt (fun d => rootA K (a, d) L)
    (rootA K (a, d) L ^ 2 * (2 * K * a ^ 2 * d * rootA K (a, d) L - (1 - 2 * d) * K) /
      (L - K * (a * d * rootA K (a, d) L) ^ 2)) d := by
  have h1 := den_pos hK hL ha hd had
  have h2 := gapA_pos hK hL ha hd had
  have h3 := rootA_pos hK hL ha hd had
  have i := hasDerivAt_id' d
  have dD : HasDerivAt (fun d => coefN d K + a * (1 - a) * L) ((1 - 2 * d) * K) d := by
    unfold coefN
    exact ((((i.fun_mul (i.const_sub 1)).mul_const K).const_add 1).add_const _).congr_deriv
      (by ring)
  have dY : HasDerivAt (fun d => K * (a * d) ^ 2) (2 * K * a ^ 2 * d) d :=
    (((i.const_mul a).fun_pow 2).const_mul K).congr_deriv (by simp; ring)
  refine (hasDerivAt_quadRoot (L := L) dD dY (by linarith)
    (disc_pos hK hL ha hd had)).congr_deriv ?_
  rw [← rootA_mul_gapA hK hL ha hd had]
  change rootA K (a, d) L * (2 * K * a ^ 2 * d * rootA K (a, d) L - (1 - 2 * d) * K) /
    gapA K (a, d) L = _
  field_simp

end Tri

theorem continuousOn_rootA {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L) :
    ContinuousOn (fun p => rootA K p L) closedTri := by
  unfold rootA root gap coefN
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  have h1 := den_pos hK hL hp.1 hp.2.1 hp.2.2
  have h2 := gapA_pos hK hL hp.1 hp.2.1 hp.2.2
  unfold gapA gap coefN at h2
  unfold coefN at h1
  simp only at h1 h2
  linarith

theorem continuousOn_gapA {K L : ℝ} : ContinuousOn (fun p => gapA K p L) closedTri := by
  unfold gapA gap coefN
  fun_prop

/-! ### The theorem of Gauss on the triangle -/

/-- The integral over the triangle with the second variable outside. -/
theorem integral_tri' {F : ℝ × ℝ → ℝ} (h : IntegrableOn F ksUTri) :
    ∫ p in ksUTri, F p = ∫ d in Ioo (0 : ℝ) 1, ∫ a in Ioo (0 : ℝ) (1 - d), F (a, d) := by
  have mp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hs : (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ⁻¹' ksUTri = ksUTri := by
    ext p
    change (0 < p.2 ∧ 0 < p.1 ∧ p.2 + p.1 < 1) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩
  have e := mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F ksUTri
  have i := (mp.integrableOn_comp_preimage
    MeasurableEquiv.prodComm.measurableEmbedding (f := F) (s := ksUTri)).2 h
  rw [hs] at e i
  exact e.symm.trans (integral_tri i)

/-- **The theorem of Gauss for the closed triangle.** -/
theorem integral_div_tri {P Q P' Q' : ℝ → ℝ → ℝ}
    (hP : ∀ a d, 0 ≤ a → 0 ≤ d → a + d ≤ 1 → HasDerivAt (fun a => P a d) (P' a d) a)
    (hQ : ∀ a d, 0 ≤ a → 0 ≤ d → a + d ≤ 1 → HasDerivAt (fun d => Q a d) (Q' a d) d)
    (cP : ContinuousOn (fun p : ℝ × ℝ => P' p.1 p.2) closedTri)
    (cQ : ContinuousOn (fun p : ℝ × ℝ => Q' p.1 p.2) closedTri) :
    ∫ p in ksUTri, (P' p.1 p.2 + Q' p.1 p.2) =
      (∫ x in Ioo (0 : ℝ) 1, (P (1 - x) x - P 0 x)) +
        ∫ x in Ioo (0 : ℝ) 1, (Q x (1 - x) - Q x 0) := by
  have iP := integrableOn_tri_of_continuousOn cP
  have iQ := integrableOn_tri_of_continuousOn cQ
  rw [integral_add iP iQ, integral_tri' iP, integral_tri iQ]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun d hd => ?_
    have h1 : 0 ≤ 1 - d := by linarith [hd.2]
    simp only
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => P a d) (fun a ha => ?_) ?_
    · rw [uIcc_of_le h1] at ha
      exact hP a d ha.1 hd.1.le (by linarith [ha.2])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h1]
      exact cP.comp (f := fun a => (a, d)) (by fun_prop) fun a ha =>
        ⟨ha.1, hd.1.le, by simp only; linarith [ha.2]⟩
  · refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
    have h1 : 0 ≤ 1 - a := by linarith [ha.2]
    simp only
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun d => Q a d) (fun d hd => ?_) ?_
    · rw [uIcc_of_le h1] at hd
      exact hQ a d ha.1.le hd.1 (by linarith [hd.2])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h1]
      exact cQ.comp (f := fun d => (a, d)) (by fun_prop) fun d hd =>
        ⟨ha.1.le, hd.1, by simp only; linarith [hd.2]⟩

end

end QED.FourLoop.DressedLoop.Bridge

end
