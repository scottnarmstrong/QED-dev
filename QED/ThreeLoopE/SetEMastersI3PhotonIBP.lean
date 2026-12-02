/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonParts
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integration by parts for the second photon integral

Multiplication by r removes the endpoint singularity of the primitive.
The residual contains only continuous logarithm-over-affine expressions,
with r log r at the endpoint.
-/

public section

open Real Set MeasureTheory QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The logarithmic remainder in the second photon integral. -/
@[expose] noncomputable def i3ePhotonResidual (c e1 e3 r : ℝ) : ℝ :=
  let δ := i3VDel c e1 e3
  let j := δ / e1
  let g := j * (1 - r)
  let A := g + (c + e3) * r
  let B := (c + e1) * g + δ * r
  let C := A + e3 ^ 2 * r
  let D := (c + e1 + e1 ^ 2) * g + (1 + e1 + e3) * δ * r
  ((3 * log A + log B - 3 * log C) * r - r * log r) * ((c + e3 - j) / A) +
    ((-4 * log B + 3 * log D) * r + r * log r) * ((δ - (c + e1) * j) / B) +
    ((-4 * log A + 4 * log C - log D) * r + r * log r) * ((c + e3 - j + e3 ^ 2) / C) +
    ((4 * log B - 3 * log D) * r - r * log r) *
      (((1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j) / D) -
    log (A * D / (C * B))

/-- The compact photon integral has a boundary dilogarithm and logarithmic remainder. -/
theorem integral_i3eCompactPhoton_eq_parts {c e1 e3 : ℝ} (hc : 0 < c) (he1 : 0 < e1)
    (he3 : 0 < e3) :
    ∫ r in Ioo (0 : ℝ) 1, i3eCompactPhoton c e1 e3 r =
      i3eCompactPhoton c e1 e3 1 - ∫ r in Ioo (0 : ℝ) 1, i3ePhotonResidual c e1 e3 r := by
  let δ := i3VDel c e1 e3
  let j := δ / e1
  let g := fun r : ℝ => j * (1 - r)
  let A := fun r : ℝ => g r + (c + e3) * r
  let B := fun r : ℝ => (c + e1) * g r + δ * r
  let C := fun r : ℝ => A r + e3 ^ 2 * r
  let D := fun r : ℝ => (c + e1 + e1 ^ 2) * g r + (1 + e1 + e3) * δ * r
  let H := i3eCompactPhoton c e1 e3
  let W := i3ePhotonResidual c e1 e3
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hj : 0 < j := div_pos hδ he1
  have pa {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      0 < a * (1 - r) + b * r := by
    rcases eq_or_lt_of_le hr.1 with h | h
    · simpa only [← h, sub_zero, mul_one, mul_zero, add_zero] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sub_nonneg.mpr hr.2)) (mul_pos hb h)
  have pA (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < A r :=
    pa hj (add_pos hc he3) r hr
  have pB (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < B r := by
    unfold B g
    rw [← mul_assoc]
    exact pa (by positivity) hδ r hr
  have pC (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < C r :=
    add_pos_of_pos_of_nonneg (pA r hr) (mul_nonneg (sq_nonneg _) hr.1)
  have pD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < D r := by
    unfold D g
    rw [← mul_assoc]
    exact pa (by positivity) (by positivity) r hr
  have hdet (r : ℝ) : A r * D r - C r * B r = δ ^ 2 := by
    dsimp [A, B, C, D, g, j, δ, i3VDel]
    field_simp [he1.ne']
    ring
  have cA : Continuous A := by unfold A g; fun_prop
  have cB : Continuous B := by unfold B g; fun_prop
  have cC : Continuous C := by unfold C A g; fun_prop
  have cD : Continuous D := by unfold D g; fun_prop
  have cLA := cA.continuousOn.log (fun r hr => (pA r hr).ne')
  have cLB := cB.continuousOn.log (fun r hr => (pB r hr).ne')
  have cLC := cC.continuousOn.log (fun r hr => (pC r hr).ne')
  have cLD := cD.continuousOn.log (fun r hr => (pD r hr).ne')
  let E := fun r => log (A r * D r / (C r * B r))
  have cE : ContinuousOn E (Icc 0 1) :=
    ((cA.mul cD).continuousOn.div (cC.mul cB).continuousOn
      (fun r hr => (mul_pos (pC r hr) (pB r hr)).ne')).log
      (fun r hr => (div_pos (mul_pos (pA r hr) (pD r hr)) (mul_pos (pC r hr) (pB r hr))).ne')
  have cW : ContinuousOn W (Icc (0 : ℝ) 1) := by
    have cp (b : ℝ) (P : ℝ → ℝ) (hP : Continuous P)
        (hp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < P r) :
        ContinuousOn (fun r => b / P r) (Icc (0 : ℝ) 1) :=
      continuousOn_const.div hP.continuousOn (fun r hr => (hp r hr).ne')
    have tA := cp (c + e3 - j) A cA pA
    have tB := cp (δ - (c + e1) * j) B cB pB
    have tC := cp (c + e3 - j + e3 ^ 2) C cC pC
    have tD := cp ((1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j) D cD pD
    have tR := continuous_mul_log.continuousOn (s := Icc (0 : ℝ) 1)
    have tI := continuous_id.continuousOn (s := Icc (0 : ℝ) 1)
    have wA := (((cLA.const_mul 3).add cLB).sub (cLC.const_mul 3)).mul tI |>.sub tR |>.mul tA
    have wB := (((cLB.const_mul (-4)).add (cLD.const_mul 3)).mul tI).add tR |>.mul tB
    have wC := ((((cLA.const_mul (-4)).add (cLC.const_mul 4)).sub cLD).mul tI).add tR |>.mul tC
    have wD := (((cLB.const_mul 4).sub (cLD.const_mul 3)).mul tI).sub tR |>.mul tD
    exact (((wA.add wB).add wC).add wD).sub cE
  let G := fun r => Li₂ (δ ^ 2 / (A r * D r)) +
    E r * (2 * log (A r / C r) + 2 * log (B r) - log (D r))
  have cG : ContinuousOn G (Icc 0 1) := by
    have hpoly : ContinuousOn (fun r => Li₂ (δ ^ 2 / (A r * D r))) (Icc (0 : ℝ) 1) := by
      apply continuousOn_Li₂.comp
      · exact continuousOn_const.div (cA.mul cD).continuousOn
          (fun r hr => (mul_pos (pA r hr) (pD r hr)).ne')
      · intro r hr
        have hpos := div_pos (sq_pos_of_pos hδ) (mul_pos (pA r hr) (pD r hr))
        refine ⟨by linarith, (div_le_one (mul_pos (pA r hr) (pD r hr))).mpr ?_⟩
        rw [← hdet r]
        linarith [mul_pos (pC r hr) (pB r hr)]
    have hlog := (cA.continuousOn.div cC.continuousOn (fun r hr => (pC r hr).ne')).log
      (fun r hr => (div_pos (pA r hr) (pC r hr)).ne')
    exact hpoly.add (cE.mul (((hlog.const_mul 2).add (cLB.const_mul 2)).sub cLD))
  have hG (r : ℝ) : H r = G r - E r * log r := by
    unfold H G E i3eCompactPhoton A B C D g j δ
    ring
  have hW : IntervalIntegrable W volume 0 1 := cW.intervalIntegrable_of_Icc zero_le_one
  have hH : IntervalIntegrable H volume 0 1 := by
    rw [show H = (fun r => G r - E r * log r) from funext hG]
    have hlog : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at cE
    simpa only [mul_comm] using (cG.intervalIntegrable_of_Icc zero_le_one).sub
      (hlog.mul_continuousOn cE)
  have hcont : ContinuousOn (fun r => r * H r) (Icc 0 1) := by
    convert (continuous_id.continuousOn.mul cG).sub (cE.mul continuous_mul_log.continuousOn)
      using 1
    funext r
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq, hG]
    ring
  have hderiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r => r * H r) (H r + W r) r := by
    have h := (hasDerivAt_id r).mul (hasDerivAt_i3eCompactPhoton hc he1 he3 hr)
    refine h.congr_deriv ?_
    have hr0 := hr.1.ne'
    dsimp only [W, i3ePhotonResidual, id_eq, one_mul]
    field_simp [hr0]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (hH.add hW)
  rw [intervalIntegral.integral_add hH hW, one_mul, zero_mul, sub_zero] at hFTC
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hFTC
  exact eq_sub_of_add_eq hFTC

end QED.ThreeLoopE
