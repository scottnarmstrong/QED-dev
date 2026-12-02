/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonIBP
public import QED.ThreeLoopE.SetEMastersI3LogMoment
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Both photon integrations for the logarithmic I₃ density

The compact second photon integral reduces to a fixed linear combination
of affine logarithmic moments and one boundary dilogarithm.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD

namespace QED.ThreeLoopE

private noncomputable def i3eAffineValue (P : ℝ × ℝ) (r : ℝ) : ℝ := P.1 + P.2 * r

private noncomputable def i3eMixedLog (P Q : ℝ × ℝ) (r : ℝ) : ℝ :=
  r * log (i3eAffineValue P r) * (Q.2 / i3eAffineValue Q r)

private noncomputable def i3eMixedValue (P Q : ℝ × ℝ) : ℝ :=
  i3eWeightedLogMoment P.1 P.2 Q.1 Q.2

private theorem i3e_affine_endpoint_pos {P : ℝ × ℝ} (h0 : 0 < P.1) (h1 : 0 < P.1 + P.2)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < i3eAffineValue P r := by
  rcases eq_or_lt_of_le hr.1 with h | h
  · simpa only [i3eAffineValue, ← h, mul_zero, add_zero] using h0
  · have hb := add_pos_of_nonneg_of_pos (mul_nonneg h0.le (sub_nonneg.mpr hr.2)) (mul_pos h1 h)
    convert hb using 1
    unfold i3eAffineValue
    ring

private theorem i3e_integrable_mixed_log (P Q : ℝ × ℝ)
    (p0 : 0 ≤ P.1) (p1 : 0 < P.1 + P.2)
    (qpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < i3eAffineValue Q r) :
    IntegrableOn (i3eMixedLog P Q) (Ioo (0 : ℝ) 1) := by
  have cq : Continuous (i3eAffineValue Q) := by unfold i3eAffineValue; fun_prop
  have ci : ContinuousOn (fun r : ℝ => Q.2 / i3eAffineValue Q r) (Icc 0 1) :=
    continuousOn_const.div cq.continuousOn (fun r hr => (qpos r hr).ne')
  suffices cp : ContinuousOn (fun r => r * log (i3eAffineValue P r)) (Icc (0 : ℝ) 1) from
    (cp.mul ci).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rcases eq_or_lt_of_le p0 with h | h
  · have hp : 0 < P.2 := by simpa only [← h, zero_add] using p1
    apply (continuous_mul_log.continuousOn.add
      (continuous_id.continuousOn.mul_const (log P.2))).congr
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h' | h'
    · simp [← h']
    · simp only [i3eAffineValue, ← h, zero_add, log_mul hp.ne' h'.ne', Pi.add_apply, id_eq]
      ring
  · have cp : Continuous (i3eAffineValue P) := by unfold i3eAffineValue; fun_prop
    exact continuous_id.continuousOn.mul
      (cp.continuousOn.log (fun r hr => (i3e_affine_endpoint_pos h p1 r hr).ne'))

private noncomputable def i3ePhotonFactors (c e1 e3 : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  let δ := i3VDel c e1 e3
  let j := δ / e1
  ( (j, c + e3 - j),
    ((c + e1) * j, δ - (c + e1) * j),
    (j, c + e3 - j + e3 ^ 2),
    ((c + e1 + e1 ^ 2) * j, (1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j) )

/-- The result of both photon integrations at fixed bubble and electron parameters. -/
@[expose] noncomputable def i3eAfterPhotons (c e1 e3 : ℝ) : ℝ :=
  let δ := i3VDel c e1 e3
  let j := δ / e1
  let A := (j, c + e3 - j)
  let B := ((c + e1) * j, δ - (c + e1) * j)
  let C := (j, c + e3 - j + e3 ^ 2)
  let D := ((c + e1 + e1 ^ 2) * j, (1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j)
  let R : ℝ × ℝ := (0, 1)
  let M := fun (P Q : ℝ × ℝ) => i3eWeightedLogMoment P.1 P.2 Q.1 Q.2
  let L := fun (P : ℝ × ℝ) => i3eLogMoment P.1 P.2
  (i3eCompactPhoton c e1 e3 1 -
    (3 * M A A + M B A + (-3) * M C A + (-1) * M R A
    + (-4) * M B B + 3 * M D B + M R B + (-4) * M A C
    + 4 * M C C + (-1) * M D C + M R C + 4 * M B D
    + (-3) * M D D + (-1) * M R D
      - (L A + L D - L C - L B))) / (δ * e1)

private theorem integral_i3e_residual_value {c e1 e3 : ℝ} (hc : 0 < c) (he1 : 0 < e1)
    (he3 : 0 < e3) :
    let T := i3ePhotonFactors c e1 e3
    let A := T.1
    let B := T.2.1
    let C := T.2.2.1
    let D := T.2.2.2
    let R : ℝ × ℝ := (0, 1)
    let M := i3eMixedValue
    let L := fun (P : ℝ × ℝ) => i3eLogMoment P.1 P.2
    ∫ r in Ioo (0 : ℝ) 1, i3ePhotonResidual c e1 e3 r =
      3 * M A A + M B A + (-3) * M C A + (-1) * M R A
    + (-4) * M B B + 3 * M D B + M R B + (-4) * M A C
    + 4 * M C C + (-1) * M D C + M R C + 4 * M B D
    + (-3) * M D D + (-1) * M R D
      - (L A + L D - L C - L B) := by
  intro T A B C D R M L
  let δ := i3VDel c e1 e3
  let j := δ / e1
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hj : 0 < j := div_pos hδ he1
  have hA0 : 0 < A.1 := hj
  have hB0 : 0 < B.1 := by change 0 < (c + e1) * j; positivity
  have hC0 : 0 < C.1 := hj
  have hD0 : 0 < D.1 := by change 0 < (c + e1 + e1 ^ 2) * j; positivity
  have hA1 : 0 < A.1 + A.2 := by change 0 < j + (c + e3 - j); linarith
  have hB1 : 0 < B.1 + B.2 := by
    change 0 < (c + e1) * j + (δ - (c + e1) * j)
    linarith
  have hC1 : 0 < C.1 + C.2 := by
    change 0 < j + (c + e3 - j + e3 ^ 2)
    linarith [sq_nonneg e3]
  have hD1 : 0 < D.1 + D.2 := by
    change 0 < (c + e1 + e1 ^ 2) * j +
      ((1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j)
    linarith [mul_pos (show 0 < 1 + e1 + e3 by positivity) hδ]
  have hA := i3e_affine_endpoint_pos hA0 hA1
  have hB := i3e_affine_endpoint_pos hB0 hB1
  have hC := i3e_affine_endpoint_pos hC0 hC1
  have hD := i3e_affine_endpoint_pos hD0 hD1
  have hR (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : 0 < i3eAffineValue R r := by
    change 0 < 0 + 1 * r
    simpa only [one_mul, zero_add] using hr.1
  let f := i3eMixedLog
  let l := fun (P : ℝ × ℝ) r => log (i3eAffineValue P r)
  have he (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      i3ePhotonResidual c e1 e3 r =
        3 * f A A r + f B A r + (-3) * f C A r + (-1) * f R A r
    + (-4) * f B B r + 3 * f D B r + f R B r + (-4) * f A C r
    + 4 * f C C r + (-1) * f D C r + f R C r + 4 * f B D r
    + (-3) * f D D r + (-1) * f R D r
        - (l A r + l D r - l C r - l B r) := by
    have hc' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have ha := hA r hc'
    have hb := hB r hc'
    have hc := hC r hc'
    have hd := hD r hc'
    have hα : i3eAffineValue A r = j * (1 - r) + (c + e3) * r := by
      change j + (c + e3 - j) * r = _
      ring
    have hβ : i3eAffineValue B r = (c + e1) * (j * (1 - r)) + δ * r := by
      change (c + e1) * j + (δ - (c + e1) * j) * r = _
      ring
    have hγ : i3eAffineValue C r = i3eAffineValue A r + e3 ^ 2 * r := by
      change j + (c + e3 - j + e3 ^ 2) * r = j + (c + e3 - j) * r + e3 ^ 2 * r
      ring
    have hη : i3eAffineValue D r = (c + e1 + e1 ^ 2) * (j * (1 - r)) + (1 + e1 + e3) * δ * r := by
      change (c + e1 + e1 ^ 2) * j +
        ((1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j) * r = _
      ring
    have hρ : i3eAffineValue R r = r := by change 0 + 1 * r = r; ring
    unfold i3ePhotonResidual
    dsimp only
    change _ = _
    rw [← hα, ← hβ, ← hγ, ← hη]
    simp only [f, i3eMixedLog, l, hρ]
    rw [← show A.2 = c + e3 - j from rfl,
      ← show B.2 = δ - (c + e1) * j from rfl,
      ← show C.2 = A.2 + e3 ^ 2 from rfl,
      ← show D.2 = (1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j from rfl]
    rw [log_div (mul_pos ha hd).ne' (mul_pos hc hb).ne', log_mul ha.ne' hd.ne',
      log_mul hc.ne' hb.ne']
    ring
  have hint (P Q : ℝ × ℝ) (p0 : 0 ≤ P.1) (p1 : 0 < P.1 + P.2)
      (hq : ∀ r ∈ Icc (0 : ℝ) 1, 0 < i3eAffineValue Q r) :
      Integrable (f P Q) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    i3e_integrable_mixed_log P Q p0 p1 hq
  have hlog (P : ℝ × ℝ) (hp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < i3eAffineValue P r) :
      Integrable (l P) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hc : Continuous (i3eAffineValue P) := by unfold i3eAffineValue; fun_prop
    exact (hc.continuousOn.log (fun r hr => (hp r hr).ne')).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have ieval (P Q : ℝ × ℝ) (p0 : 0 ≤ P.1)
      (hp : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < i3eAffineValue P r)
      (hq : ∀ r ∈ Icc (0 : ℝ) 1, 0 < i3eAffineValue Q r) :
      ∫ r in Ioo (0 : ℝ) 1, f P Q r = M P Q :=
    integral_i3e_weighted_log_moment p0 hp hq
  have leval (P : ℝ × ℝ) (p0 : 0 ≤ P.1)
      (hp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < i3eAffineValue P r) :
      ∫ r in Ioo (0 : ℝ) 1, l P r = L P :=
    integral_i3e_log_moment p0 (fun r hr => hp r ⟨hr.1.le, hr.2⟩)
  have hR0 : 0 ≤ R.1 := le_rfl
  have hR1 : 0 < R.1 + R.2 := by change (0 : ℝ) < 0 + 1; norm_num
  have iAA := hint A A hA0.le hA1 hA
  have iBA := hint B A hB0.le hB1 hA
  have iCA := hint C A hC0.le hC1 hA
  have iRA := hint R A hR0 hR1 hA
  have iBB := hint B B hB0.le hB1 hB
  have iDB := hint D B hD0.le hD1 hB
  have iRB := hint R B hR0 hR1 hB
  have iAC := hint A C hA0.le hA1 hC
  have iCC := hint C C hC0.le hC1 hC
  have iDC := hint D C hD0.le hD1 hC
  have iRC := hint R C hR0 hR1 hC
  have iBD := hint B D hB0.le hB1 hD
  have iDD := hint D D hD0.le hD1 hD
  have iRD := hint R D hR0 hR1 hD
  have ilA := hlog A hA
  have ilB := hlog B hB
  have ilC := hlog C hC
  have ilD := hlog D hD
  rw [setIntegral_congr_fun measurableSet_Ioo he]
  simp (disch := fun_prop) only
    [integral_add, integral_sub, integral_const_mul,
     ieval R A hR0 hR hA, ieval R B hR0 hR hB, ieval R C hR0 hR hC, ieval R D hR0 hR hD,
     ieval A A hA0.le (fun r hr => hA r ⟨hr.1.le, hr.2⟩) hA,
     ieval B A hB0.le (fun r hr => hB r ⟨hr.1.le, hr.2⟩) hA,
     ieval C A hC0.le (fun r hr => hC r ⟨hr.1.le, hr.2⟩) hA,
     ieval B B hB0.le (fun r hr => hB r ⟨hr.1.le, hr.2⟩) hB,
     ieval D B hD0.le (fun r hr => hD r ⟨hr.1.le, hr.2⟩) hB,
     ieval A C hA0.le (fun r hr => hA r ⟨hr.1.le, hr.2⟩) hC,
     ieval C C hC0.le (fun r hr => hC r ⟨hr.1.le, hr.2⟩) hC,
     ieval D C hD0.le (fun r hr => hD r ⟨hr.1.le, hr.2⟩) hC,
     ieval B D hB0.le (fun r hr => hB r ⟨hr.1.le, hr.2⟩) hD,
     ieval D D hD0.le (fun r hr => hD r ⟨hr.1.le, hr.2⟩) hD,
     leval A hA0.le hA, leval B hB0.le hB, leval C hC0.le hC, leval D hD0.le hD]

/-- Exact evaluation of the second photon slice. -/
theorem integral_i3e_photon_d3 {c e1 e3 : ℝ} (hc : 0 < c) (he1 : 0 < e1) (he3 : 0 < e3) :
    ∫ d3 in Ioi (0 : ℝ), i3eAfterFirstPhoton c e1 d3 e3 = i3eAfterPhotons c e1 e3 := by
  rw [integral_i3e_photon_d3_compact hc he1 he3, integral_i3eCompactPhoton_eq_parts hc he1 he3,
    integral_i3e_residual_value hc he1 he3]
  rfl

/-- The I₃ derivative after evaluation of the two photon slices. -/
theorem deriv_i3FInt_zero_eq_electron_integral :
    deriv i3FInt 0 = ((∫ x in Ioo (0 : ℝ) 1, ∫ e1 in Ioi (0 : ℝ), ∫ e3 in Ioi (0 : ℝ),
      i3eAfterPhotons (x * (1 - x)) e1 e3) : ℝ) := by
  rw [deriv_i3FInt_zero_eq_photon_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun e1 he1 => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun e3 he3 => ?_
  exact integral_i3e_photon_d3 (mul_pos hx.1 (sub_pos.mpr hx.2)) he1 he3

/-- The normalized dotted integral has half the remaining electron and bubble integral. -/
theorem deriv_setDI3F_zero_eq_electron_integral :
    deriv setDI3F 0 = ((∫ x in Ioo (0 : ℝ) 1, ∫ e1 in Ioi (0 : ℝ), ∫ e3 in Ioi (0 : ℝ),
      i3eAfterPhotons (x * (1 - x)) e1 e3) : ℝ) / 2 := by
  rw [deriv_setDI3F_zero_eq_half, deriv_i3FInt_zero_eq_electron_integral]

end QED.ThreeLoopE
