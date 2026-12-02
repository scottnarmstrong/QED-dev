/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardBoxIntegral

/-! # The integrable fixed-regulator Ward remainder -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.Bridge (propDenom electronNumerator)
open QED.OneLoop (electronPropagator)

private def sdWardMask (j : Fin 3) (i : Fin 4) : Bool :=
  decide ((sdSlots j i).1 = j)

private def sdWardMaskedSlot (j : Fin 3) : Fin 4 := (![2, 1, 0] : Fin 3 → Fin 4) j

private theorem sd_ward_mask_slot (j : Fin 3) : sdWardMask j (sdWardMaskedSlot j) = true := by
  fin_cases j <;> rfl

private noncomputable def sdRemainderGap (M ε : ℝ) (A B C G : SetDSpinMatrix)
    (j : Fin 3) (L a b q : Fin 4 → ℝ) : ℂ :=
  sdMaskedWord M ε (sdSlotGammas A B C G j) (sdWardMask j) j L a b q

private theorem sd_anchoredRemainder_eq_gaps (M ε : ℝ) (A B C : SetDSpinMatrix)
    (L a b q : Fin 4 → ℝ) :
    sdAnchoredRemainder M ε A B C L a b q =
      ∑ j : Fin 3, sdRemainderGap M ε A B C (Dirac.slash q) j L a b q := by
  have h₀ : L + q = q + L := add_comm _ _
  have h₁ : L - a + q = q + (L - a) := add_comm _ _
  have h₂ : L - a - b + q = q + (L - a - b) := add_comm _ _
  have hp (p : Fin 4 → ℝ) : sdMaskedPropagator M ε false p = electronPropagator M ε p := rfl
  have hd (p : Fin 4 → ℝ) : sdMaskedPropagator M ε true p =
      (propDenom M ε p)⁻¹ • (1 : SetDSpinMatrix) := rfl
  simp [sdAnchoredRemainder, sdGapWords, sdTriangleWord, Fin.sum_univ_three,
    sdRemainderGap, sdMaskedWord, sdSlotTrace, sdSlotGammas, sdWardMask,
    sdSlotMomentum, sdSlots, h₀, h₁, h₂, hp, hd,
    Matrix.mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_inv_rev]
  ring

private theorem sd_remainderGap_add_smul (M ε : ℝ) (A B C G H : SetDSpinMatrix) (z : ℂ)
    (j : Fin 3) (L a b q : Fin 4 → ℝ) :
    sdRemainderGap M ε A B C (G + z • H) j L a b q =
      sdRemainderGap M ε A B C G j L a b q + z * sdRemainderGap M ε A B C H j L a b q := by
  fin_cases j <;>
    simp [sdRemainderGap, sdMaskedWord, sdSlotTrace, sdSlotGammas, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

private theorem sd_hasDerivAt_remainderGap (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix)
    (j : Fin 3) (L a b q v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => sdRemainderGap M ε A B C (Dirac.slash (q + t • v)) j L a b
        (q + t • v))
      (deriv (fun t : ℝ => sdRemainderGap M ε A B C (Dirac.slash q) j L a b (q + t • v)) 0 +
        sdRemainderGap M ε A B C (Dirac.slash v) j L a b q) 0 := by
  let F (t : ℝ) := sdRemainderGap M ε A B C (Dirac.slash q) j L a b (q + t • v)
  let G (t : ℝ) := sdRemainderGap M ε A B C (Dirac.slash v) j L a b (q + t • v)
  have hF : DifferentiableAt ℝ F 0 :=
    sd_differentiableAt_maskedWord M ε hε _ _ j L a b q v
  have hG : DifferentiableAt ℝ G 0 :=
    sd_differentiableAt_maskedWord M ε hε _ _ j L a b q v
  have hg : HasDerivAt (fun t : ℝ => (t : ℂ) * G t) (G 0) 0 := by
    change HasDerivAt (fun t : ℝ => t • G t) (G 0) 0
    exact ((hasDerivAt_id (0 : ℝ)).smul hG.hasDerivAt).congr_deriv (by simp)
  have h := hF.hasDerivAt.fun_add hg
  simpa only [F, G, Dirac.slash_add, Dirac.slash_smul, sd_remainderGap_add_smul,
    zero_smul, add_zero] using h

/-- Differentiate the explicit (iε) remainder after removing the factor (iε). -/
theorem sd_joint_deriv_anchoredRemainder (P : Params) (hε : 0 < P.ε) (m M : ℝ)
    (p q v : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool)
    (A B C : SetDSpinMatrix) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P m p q ℓ u α β *
      deriv (fun t : ℝ => sdAnchoredRemainder M P.ε A B C (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 := by
  have h (ℓ : Fin 3 → Fin 4 → ℝ) :
      deriv (fun t : ℝ => sdAnchoredRemainder M P.ε A B C (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 =
      ∑ j : Fin 3, (deriv (fun t : ℝ => sdRemainderGap M P.ε A B C (Dirac.slash q) j
        (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 +
        sdRemainderGap M P.ε A B C (Dirac.slash v) j (ℓ 2)
          (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q) := by
    simp only [sd_anchoredRemainder_eq_gaps]
    exact (HasDerivAt.fun_sum fun j _ =>
      sd_hasDerivAt_remainderGap M P.ε hε A B C j (ℓ 2) _ _ q v).deriv
  simp only [h, Finset.mul_sum, mul_add]
  refine jointEnergyFirstIntegrable_sum' Finset.univ fun j _ =>
    jointEnergyFirstIntegrable_add ?_ ?_
  · exact sd_joint_deriv_maskedWord P hε m M p q v u α β o j
      (sdSlotGammas A B C (Dirac.slash q) j) (sdWardMask j)
  · exact sd_joint_maskedWord P hε m M p q u α β o j
      (sdSlotGammas A B C (Dirac.slash v) j) (sdWardMask j) (sdWardMaskedSlot j)
      (sd_ward_mask_slot j)

end QED.ChainProof.SetDNest

end
