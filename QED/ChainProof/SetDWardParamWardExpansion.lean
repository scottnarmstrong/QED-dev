/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamGapWord
public import QED.ChainProof.SetDWardKernel
import QED.ChainProof.SetDNestAnchor

/-! # The anchored Ward derivative and remainder in parametric words -/

public section

open Complex
open QED.WickModel (Params)
open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

/-- The gap's spin matrices, with the two independent photons in either cyclic order. -/
@[expose] def sdParamGammas (o : Bool) (g : Fin 3) (u : Fin 3 → Fin 4)
    (G : SetDSpinMatrix) : Fin 4 → SetDSpinMatrix :=
  sdSlotGammas (Dirac.gamma (u (if o then 1 else 0)))
    (Dirac.gamma (u (if o then 0 else 1))) (Dirac.gamma (u 2)) G g

/-- Both product-rule terms at each varying slot of a gap. -/
@[expose] noncomputable def sdParamDerivGapKernel (o : Bool) (g : Fin 3)
    (mγ Λ m M ε : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix)
    (α β : Fin 4) (K : ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
    sdParamGapKernel o g mγ Λ m M ε p q v masked (some bump) j ℓ u
      (sdParamGammas o g u G) α β K

/-- Both product-rule limits at each varying slot of a gap. -/
@[expose] noncomputable def sdParamDerivGapValue (o : Bool) (g : Fin 3)
    (mγ Λ m M : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) (α β : Fin 4) (K : ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
    sdParamGapValue o g mγ Λ m M p q v masked (some bump) j u
      (sdParamGammas o g u G) α β K

private theorem sd_paramExterior_deriv_gap (P : Params) (hε : 0 < P.ε)
    (m M : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (o : Bool) (g : Fin 3)
    (G : SetDSpinMatrix) (α β : Fin 4) (K : ℂ) :
    K * sdExterior P m p q ℓ u α β *
      deriv (fun t : ℝ => sdMaskedWord M P.ε (sdParamGammas o g u G) (sdParamMask masked g)
        g (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 =
      sdParamDerivGapKernel o g P.mγ P.Λ m M P.ε p q v masked ℓ u G α β K := by
  rw [sd_maskedWord_deriv_eq_paramSlots M P.ε hε]
  unfold sdParamDerivGapKernel
  simp only [Finset.sum_filter, Fintype.sum_bool, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (sdSlots g j).2
  · simp only [hj, ↓reduceIte, mul_add]
    rw [add_comm]
    congr 1 <;> exact sd_exterior_paramGap_eq_kernel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [hj, Bool.false_eq_true, ite_false, mul_zero]

private theorem sd_maskFalse_word (M ε : ℝ) (A B C G : SetDSpinMatrix)
    (L a b q : Fin 4 → ℝ) (g : Fin 3) :
    sdMaskedWord M ε (sdSlotGammas A B C G g) (sdParamMask false g) g L a b q =
      sdAnchoredBox M ε A B C G L a b q g := by
  rw [sd_anchoredBox_eq_slotTrace]
  rfl

private theorem sd_paramAnchoredBoxes_deriv (M ε : ℝ) (hε : 0 < ε)
    (A B C G : SetDSpinMatrix) (L a b q v : Fin 4 → ℝ) :
    deriv (fun t : ℝ => sdAnchoredBoxes M ε A B C G L a b (q + t • v)) 0 =
      ∑ g : Fin 3, deriv (fun t : ℝ => sdMaskedWord M ε (sdSlotGammas A B C G g)
        (sdParamMask false g) g L a b (q + t • v)) 0 := by
  simp only [← sd_sum_anchoredBox, ← sd_maskFalse_word]
  exact (HasDerivAt.fun_sum fun g _ =>
    (sd_differentiableAt_maskedWord M ε hε _ _ g L a b q v).hasDerivAt).deriv

/-- The per-flavour box derivative in all momentum-conserving orientations and slots. -/
theorem sd_exterior_wardBoxesDeriv_eq_param (P : Params) (hε : 0 < P.ε)
    (m M : ℝ) (p q v : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) (α β : Fin 4) (K : ℂ) :
    K * sdExterior P m p q ℓ u α β * sdWardBoxesDeriv M P.ε q v ℓ u G =
      ∑ o : Bool, ∑ g : Fin 3,
        sdParamDerivGapKernel o g P.mγ P.Λ m M P.ε p q v false ℓ u G α β K := by
  simp only [sdWardBoxesDeriv, sdOrientations, sd_paramAnchoredBoxes_deriv M P.ε hε,
    Fintype.sum_bool, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    exact sd_paramExterior_deriv_gap P hε m M p q v false ℓ u true g G α β K
  · refine Finset.sum_congr rfl fun g _ => ?_
    exact sd_paramExterior_deriv_gap P hε m M p q v false ℓ u false g G α β K

private noncomputable def sdParamRemainderGap (M ε : ℝ) (A B C G : SetDSpinMatrix)
    (g : Fin 3) (L a b q : Fin 4 → ℝ) : ℂ :=
  sdMaskedWord M ε (sdSlotGammas A B C G g) (sdParamMask true g) g L a b q

private theorem sd_paramAnchoredRemainder_sum (M ε : ℝ) (A B C : SetDSpinMatrix)
    (L a b q : Fin 4 → ℝ) :
    sdAnchoredRemainder M ε A B C L a b q =
      ∑ g : Fin 3, sdParamRemainderGap M ε A B C (Dirac.slash q) g L a b q := by
  let S := QED.OneLoop.electronPropagator M ε
  have hp (p : Fin 4 → ℝ) : sdMaskedPropagator M ε false p = S p := rfl
  have hd (p : Fin 4 → ℝ) : sdMaskedPropagator M ε true p =
      (QED.TwoLoop.Bridge.propDenom M ε p)⁻¹ • (1 : SetDSpinMatrix) := rfl
  simp [sdAnchoredRemainder, sdGapWords, sdTriangleWord, Fin.sum_univ_three,
    sdParamRemainderGap, sdMaskedWord, sdSlotTrace, sdSlotGammas, sdParamMask,
    sdSlotMomentum, sdSlots, add_comm, hp, hd, S, Matrix.mul_assoc,
    Matrix.trace_smul, smul_eq_mul, mul_inv_rev]
  ring

private theorem sd_paramRemainderGap_add_smul (M ε : ℝ) (A B C G H : SetDSpinMatrix) (z : ℂ)
    (g : Fin 3) (L a b q : Fin 4 → ℝ) :
    sdParamRemainderGap M ε A B C (G + z • H) g L a b q =
      sdParamRemainderGap M ε A B C G g L a b q +
        z * sdParamRemainderGap M ε A B C H g L a b q := by
  fin_cases g <;>
    simp [sdParamRemainderGap, sdMaskedWord, sdSlotTrace, sdSlotGammas, Matrix.mul_add,
      Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

private theorem sd_paramRemainderGap_hasDerivAt (M ε : ℝ) (hε : 0 < ε)
    (A B C : SetDSpinMatrix) (g : Fin 3) (L a b q v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => sdParamRemainderGap M ε A B C (Dirac.slash (q + t • v)) g L a b
        (q + t • v))
      (deriv (fun t : ℝ => sdParamRemainderGap M ε A B C (Dirac.slash q) g L a b (q + t • v)) 0 +
        sdParamRemainderGap M ε A B C (Dirac.slash v) g L a b q) 0 := by
  let F (t : ℝ) := sdParamRemainderGap M ε A B C (Dirac.slash q) g L a b (q + t • v)
  let G (t : ℝ) := sdParamRemainderGap M ε A B C (Dirac.slash v) g L a b (q + t • v)
  have hF : DifferentiableAt ℝ F 0 :=
    sd_differentiableAt_maskedWord M ε hε _ _ g L a b q v
  have hG : DifferentiableAt ℝ G 0 :=
    sd_differentiableAt_maskedWord M ε hε _ _ g L a b q v
  have hg : HasDerivAt (fun t : ℝ => (t : ℂ) * G t) (G 0) 0 := by
    change HasDerivAt (fun t : ℝ => t • G t) (G 0) 0
    exact ((hasDerivAt_id (0 : ℝ)).smul hG.hasDerivAt).congr_deriv (by simp)
  have h := hF.hasDerivAt.fun_add hg
  simpa only [F, G, Dirac.slash_add, Dirac.slash_smul, sd_paramRemainderGap_add_smul,
    zero_smul, add_zero] using h

private theorem sd_paramAnchoredRemainder_deriv (M ε : ℝ) (hε : 0 < ε)
    (A B C : SetDSpinMatrix) (L a b q v : Fin 4 → ℝ) :
    deriv (fun t : ℝ => sdAnchoredRemainder M ε A B C L a b (q + t • v)) 0 =
      ∑ g : Fin 3, (deriv (fun t : ℝ => sdParamRemainderGap M ε A B C (Dirac.slash q) g L a b
          (q + t • v)) 0 + sdParamRemainderGap M ε A B C (Dirac.slash v) g L a b q) := by
  simp only [sd_paramAnchoredRemainder_sum]
  exact (HasDerivAt.fun_sum fun g _ => sd_paramRemainderGap_hasDerivAt M ε hε A B C g
    L a b q v).deriv

private theorem sd_paramExterior_remainder_gap (P : Params) (hε : 0 < P.ε)
    (m M : ℝ) (p q v : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (o : Bool) (g : Fin 3) (α β : Fin 4) (K : ℂ) :
    let A := Dirac.gamma (u (if o then 1 else 0))
    let B := Dirac.gamma (u (if o then 0 else 1))
    let C := Dirac.gamma (u 2)
    let L := ℓ 2
    let a := ℓ (if o then 1 else 0)
    let b := ℓ (if o then 0 else 1)
    K * sdExterior P m p q ℓ u α β *
      (deriv (fun t : ℝ => sdParamRemainderGap M P.ε A B C (Dirac.slash q) g L a b
        (q + t • v)) 0 + sdParamRemainderGap M P.ε A B C (Dirac.slash v) g L a b q) =
      sdParamDerivGapKernel o g P.mγ P.Λ m M P.ε p q v true ℓ u (Dirac.slash q) α β K +
        sdParamGapKernel o g P.mγ P.Λ m M P.ε p q v true none 0 ℓ u
          (sdParamGammas o g u (Dirac.slash v)) α β K := by
  dsimp only
  rw [mul_add]
  congr 1
  · exact sd_paramExterior_deriv_gap P hε m M p q v true ℓ u o g (Dirac.slash q) α β K
  · unfold sdParamRemainderGap
    rw [sd_maskedWord_eq_paramCurrent M P.ε _ _ _ _ v _ _ _ 0]
    exact sd_exterior_paramGap_eq_kernel P o g m M p q v true none 0 ℓ u
      (sdParamGammas o g u (Dirac.slash v)) α β K

/-- The regulator remainder consists of masked propagator derivatives and the current derivative. -/
theorem sd_exterior_wardRemainderDeriv_eq_param (P : Params) (hε : 0 < P.ε)
    (m M : ℝ) (p q v : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (K : ℂ) :
    K * sdExterior P m p q ℓ u α β * sdWardRemainderDeriv M P.ε q v ℓ u =
      ∑ o : Bool, ∑ g : Fin 3,
        (sdParamDerivGapKernel o g P.mγ P.Λ m M P.ε p q v true ℓ u (Dirac.slash q) α β K +
          sdParamGapKernel o g P.mγ P.Λ m M P.ε p q v true none 0 ℓ u
            (sdParamGammas o g u (Dirac.slash v)) α β K) := by
  simp only [sdWardRemainderDeriv, sdOrientations, sd_paramAnchoredRemainder_deriv M P.ε hε,
    Fintype.sum_bool, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    have h := sd_paramExterior_remainder_gap P hε m M p q v ℓ u true g α β K
    simpa only [mul_add, ↓reduceIte] using h
  · refine Finset.sum_congr rfl fun g _ => ?_
    have h := sd_paramExterior_remainder_gap P hε m M p q v ℓ u false g α β K
    simpa only [mul_add, Bool.false_eq_true, ite_false] using h

end QED.ChainProof.SetDWard

end
