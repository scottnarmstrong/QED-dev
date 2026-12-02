/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardExteriorIntegral
public import Mathlib.Analysis.Matrix.Normed
import QED.GradedProof.X0NsTerm

/-! # Fixed-regulator integrability of each differentiated box at one flavour -/

public section

open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop QED.ChainProof.SetALinkV QED.GradedProof.X0
open QED.TwoLoop.Bridge (electronNumerator propDenom)
open QED.OneLoop (electronPropagator)

/-- Use the scalar propagator on the two slots adjacent to a contracted current in a remainder. -/
@[expose] noncomputable def sdMaskedPropagator (M ε : ℝ) (scalar : Bool)
    (k : Fin 4 → ℝ) : SetDSpinMatrix :=
  (propDenom M ε k)⁻¹ • (if scalar then 1 else electronNumerator M k)

private theorem sd_masked_false (M ε : ℝ) (k : Fin 4 → ℝ) :
    sdMaskedPropagator M ε false k = electronPropagator M ε k := rfl

/-- The gap word allowing scalar inverse denominators on designated fermion slots. -/
@[expose] noncomputable def sdMaskedWord (M ε : ℝ) (H : Fin 4 → SetDSpinMatrix)
    (mask : Fin 4 → Bool) (gap : Fin 3) (L a b q : Fin 4 → ℝ) : ℂ :=
  sdSlotTrace H (fun i => sdMaskedPropagator M ε (mask i) (sdSlotMomentum gap L a b q i))

private noncomputable def sdMaskedPropDerivative (M ε : ℝ) (scalar : Bool)
    (k v : Fin 4 → ℝ) : SetDSpinMatrix :=
  -(propDenom M ε k)⁻¹ • (if scalar then 0 else Dirac.slash v) -
    (((2 * Minkowski.dot k v : ℝ) : ℂ) * ((propDenom M ε k)⁻¹) ^ 2) •
      (if scalar then 1 else electronNumerator M k)

private theorem sd_hasDerivAt_maskedPropagator (M ε : ℝ) (hε : 0 < ε) (scalar : Bool)
    (p v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => sdMaskedPropagator M ε scalar (p + t • v))
      (sdMaskedPropDerivative M ε scalar p v) 0 := by
  cases scalar
  · simpa only [sd_masked_false, sdMaskedPropDerivative, Bool.false_eq_true, ite_false,
      sdPropDerivative, zero_smul, add_zero] using sd_hasDerivAt_propagator M ε hε p v 0
  · have hD := (sd_hasDerivAt_denom M ε p v 0).inv
      (QED.TwoLoop.Bridge.propDenom_ne_zero hε.ne' (p + (0 : ℝ) • v))
    change HasDerivAt (fun t : ℝ => (propDenom M ε (p + t • v))⁻¹ • (1 : SetDSpinMatrix)) _ _
    refine (hD.smul_const (1 : SetDSpinMatrix)).congr_deriv ?_
    simp [sdMaskedPropDerivative, div_eq_mul_inv, inv_pow, neg_smul]

private theorem sd_hasDerivAt_maskedWord (M ε : ℝ) (hε : 0 < ε)
    (H : Fin 4 → SetDSpinMatrix) (mask : Fin 4 → Bool) (gap : Fin 3) (L a b q v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => sdMaskedWord M ε H mask gap L a b (q + t • v))
      (∑ i : Fin 4, sdSlotTrace H (Function.update
        (fun j => sdMaskedPropagator M ε (mask j) (sdSlotMomentum gap L a b q j)) i
        (if (sdSlots gap i).2 then
          sdMaskedPropDerivative M ε (mask i) (sdSlotMomentum gap L a b q i) v else 0))) 0 := by
  let S (t : ℝ) (j : Fin 4) :=
    sdMaskedPropagator M ε (mask j) (sdSlotMomentum gap L a b (q + t • v) j)
  let S' (i : Fin 4) := if (sdSlots gap i).2 then
    sdMaskedPropDerivative M ε (mask i) (sdSlotMomentum gap L a b q i) v else 0
  have hd (i : Fin 4) : HasDerivAt (fun t => S t i) (S' i) 0 := by
    by_cases h : (sdSlots gap i).2
    · have he (t : ℝ) :
          sdSlotMomentum gap L a b (q + t • v) i = sdSlotMomentum gap L a b q i + t • v := by
        simp [sdSlotMomentum, h, add_assoc]
      simpa only [S, S', he, h, ite_true] using
        sd_hasDerivAt_maskedPropagator M ε hε (mask i) (sdSlotMomentum gap L a b q i) v
    · have he (t : ℝ) :
          sdSlotMomentum gap L a b (q + t • v) i = sdSlotMomentum gap L a b q i := by
        simp [sdSlotMomentum, h]
      have h' : S' i = 0 := by simp [S', h]
      rw [h', show (fun t => S t i) =
        (fun _ => sdMaskedPropagator M ε (mask i) (sdSlotMomentum gap L a b q i)) from
          funext fun _ => congrArg (sdMaskedPropagator M ε (mask i)) (he _)]
      exact hasDerivAt_const _ _
  simpa only [sdMaskedWord, S, S', zero_smul, add_zero] using sd_hasDerivAt_slotTrace H S S' 0 hd

/-- Differentiate the masked gap word at a fixed current matrix. -/
theorem sd_differentiableAt_maskedWord (M ε : ℝ) (hε : 0 < ε)
    (H : Fin 4 → SetDSpinMatrix) (mask : Fin 4 → Bool) (gap : Fin 3) (L a b q v : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => sdMaskedWord M ε H mask gap L a b (q + t • v)) 0 :=
  (sd_hasDerivAt_maskedWord M ε hε H mask gap L a b q v).differentiableAt

private noncomputable def sdBoxTermNumerator (M : ℝ) (v : Fin 4 → ℝ)
    (mask : Fin 4 → Bool) (bump : Bool) (j i : Fin 4) (k : Fin 4 → ℝ) : SetDSpinMatrix :=
  if i = j then
    if bump then (-((2 * Minkowski.dot k v : ℝ) : ℂ)) •
      (if mask i then 1 else electronNumerator M k)
    else -(if mask i then 0 else Dirac.slash v)
  else if mask i then 1 else electronNumerator M k

private def sdBoxTermMasses (M : ℝ) (bump : Bool) (j i : Fin 4) : List ℝ :=
  if i = j ∧ bump then [M, M] else [M]

private def sdBoxTermDegrees (bump : Bool) (j i : Fin 4) : ℕ :=
  if i = j then if bump then 2 else 0 else 1

private theorem sd_mixed_dot_affPoly (v : Fin 4 → ℝ) :
    AffPoly 1 (fun k => ((Minkowski.dot k v : ℝ) : ℂ)) := by
  refine affPoly_of_affine ⟨0, fun μ => (Minkowski.lower v μ : ℂ), fun k => ?_⟩
  rw [Minkowski.dot_comm, Minkowski.dot_eq_sum_lower]
  push_cast
  ring

private theorem sd_masked_num_affPoly (M : ℝ) (mask : Bool) (r s : Fin 4) :
    AffPoly 1 (fun k => (if mask then 1 else electronNumerator M k) r s) := by
  cases mask
  · exact affPoly_of_affine (electronNumerator_affine M r s)
  · exact AffPoly.const' 1 ((1 : SetDSpinMatrix) r s)

private theorem sd_box_numer_affPoly (M : ℝ) (v : Fin 4 → ℝ) (mask : Fin 4 → Bool)
    (bump : Bool) (j i r s : Fin 4) :
    AffPoly (sdBoxTermDegrees bump j i) (fun k => sdBoxTermNumerator M v mask bump j i k r s) := by
  by_cases h : i = j
  · cases bump
    · simpa [sdBoxTermDegrees, sdBoxTermNumerator, h] using
        AffPoly.const ((-(if mask i then 0 else Dirac.slash v)) r s)
    · simp only [sdBoxTermDegrees, h, ite_true]
      have hdot := (sd_mixed_dot_affPoly v).const_mul (-2)
      have hn := sd_masked_num_affPoly M (mask i) r s
      refine (congrArg (AffPoly 2) (funext fun k => ?_)).mp (hdot.mul hn)
      simp [sdBoxTermNumerator, h, Matrix.smul_apply]
  · simpa [sdBoxTermDegrees, sdBoxTermNumerator, h] using sd_masked_num_affPoly M (mask i) r s

private theorem sd_box_exponent (M : ℝ) (bump : Bool) (j i : Fin 4) :
    2 * (sdBoxTermMasses M bump j i).length - sdBoxTermDegrees bump j i =
      if i = j then 2 else 1 := by
  cases bump <;> by_cases h : i = j <;> simp [sdBoxTermMasses, sdBoxTermDegrees, h]

private theorem sd_box_count : ∀ (gap : Fin 3) (j : Fin 4) (c : Fin 6),
    (![5, 4, 5, 0, 0, 0] : Fin 6 → ℕ) c +
      (∑ i : Fin 4, if ((sdSlots gap i).1).natAdd 3 = c then (if i = j then 2 else 1) else 0) =
      (sdWardBase + sdWardAdd gap 1 + sdWardAdd (sdSlots gap j).1 1) c := by decide +kernel

/-- Convert the canonical row notation back to the momenta in the gap trace. -/
theorem sd_box_rowMomentum (o : Bool) (gap : Fin 3) (q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 4) :
    rowMom3 (sdWardRows o ((sdSlots gap i).1.natAdd 3))
      (if (sdSlots gap i).2 then q else 0) ℓ =
      sdSlotMomentum gap (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q i := by
  cases o <;> fin_cases gap <;> fin_cases i <;>
    simp [rowMom3, sdWardRows, sdSlotMomentum, sdSlots, Fin.sum_univ_three] <;> abel

private theorem sd_joint_boxTerm (P : Params) (hε : 0 < P.ε) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (gap : Fin 3) (j : Fin 4) (bump : Bool)
    (H : Fin 4 → SetDSpinMatrix) (mask : Fin 4 → Bool) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P m p q ℓ u α β *
      sdSlotTrace H (fun i =>
        let k := sdSlotMomentum gap (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q i
        dProd P.ε (sdBoxTermMasses M bump j i) k • sdBoxTermNumerator M v mask bump j i k) := by
  have hd (i : Fin 4) :
      sdBoxTermDegrees bump j i ≤ 2 * (sdBoxTermMasses M bump j i).length := by
    cases bump <;> by_cases h : i = j <;> simp [sdBoxTermMasses, sdBoxTermDegrees, h]
  have hc := sd_basis_derivative o gap (sdSlots gap j).1
  have h := sd_joint_exterior_word P hε m p q u α β 1 o (fun i => (sdSlots gap i).1)
    (fun i => if (sdSlots gap i).2 then q else 0) (sdBoxTermMasses M bump j)
    (sdBoxTermDegrees bump j) H (sdBoxTermNumerator M v mask bump j)
    (sd_box_numer_affPoly M v mask bump j) hd
    (by simpa only [sd_box_exponent, sd_box_count] using hc)
  simpa only [one_mul, sd_box_rowMomentum] using h

private theorem sd_slotTrace_update_add (H S : Fin 4 → SetDSpinMatrix)
    (j : Fin 4) (V W : SetDSpinMatrix) :
    sdSlotTrace H (Function.update S j (V + W)) =
      sdSlotTrace H (Function.update S j V) + sdSlotTrace H (Function.update S j W) := by
  fin_cases j <;>
    simp [sdSlotTrace, Function.update, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

private theorem sd_slotTrace_update_zero (H S : Fin 4 → SetDSpinMatrix) (j : Fin 4) :
    sdSlotTrace H (Function.update S j 0) = 0 := by
  fin_cases j <;>
    simp [sdSlotTrace, Function.update]

/-- The anchored box derivative is integrable with any of its slots masked. -/
theorem sd_joint_deriv_maskedWord (P : Params) (hε : 0 < P.ε) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (gap : Fin 3)
    (H : Fin 4 → SetDSpinMatrix) (mask : Fin 4 → Bool) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P m p q ℓ u α β *
      deriv (fun t : ℝ => sdMaskedWord M P.ε H mask gap (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 := by
  let k (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 4) :=
    sdSlotMomentum gap (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q i
  let S ℓ i := sdMaskedPropagator M P.ε (mask i) (k ℓ i)
  simp only [(sd_hasDerivAt_maskedWord M P.ε hε H mask gap _ _ _ q v).deriv, Finset.mul_sum]
  change jointEnergyFirstIntegrable 3 fun ℓ => ∑ j : Fin 4, sdExterior P m p q ℓ u α β *
    sdSlotTrace H (Function.update (S ℓ) j
      (if (sdSlots gap j).2 then sdMaskedPropDerivative M P.ε (mask j) (k ℓ j) v else 0))
  refine jointEnergyFirstIntegrable_sum' Finset.univ fun j _ => ?_
  by_cases hj : (sdSlots gap j).2
  · simp only [hj, ite_true]
    have h₀ := sd_joint_boxTerm P hε m M p q v u α β o gap j false H mask
    have h₁ := sd_joint_boxTerm P hε m M p q v u α β o gap j true H mask
    refine (congrArg _ (funext fun ℓ => ?_)).mp
      (QED.TwoLoop.ClassIntegrable.jointEnergyFirstIntegrable_add h₀ h₁)
    let T (b : Bool) (i : Fin 4) :=
      dProd P.ε (sdBoxTermMasses M b j i) (k ℓ i) • sdBoxTermNumerator M v mask b j i (k ℓ i)
    change sdExterior P m p q ℓ u α β * sdSlotTrace H (T false) +
      sdExterior P m p q ℓ u α β * sdSlotTrace H (T true) = _
    have ht (b : Bool) : T b = Function.update (S ℓ) j (T b j) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp
      · simp [T, S, sdBoxTermMasses, sdBoxTermNumerator, hi,
          sdMaskedPropagator, dProd_cons, dProd_nil]
    rw [ht false, ht true, ← mul_add, ← sd_slotTrace_update_add]
    congr 2
    cases hm : mask j <;>
      simp [T, sdBoxTermMasses, sdBoxTermNumerator, sdMaskedPropDerivative, hm,
        dProd_cons, dProd_nil, pow_two, smul_smul, neg_smul, smul_neg, sub_eq_add_neg, mul_comm]
  · simpa only [hj, Bool.false_eq_true, ite_false, sd_slotTrace_update_zero, mul_zero] using
      (jointEnergyFirstIntegrable_zero_fun' (L := 3))

/-- The gap word is integrable when one of the propagator numerators is scalar. -/
theorem sd_joint_maskedWord (P : Params) (hε : 0 < P.ε) (m M : ℝ) (p q : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (gap : Fin 3)
    (H : Fin 4 → SetDSpinMatrix) (mask : Fin 4 → Bool) (j : Fin 4) (hj : mask j = true) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P m p q ℓ u α β *
      sdMaskedWord M P.ε H mask gap (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q := by
  let ms := sdBoxTermMasses M false j
  let d := sdBoxTermDegrees false j
  let N (i : Fin 4) (k : Fin 4 → ℝ) : SetDSpinMatrix :=
    if mask i then 1 else electronNumerator M k
  have hN (i r s : Fin 4) : AffPoly (d i) (fun k => N i k r s) := by
    by_cases h : i = j
    · subst i
      simpa [d, N, sdBoxTermDegrees, hj] using AffPoly.const ((1 : SetDSpinMatrix) r s)
    · simpa [d, N, sdBoxTermDegrees, h] using sd_masked_num_affPoly M (mask i) r s
  have hd (i : Fin 4) : d i ≤ 2 * (ms i).length := by
    by_cases h : i = j <;> simp [d, ms, sdBoxTermDegrees, sdBoxTermMasses, h]
  have hc := sd_basis_derivative o gap (sdSlots gap j).1
  have h := sd_joint_exterior_word P hε m p q u α β 1 o (fun i => (sdSlots gap i).1)
    (fun i => if (sdSlots gap i).2 then q else 0) ms d H N hN hd
    (by simpa only [ms, d, sd_box_exponent, sd_box_count] using hc)
  refine (congrArg _ (funext fun ℓ => ?_)).mp h
  simp only [one_mul, sd_box_rowMomentum, sdMaskedWord]
  congr 2
  funext i
  have hm : ms i = [M] := by simp [ms, sdBoxTermMasses]
  rw [hm, dProd_cons, dProd_nil, mul_one]
  rfl

/-- Every gap term of the corrected derivative prescription is integrable at a single mass. -/
theorem sd_joint_deriv_anchoredBox (P : Params) (hε : 0 < P.ε) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (gap : Fin 3) (A B C G : SetDSpinMatrix) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P m p q ℓ u α β *
      deriv (fun t : ℝ => sdAnchoredBox M P.ε A B C G (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v) gap) 0 := by
  simpa only [sdMaskedWord, sd_masked_false, ← sd_anchoredBox_eq_slotTrace] using
    sd_joint_deriv_maskedWord P hε m M p q v u α β o gap (sdSlotGammas A B C G gap) (fun _ => false)

end QED.ChainProof.SetDNest

end
