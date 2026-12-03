/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWordTraceAlgebra
public import QED.ChainProof.SetDWordTraceRouting
public import QED.ThreeLoopD.SetDTraceCovLabelEval

/-!
# Routed insertions of the unit-mass soft kernel

Contract the spin sums, combine the two derivative terms, and rotate the
closed trace to start with the external vertex. The resulting propagator
powers are the P8 insertion label.
-/

public section

namespace QED.ChainProof.SetDWordTrace

open Matrix QED.Dirac QED.ChainProof.SetDNest QED.ChainProof.SetDWard
open QED.TwoLoop.Bridge QED.TwoLoop.PauliZero
open QED.OneLoop (electronPropagator)
open QED.Integration.LoopParam QED.ThreeLoopD.SetDTrace

private abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

/-- The order of the open numerator in the model's matrix word. -/
@[expose] noncomputable def sdWordTraceOpen (x y : Fin 4 → ℂ) (a : Fin 3 → Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  gamma (a 0) * sdUnitNumerator (sdUnitRestMomentum - x) *
    gamma (a 1) * sdUnitNumerator (sdUnitRestMomentum - x - y) * gamma (a 2)

private def wordMomentum (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    Fin 4 → ℝ :=
  lineMomentum (sdParamAlpha o g) (sdParamOffsets g (restMomentum 1) 0) i ℓ

private theorem open_momentum (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 5) :
    wordMomentum o g ℓ (i.castAdd 4) =
      (![ℓ 0, ℓ 1, ℓ 0 + ℓ 1, restMomentum 1 - ℓ 0, restMomentum 1 - ℓ 0 - ℓ 1] :
        Fin 5 → Fin 4 → ℝ) i := by
  funext μ
  have hc : sdParamClass g (i.castAdd 4) = (![0, 1, 2, 0, 2] : Fin 5 → Fin 6) i :=
    Fin.addCases_left i
  have hp : sdParamOffsets g (restMomentum 1) 0 (i.castAdd 4) =
      (![0, 0, 0, restMomentum 1, restMomentum 1] : Fin 5 → Fin 4 → ℝ) i := by
    simp [sdParamOffsets, Fin.addCases_left]
  simp only [wordMomentum, lineMomentum, sdParamAlpha, sdParamRows, hc, hp]
  cases o <;> fin_cases i <;>
    norm_num [sdWardRows, Fin.sum_univ_three, Fin.castAdd, Fin.ext_iff] <;> ring

private theorem unitRest_cast : (Complex.ofReal ∘ restMomentum 1) = sdUnitRestMomentum := by
  funext μ
  fin_cases μ <;> simp [restMomentum, sdUnitRestMomentum]

private theorem open_numerators (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (a : Fin 3 → Fin 4) :
    gamma (a 0) * electronNumerator 1 (wordMomentum o g ℓ 3) *
      gamma (a 1) * electronNumerator 1 (wordMomentum o g ℓ 4) * gamma (a 2) =
      sdWordTraceOpen (sdWordTraceRoute o ℓ 0) (sdWordTraceRoute o ℓ 1) a := by
  have hp (i : Fin 5) := open_momentum o g ℓ i
  have h₃ : (Complex.ofReal ∘ wordMomentum o g ℓ 3) =
      sdUnitRestMomentum - sdWordTraceRoute o ℓ 0 := by
    change (Complex.ofReal ∘ wordMomentum o g ℓ ((3 : Fin 5).castAdd 4)) = _
    rw [hp, ← unitRest_cast]
    funext μ
    simp [sdWordTraceRoute, sdWordTraceRouteReal]
  have h₄ : (Complex.ofReal ∘ wordMomentum o g ℓ 4) =
      sdUnitRestMomentum - sdWordTraceRoute o ℓ 0 - sdWordTraceRoute o ℓ 1 := by
    change (Complex.ofReal ∘ wordMomentum o g ℓ ((4 : Fin 5).castAdd 4)) = _
    rw [hp, ← unitRest_cast]
    funext μ
    simp [sdWordTraceRoute, sdWordTraceRouteReal]
  rw [sdWordTraceOpen, ← h₄, ← h₃, sdWordTrace_cast_numerator, sdWordTrace_cast_numerator]

private theorem closed_momentum (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 4) :
    Complex.ofReal ∘ wordMomentum o g ℓ (i.natAdd 5) =
      (let k := sdWordTraceRoute o ℓ
       let σ := sdWordTraceSigma o g
       Neg.neg (sdTraceRouteSign σ •
         sdCanonicalLoop (k 0) (k 1) (k 2) (sdTraceLoopOrder σ (sdWordTraceSlot g i)))) := by
  unfold wordMomentum
  rw [sd_param_inner_momentum]
  funext μ
  cases o <;> fin_cases g <;> fin_cases i <;>
    norm_num [sdSlotMomentum, sdSlots, sdWordTraceRoute, sdWordTraceRouteReal, sdTraceRouteSign,
      sdTraceLoopOrder, sdWordTraceSigma, sdWordTraceSlot, sdCanonicalLoop, Fin.add_def] <;> ring

private theorem trace_rotate_to_gap (o : Bool) (g : Fin 3) (a : Fin 3 → Fin 4)
    (μ : Fin 4) (B : Fin 4 → Spin) :
    sdSlotTrace (sdParamGammas o g a (gamma μ)) (fun i => B (sdWordTraceSlot g i)) =
      (gamma μ * B 0 * gamma (a (sdTracePhotonOrder (sdWordTraceSigma o g) 0)) * B 1 *
        gamma (a (sdTracePhotonOrder (sdWordTraceSigma o g) 1)) * B 2 *
        gamma (a (sdTracePhotonOrder (sdWordTraceSigma o g) 2)) * B 3).trace := by
  let G := fun i => gamma (a i)
  have rot (P Q : Spin) : (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm _ _
  cases o <;> fin_cases g
  all_goals
    norm_num [sdSlotTrace, sdParamGammas, sdSlotGammas, sdWordTraceSlot, sdTracePhotonOrder,
      sdWordTraceSigma, Fin.add_def]
  · simpa only [Matrix.mul_assoc, G] using
      rot (G 2 * B 1 * G 1 * B 2 * G 0 * B 3) (gamma μ * B 0)
  · simpa only [Matrix.mul_assoc, G] using
      rot (G 2 * B 2 * G 1 * B 3) (gamma μ * B 0 * G 0 * B 1)
  · simpa only [Matrix.mul_assoc, G] using
      rot (G 2 * B 3) (gamma μ * B 0 * G 1 * B 1 * G 0 * B 2)
  · simpa only [Matrix.mul_assoc, G] using
      rot (G 2 * B 1 * G 0 * B 2 * G 1 * B 3) (gamma μ * B 0)
  · simpa only [Matrix.mul_assoc, G] using
      rot (G 2 * B 2 * G 0 * B 3) (gamma μ * B 0 * G 1 * B 1)
  · simpa only [Matrix.mul_assoc, G] using
      rot (G 2 * B 3) (gamma μ * B 0 * G 0 * B 1 * G 1 * B 2)

private theorem closed_numerators (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (a : Fin 3 → Fin 4) (μ ρ j : Fin 4) :
    let k := sdWordTraceRoute o ℓ
    let N (i : Fin 4) := electronNumerator 1 (wordMomentum o g ℓ (i.natAdd 5))
    sdSlotTrace (sdParamGammas o g a (gamma μ))
      (fun i => if i = j then N i * gamma ρ * N i else N i) =
      -sdTraceClosed (sdWordTraceSigma o g) (sdWordTraceSlot g j) (k 0) (k 1) (k 2) a ρ μ := by
  intro k N
  let σ := sdWordTraceSigma o g
  let V (i : Fin 4) := sdTraceRouteSign σ •
    sdCanonicalLoop (k 0) (k 1) (k 2) (sdTraceLoopOrder σ i)
  let B (i : Fin 4) :=
    let A := sdUnitNumerator (-V i)
    if i = sdWordTraceSlot g j then A * gamma ρ * A else A
  have he (i : Fin 4) : N i = sdUnitNumerator (-V (sdWordTraceSlot g i)) := by
    change electronNumerator 1 (wordMomentum o g ℓ (i.natAdd 5)) = _
    rw [← sdWordTrace_cast_numerator, closed_momentum]
  have hj (i : Fin 4) : sdWordTraceSlot g i = sdWordTraceSlot g j ↔ i = j := by
    simp [sdWordTraceSlot]
  simp only [he]
  change sdSlotTrace (sdParamGammas o g a (gamma μ)) _ = _
  rw [show (fun i : Fin 4 => if i = j then
      sdUnitNumerator (-V (sdWordTraceSlot g i)) * gamma ρ *
        sdUnitNumerator (-V (sdWordTraceSlot g i)) else
      sdUnitNumerator (-V (sdWordTraceSlot g i))) = fun i => B (sdWordTraceSlot g i) by
        funext i; simp only [B, hj]]
  rw [trace_rotate_to_gap]
  exact sdWordTrace_closed_flip V (fun i => a (sdTracePhotonOrder σ i))
    ρ μ (sdWordTraceSlot g j)

private theorem slotTrace_add (H S : Fin 4 → Spin) (j : Fin 4) (X Y : Spin) :
    sdSlotTrace H (Function.update S j X) + sdSlotTrace H (Function.update S j Y) =
      sdSlotTrace H (Function.update S j (X + Y)) := by
  fin_cases j <;> simp [sdSlotTrace, Function.update, Matrix.mul_add, Matrix.add_mul]

private theorem slotTrace_smul (H S : Fin 4 → Spin) (z : Fin 4 → ℂ) :
    sdSlotTrace H (fun i => z i • S i) =
      (∏ i, z i) * sdSlotTrace H S := by
  simp only [sdSlotTrace, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, Fin.prod_univ_four]
  ring

private theorem closed_bumps (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (a : Fin 3 → Fin 4) (μ ρ j : Fin 4) (hD : propDenom 1 0 (wordMomentum o g ℓ (j.natAdd 5)) ≠ 0) :
    let k := sdWordTraceRoute o ℓ
    let d (i : Fin 4) := (propDenom 1 0 (wordMomentum o g ℓ (i.natAdd 5)))⁻¹
    (∑ bump : Bool, sdSlotTrace (sdParamGammas o g a (gamma μ))
      (fun i => sdParamSlotMatrix 1 0 (sdRaisedDirection ρ) (wordMomentum o g ℓ (i.natAdd 5))
        false g (some bump) j i)) =
      ((∏ i, d i) * d j) *
        sdTraceClosed (sdWordTraceSigma o g) (sdWordTraceSlot g j) (k 0) (k 1) (k 2) a ρ μ := by
  intro k d
  let v (i : Fin 4) := wordMomentum o g ℓ (i.natAdd 5)
  let N (i : Fin 4) := electronNumerator 1 (v i)
  let H := sdParamGammas o g a (gamma μ)
  let S (i : Fin 4) := d i • N i
  let F (bump : Bool) (i : Fin 4) :=
    sdParamSlotMatrix 1 0 (sdRaisedDirection ρ) (v i) false g (some bump) j i
  have hF (bump : Bool) : F bump = Function.update S j (F bump j) := by
    funext i
    by_cases h : i = j
    · simp [h]
    · rw [Function.update_of_ne h]
      exact sdWordTrace_paramSlot_other _ _ _ _ _ _ h
  let A (i : Fin 4) := if i = j then N i * gamma ρ * N i else N i
  let z (i : Fin 4) := d i * (if i = j then -d j else 1)
  have hA : Function.update S j (F false j + F true j) = fun i => z i • A i := by
    funext i
    by_cases h : i = j
    · subst i
      rw [Function.update_self]
      simpa only [A, z, eq_self, ite_true, mul_neg] using
        sdWordTrace_paramSlot_insert _ ρ g j hD
    · simp [z, A, S, h]
  change (∑ bump : Bool, sdSlotTrace H (F bump)) = _
  rw [Fintype.sum_bool, add_comm, hF false, hF true, slotTrace_add, hA, slotTrace_smul]
  have hz : (∏ i, z i) = (∏ i, d i) * (-d j) := by
    rw [show (∏ i, z i) = (∏ i, d i) * ∏ i : Fin 4, (if i = j then -d j else 1) from
      Finset.prod_mul_distrib]
    simp
  rw [hz, show sdSlotTrace H A = _ from closed_numerators o g ℓ a μ ρ j]
  ring

private theorem label_exponent : ∀ (o : Bool) (g : Fin 3) (j : Fin 4) (i : Fin 9),
    (sdTraceInsertionLabel (sdWordTraceSigma o g) (sdWordTraceSlot g j)).getD i.val 0 =
      (sdWordTraceExponent o g j true i : ℤ) := by
  decide +kernel

private theorem label_product (D : Fin 9 → ℂ) (o : Bool) (g : Fin 3) (j : Fin 4) :
    (∏ t, (D (sdWordTraceLine o g t))⁻¹) * (D (sdWordTraceLine o g (j.natAdd 5)))⁻¹ =
      sdTraceEvalLabel D (sdTraceInsertionLabel (sdWordTraceSigma o g) (sdWordTraceSlot g j)) := by
  have e := sdWordTrace_prod_eq_exponents (fun i => (D i)⁻¹) o g j true
  simpa only [sdTraceEvalLabel, label_exponent, _root_.zpow_neg, zpow_natCast, inv_pow, ite_true]
    using e

private theorem wordDenom (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    propDenom (sdParamMasses 0 1 1 i) 0 (wordMomentum o g ℓ i) =
      let k := sdWordTraceRoute o ℓ
      sdTraceDen (k 0) (k 1) (k 2) (sdWordTraceLine o g i) :=
  sdWordTrace_lineDenom o g i ℓ

private theorem photon_metric (a : Fin 3 → Fin 4) (i : Fin 3) :
    sdParamPhotonFactor a i false = sdTraceMetricSign (a i) := by
  simp only [sdParamPhotonFactor, Bool.false_eq_true, ite_false, mul_one, sdTraceMetricSign]
  generalize a i = u
  fin_cases u <;> simp [Minkowski.metric]

private theorem word_bumps_entry (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (a : Fin 3 → Fin 4) (μ ρ α β j : Fin 4)
    (hD : ∀ i, let k := sdWordTraceRoute o ℓ; sdTraceDen (k 0) (k 1) (k 2) i ≠ 0) :
    let k := sdWordTraceRoute o ℓ
    let σ := sdWordTraceSigma o g
    let D := sdTraceDen (k 0) (k 1) (k 2)
    (∑ bump : Bool, sdMatrixWord (fun i => gamma (a i)) (sdParamGammas o g a (gamma μ)) α β
      (∏ i, sdParamPhotonFactor a i false)
      (sdParamWordMatrices o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
        false (some bump) j ℓ)) =
      (∏ i, sdTraceMetricSign (a i)) *
        (sdWordTraceOpen (k 0) (k 1) a α β *
          sdTraceClosed σ (sdWordTraceSlot g j) (k 0) (k 1) (k 2) a ρ μ *
          sdTraceEvalLabel D (sdTraceInsertionLabel σ (sdWordTraceSlot g j))) := by
  intro k σ D
  let p (i : Fin 9) := wordMomentum o g ℓ i
  let d (i : Fin 9) := (propDenom (sdParamMasses 0 1 1 i) 0 (p i))⁻¹
  let H := sdParamGammas o g a (gamma μ)
  let S (bump : Bool) (i : Fin 4) :=
    sdParamSlotMatrix 1 0 (sdRaisedDirection ρ) (p (i.natAdd 5)) false g (some bump) j i
  let P := ∏ i, sdTraceMetricSign (a i)
  let C := (∏ i : Fin 5, d (i.castAdd 4)) * sdWordTraceOpen (k 0) (k 1) a α β
  have hd (i : Fin 9) : d i = (D (sdWordTraceLine o g i))⁻¹ := by
    change (propDenom _ 0 (wordMomentum o g ℓ i))⁻¹ = _
    rw [wordDenom]
  have hm (i : Fin 4) : sdParamMasses 0 1 1 (i.natAdd 5) = 1 := by fin_cases i <;> rfl
  have hs (bump : Bool) : sdMatrixWord (fun i => gamma (a i)) H α β
      (∏ i, sdParamPhotonFactor a i false)
      (sdParamWordMatrices o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
        false (some bump) j ℓ) = P * C * sdSlotTrace H (S bump) := by
    let M := sdParamWordMatrices o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
      false (some bump) j ℓ
    have ep (i : Fin 9) : electronPropagator 1 0 (p i) =
        (propDenom 1 0 (p i))⁻¹ • electronNumerator 1 (p i) := by
      ext r s
      rw [electronPropagator_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have h₀ : M 0 0 0 = d 0 := rfl
    have h₁ : M 1 0 0 = d 1 := rfl
    have h₂ : M 2 0 0 = d 2 := rfl
    have h₃ : M 3 = d 3 • electronNumerator 1 (p 3) := ep 3
    have h₄ : M 4 = d 4 • electronNumerator 1 (p 4) := ep 4
    have hS (i : Fin 4) : M (i.natAdd 5) = S bump i := by
      simp only [M, sdParamWordMatrices, Fin.addCases_right, S, p, wordMomentum]
    simp only [photon_metric]
    change P * M 0 0 0 * M 1 0 0 * M 2 0 0 *
        (gamma (a 0) * M 3 * gamma (a 1) * M 4 * gamma (a 2)) α β *
        sdSlotTrace H (fun i => M (i.natAdd 5)) = _
    simp only [h₀, h₁, h₂, h₃, h₄, hS, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.smul_apply, smul_eq_mul, p, open_numerators]
    have hprod : (∏ i : Fin 5, d (i.castAdd 4)) = d 0 * (d 1 * (d 2 * (d 3 * d 4))) := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rfl
    simp only [C, hprod]
    ring
  change (∑ bump : Bool, sdMatrixWord (fun i => gamma (a i)) H α β
    (∏ i, sdParamPhotonFactor a i false)
    (sdParamWordMatrices o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
      false (some bump) j ℓ)) = _
  simp only [hs, ← Finset.mul_sum]
  have hne : propDenom 1 0 (p (j.natAdd 5)) ≠ 0 := by
    have e := wordDenom o g ℓ (j.natAdd 5)
    rw [hm j] at e
    change propDenom 1 0 (wordMomentum o g ℓ (j.natAdd 5)) ≠ 0
    rw [e]
    exact hD _
  rw [closed_bumps o g ℓ a μ ρ j hne]
  change P * C * (((∏ i : Fin 4, (propDenom 1 0 (p (i.natAdd 5)))⁻¹) *
    (propDenom 1 0 (p (j.natAdd 5)))⁻¹) * _) = _
  have hloop (i : Fin 4) : (propDenom 1 0 (p (i.natAdd 5)))⁻¹ = d (i.natAdd 5) := by
    simp only [d, hm]
  simp only [hloop]
  have hp : (∏ i : Fin 5, d (i.castAdd 4)) * (∏ i : Fin 4, d (i.natAdd 5)) =
      ∏ i, d i := (Fin.prod_univ_add (a := 5) (b := 4) d).symm
  have hl : sdTraceEvalLabel D (sdTraceInsertionLabel σ (sdWordTraceSlot g j)) =
      (∏ t, d t) * d (j.natAdd 5) := by simp only [hd, label_product, σ]
  rw [hl, ← hp]
  dsimp only [C]
  ring

/-- The soft tensor entry, expressed in terms of the routed P8 insertions. -/
theorem sdWordTrace_kernel_entry (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (μ ρ α β : Fin 4)
    (hD : ∀ i, let k := sdWordTraceRoute o ℓ; sdTraceDen (k 0) (k 1) (k 2) i ≠ 0) :
    let k := sdWordTraceRoute o ℓ
    let σ := sdWordTraceSigma o g
    let D := sdTraceDen (k 0) (k 1) (k 2)
    sdPhysicalSoftKernel o g ℓ μ ρ α β =
      sdSoftVertexNorm 1 * ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2),
          let a : Fin 3 → Fin 4 := ![u₀, u₁, u₂]
          (∏ i, sdTraceMetricSign (a i)) *
            (sdWordTraceOpen (k 0) (k 1) a α β *
              sdTraceClosed σ (sdWordTraceSlot g j) (k 0) (k 1) (k 2) a ρ μ *
              sdTraceEvalLabel D (sdTraceInsertionLabel σ (sdWordTraceSlot g j))) := by
  rw [sdPhysicalSoftKernel_eq_matrixWord]
  simp_rw [word_bumps_entry o g ℓ _ μ ρ α β _ hD]

end QED.ChainProof.SetDWordTrace
