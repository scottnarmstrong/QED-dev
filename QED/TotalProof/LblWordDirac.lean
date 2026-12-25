/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidParts
public import QED.ChainProof.SetDWordTraceRouting
import QED.Algebra.SandwichReduction

/-!
# Dirac algebra at a Wick point

Matrix identities for the model words of the light-by-light term at a Wick point: the Euclidean
gamma matrices, the sum of the two derivative terms of a propagator, the reversal of all loop
momenta, the rotation of the closed trace, and the Pauli projector for a general electron mass.
-/

public section

open Matrix Complex MvPolynomial
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.ChainProof.SetDWordTrace (sdWordTraceSlot)
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection sdSlotTrace sdSlotGammas)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.Bridge (electronNumerator)

namespace QED.TotalProof.Lbl.Word

/-- Dirac matrices. -/
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

/-- The factor of an upper index under the Wick map. -/
@[expose] noncomputable def phase (μ : Fin 4) : ℂ := if μ = 0 then I else 1

theorem phase_zero : phase 0 = I := by simp [phase]

theorem phase_ne {μ : Fin 4} (h : μ ≠ 0) : phase μ = 1 := by simp [phase, h]

theorem gamma_eq (μ : Fin 4) : gamma μ = phase μ • gammaE μ := by
  by_cases h : μ = 0
  · subst h; simp [phase, gammaE, smul_smul]
  · simp [phase, gammaE, h]

theorem metric_phase (μ : Fin 4) : (Minkowski.metric μ μ : ℂ) * phase μ * phase μ = 1 := by
  fin_cases μ <;> simp [phase, Minkowski.metric]

/-- The Wick map on complex vectors. -/
@[expose] noncomputable def wick (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun μ => phase μ * v μ

theorem eval_electronPoly (M : ℝ) (v : Fin 4 → ℂ) (r s : Fin 4) :
    eval (wick v) (sdElectronPoly M r s) = numE M v r s := by
  simp only [sdElectronPoly, map_sub, eval_C, map_sum, map_mul, eval_X, numE, slashE,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  congr 1
  simp only [Fin.sum_univ_four]
  simp [wick, phase, gammaE, Minkowski.metric]
  ring

theorem eval_dotPoly (v : Fin 4 → ℂ) (ρ : Fin 4) :
    eval (wick v) (sdDotPoly (sdRaisedDirection ρ)) = phase ρ * v ρ := by
  have h : Minkowski.lower (sdRaisedDirection ρ) = Pi.single ρ 1 := by
    funext j
    rw [Minkowski.lower_eq]
    fin_cases ρ <;> fin_cases j <;> simp [sdRaisedDirection, Minkowski.metric]
  simp only [sdDotPoly, h, map_sum, map_mul, eval_C, eval_X]
  simp [Pi.single_apply, wick, apply_ite (fun x : ℝ => (x : ℂ))]

theorem gammaE_anticomm (μ ν : Fin 4) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ = (if μ = ν then (-2 : ℂ) else 0) • (1 : Spin) := by
  have hq (μ : Fin 4) : gammaE μ = (if μ = 0 then -I else 1 : ℂ) • gamma μ := by
    by_cases h : μ = 0 <;> simp [gammaE, h]
  rw [hq μ, hq ν, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (if ν = 0 then -I else 1 : ℂ), ← smul_add, gamma_anticomm, smul_smul]
  congr 1
  fin_cases μ <;> fin_cases ν <;> simp [Minkowski.metric]

theorem gammaE_slashE (μ : Fin 4) (v : Fin 4 → ℂ) :
    gammaE μ * slashE v + slashE v * gammaE μ = (-2 * v μ) • (1 : Spin) := by
  simp only [slashE, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_add_distrib, ← smul_add, gammaE_anticomm, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [mul_comm]

theorem slashE_sq (v : Fin 4 → ℂ) : slashE v * slashE v = (-∑ μ, v μ ^ 2) • (1 : Spin) := by
  have h : slashE v * slashE v + slashE v * slashE v = (-2 * ∑ μ, v μ ^ 2) • (1 : Spin) := by
    calc
      _ = ∑ μ, v μ • (gammaE μ * slashE v + slashE v * gammaE μ) := by
        conv_lhs => enter [1, 1]; rw [slashE]
        conv_lhs => enter [2, 2]; rw [slashE]
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
          ← Finset.sum_add_distrib, ← smul_add]
      _ = _ := by
        simp only [gammaE_slashE, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
        exact congrArg (· • (1 : Spin)) (Finset.sum_congr rfl fun _ _ => by ring)
  calc
    _ = (1 / 2 : ℂ) • (slashE v * slashE v + slashE v * slashE v) := by module
    _ = _ := by rw [h, smul_smul]; congr 1; ring

/-- The product rule of a propagator is a Dirac insertion. -/
theorem numE_sandwich (v : Fin 4 → ℂ) (ρ : Fin 4) :
    numE 1 v * gammaE ρ * numE 1 v =
      (1 + ∑ μ, v μ ^ 2) • gammaE ρ + (2 * v ρ) • numE 1 v := by
  have hc := gammaE_slashE ρ v
  have hsq := slashE_sq v
  simp only [numE, ofReal_one, one_smul]
  generalize slashE v = S at *
  generalize gammaE ρ = G at *
  generalize ∑ μ, v μ ^ 2 = d at *
  have hSG : S * G = (-2 * v ρ) • (1 : Spin) - G * S := eq_sub_of_add_eq' hc
  have htriple : S * G * S = (-2 * v ρ) • S + d • G := by
    rw [hSG, Matrix.sub_mul, Matrix.mul_assoc, hsq]
    simp
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, htriple]
  rw [hSG]
  module

/-! ### Reversal of the loop momenta -/

private noncomputable def flip (A : Spin) : Spin :=
  Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] * A * Matrix.diagonal ![(-1 : ℂ), -1, 1, 1]

private theorem flip_mul (A B : Spin) : flip (A * B) = flip A * flip B := by
  unfold flip
  simp only [Matrix.mul_assoc, chirality_mul_chirality_mul]

private theorem flip_trace (A : Spin) : (flip A).trace = A.trace := by
  rw [flip, Matrix.trace_mul_comm, ← Matrix.mul_assoc, chirality_mul_chirality, Matrix.one_mul]

private theorem flip_gammaE (i : Fin 4) : flip (gammaE i) = -gammaE i := by
  have h (i : Fin 4) : flip (gamma i) = -gamma i := by
    rw [flip, chirality_mul_gamma, Matrix.neg_mul, Matrix.mul_assoc, chirality_mul_chirality,
      Matrix.mul_one]
  by_cases hi : i = 0
  · have hs (c : ℂ) (A : Spin) : flip (c • A) = c • flip A := by simp [flip]
    simp only [gammaE, hi, ite_true, hs, h, smul_neg]
  · simp only [gammaE, hi, ite_false, h]

private theorem flip_numE (M : ℝ) (v : Fin 4 → ℂ) : flip (numE M (-v)) = numE M v := by
  have hs (c : ℂ) (A : Spin) : flip (c • A) = c • flip A := by simp [flip]
  have h₁ : flip 1 = 1 := by rw [flip, Matrix.mul_one, chirality_mul_chirality]
  have hd (A B : Spin) : flip (A - B) = flip A - flip B := by
    simp [flip, Matrix.mul_sub, Matrix.sub_mul]
  have hS : flip (slashE (-v)) = slashE v := by
    have : flip (slashE (-v)) = ∑ μ, flip ((-v) μ • gammaE μ) := by
      simp only [slashE, flip, Matrix.mul_sum, Matrix.sum_mul]
    rw [this, slashE]
    exact Finset.sum_congr rfl fun μ _ => by rw [hs, flip_gammaE]; simp
  rw [numE, hd, hs, h₁, hS, numE]

/-- The closed trace with one insertion, after the external vertex has been put first. -/
@[expose] noncomputable def closedE (N G : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (R : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) : ℂ :=
  let B := fun i => if i = j then N i * R * N i else N i
  (G 0 * B 0 * G 1 * B 1 * G 2 * B 2 * G 3 * B 3).trace

theorem closedE_neg (v : Fin 4 → Fin 4 → ℂ) (a : Fin 4 → Fin 4) (ρ j : Fin 4) :
    closedE (fun i => numE 1 (-v i)) (fun i => gammaE (a i)) (gammaE ρ) j =
      -closedE (fun i => numE 1 (v i)) (fun i => gammaE (a i)) (gammaE ρ) j := by
  have hb (i : Fin 4) : flip (if i = j then numE 1 (-v i) * gammaE ρ * numE 1 (-v i)
      else numE 1 (-v i)) = if i = j then -(numE 1 (v i) * gammaE ρ * numE 1 (v i))
      else numE 1 (v i) := by
    by_cases h : i = j <;> simp [h, flip_mul, flip_gammaE, flip_numE]
  unfold closedE
  conv_lhs => rw [← flip_trace]
  simp only [flip_mul, flip_gammaE, hb]
  fin_cases j <;> simp [Matrix.trace_neg]

private theorem loopWord_insert (G S : Fin 4 → Spin) (R : Spin) (j : Fin 4) :
    loopWord (Fin.insertNth (α := fun _ => Spin) j.succ R G) (fun i => S (j.predAbove i)) =
      closedE S G R j := by
  fin_cases j
  · change (G 0 * S 0 * R * S 0 * G 1 * S 1 * G 2 * S 2 * G 3 * S 3).trace =
      (G 0 * (S 0 * R * S 0) * G 1 * S 1 * G 2 * S 2 * G 3 * S 3).trace
    simp only [Matrix.mul_assoc]
  · change (G 0 * S 0 * G 1 * S 1 * R * S 1 * G 2 * S 2 * G 3 * S 3).trace =
      (G 0 * S 0 * G 1 * (S 1 * R * S 1) * G 2 * S 2 * G 3 * S 3).trace
    simp only [Matrix.mul_assoc]
  · change (G 0 * S 0 * G 1 * S 1 * G 2 * S 2 * R * S 2 * G 3 * S 3).trace =
      (G 0 * S 0 * G 1 * S 1 * G 2 * (S 2 * R * S 2) * G 3 * S 3).trace
    simp only [Matrix.mul_assoc]
  · change (G 0 * S 0 * G 1 * S 1 * G 2 * S 2 * G 3 * S 3 * R * S 3).trace =
      (G 0 * S 0 * G 1 * S 1 * G 2 * S 2 * G 3 * (S 3 * R * S 3)).trace
    simp only [Matrix.mul_assoc]

/-- The word of five propagators is the closed trace with one insertion. -/
theorem loopWord_eq (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopWord (loopVertex σ j a u ρ) (fun i => N (loopLine σ j i)) =
      closedE (fun i => N (sdTraceLoopOrder σ i))
        ![gammaE u, gammaE (a (sdTracePhotonOrder σ 0)), gammaE (a (sdTracePhotonOrder σ 1)),
          gammaE (a (sdTracePhotonOrder σ 2))] (gammaE ρ) j := by
  exact loopWord_insert _ (fun i => N (sdTraceLoopOrder σ i)) _ j

/-! ### The slot trace -/

theorem slotTrace_add (H S : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4)
    (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    sdSlotTrace H (Function.update S j X) + sdSlotTrace H (Function.update S j Y) =
      sdSlotTrace H (Function.update S j (X + Y)) := by
  fin_cases j <;> simp [sdSlotTrace, Function.update, Matrix.mul_add, Matrix.add_mul]

theorem slotTrace_smul (H S : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (z : Fin 4 → ℂ) :
    sdSlotTrace H (fun i => z i • S i) = (∏ i, z i) * sdSlotTrace H S := by
  simp only [sdSlotTrace, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, Fin.prod_univ_four]
  ring

/-- Rotation of the model trace, for arbitrary vertices and propagators. -/
theorem slotTrace_rotate (o : Bool) (g : Fin 3) (G : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (E : Matrix (Fin 4) (Fin 4) ℂ) (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    sdSlotTrace (sdSlotGammas (G (if o then 1 else 0)) (G (if o then 0 else 1)) (G 2) E g)
        (fun i => B (sdWordTraceSlot g i)) =
      (E * B 0 * G (sdTracePhotonOrder (sigmaOf o g) 0) * B 1 *
        G (sdTracePhotonOrder (sigmaOf o g) 1) * B 2 *
        G (sdTracePhotonOrder (sigmaOf o g) 2) * B 3).trace := by
  have rot (P Q : Spin) : (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm _ _
  cases o <;> fin_cases g
  all_goals
    norm_num [sdSlotTrace, sdSlotGammas, sdWordTraceSlot, sdTracePhotonOrder, sigmaOf, Fin.add_def]
  · simpa only [Matrix.mul_assoc] using rot (G 2 * B 1 * G 1 * B 2 * G 0 * B 3) (E * B 0)
  · simpa only [Matrix.mul_assoc] using rot (G 2 * B 2 * G 1 * B 3) (E * B 0 * G 0 * B 1)
  · simpa only [Matrix.mul_assoc] using rot (G 2 * B 3) (E * B 0 * G 1 * B 1 * G 0 * B 2)
  · simpa only [Matrix.mul_assoc] using rot (G 2 * B 1 * G 0 * B 2 * G 1 * B 3) (E * B 0)
  · simpa only [Matrix.mul_assoc] using rot (G 2 * B 2 * G 0 * B 3) (E * B 0 * G 1 * B 1)
  · simpa only [Matrix.mul_assoc] using rot (G 2 * B 3) (E * B 0 * G 0 * B 1 * G 1 * B 2)

/-- The model trace with Minkowski vertices in Euclidean form. -/
theorem slotTrace_closedE (o : Bool) (g : Fin 3) (a : Fin 3 → Fin 4) (μ ρ j : Fin 4)
    (N : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    sdSlotTrace (sdParamGammas o g a (gamma μ))
        (fun i => if i = j then N (sdWordTraceSlot g i) * gammaE ρ * N (sdWordTraceSlot g i)
          else N (sdWordTraceSlot g i)) =
      phase μ * (∏ i, phase (a i)) * closedE N
        ![gammaE μ, gammaE (a (sdTracePhotonOrder (sigmaOf o g) 0)),
          gammaE (a (sdTracePhotonOrder (sigmaOf o g) 1)),
          gammaE (a (sdTracePhotonOrder (sigmaOf o g) 2))] (gammaE ρ) (sdWordTraceSlot g j) := by
  have hj (i : Fin 4) : i = j ↔ sdWordTraceSlot g i = sdWordTraceSlot g j := by
    simp [sdWordTraceSlot]
  simp only [hj]
  have h := slotTrace_rotate o g (fun i => gamma (a i)) (gamma μ)
    (fun i => if i = sdWordTraceSlot g j then N i * gammaE ρ * N i else N i)
  refine h.trans ?_
  have hp : phase (a (sdTracePhotonOrder (sigmaOf o g) 0)) *
      phase (a (sdTracePhotonOrder (sigmaOf o g) 1)) *
      phase (a (sdTracePhotonOrder (sigmaOf o g) 2)) = ∏ i, phase (a i) := by
    have hb : ∀ σ, Function.Bijective (sdTracePhotonOrder σ) := by decide +kernel
    rw [← (hb (sigmaOf o g)).prod_comp (fun i => phase (a i)), Fin.prod_univ_three]
  rw [← hp]
  simp only [closedE, gamma_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### The Pauli projection -/

private theorem numE_rest (m : ℝ) : numE m (restE m) = (m : ℂ) • ((1 : Spin) + gamma 0) := by
  have h : (I * m * I : ℂ) = -m := by linear_combination (m : ℂ) * I_mul_I
  simp [numE, slashE, restE, Fin.sum_univ_four, gammaE, smul_smul, h, smul_add]

private theorem electron_rest (m : ℝ) :
    electronNumerator m (restMomentum m) = (m : ℂ) • ((1 : Spin) + gamma 0) := by
  have h : Dirac.slash (restMomentum m) = -((m : ℂ) • gamma 0) := by
    simp [Dirac.slash, restMomentum, Minkowski.lower_eq, Fin.sum_univ_four]
  simp [electronNumerator, h, smul_add]

private theorem g0_sq : gamma 0 * gamma 0 = 1 := by
  have h := gamma_anticomm 0 0
  have h' : gamma 0 * gamma 0 = (1 / 2 : ℂ) • (gamma 0 * gamma 0 + gamma 0 * gamma 0) := by module
  rw [h', h, smul_smul]
  simp [Minkowski.metric]

private theorem g_sq {a : Fin 4} (ha : a ≠ 0) : gamma a * gamma a = -1 := by
  have h := gamma_anticomm a a
  have h' : gamma a * gamma a = (1 / 2 : ℂ) • (gamma a * gamma a + gamma a * gamma a) := by module
  rw [h', h, smul_smul]
  simp [Minkowski.metric, ha]

private theorem g_swap {a b : Fin 4} (h : a ≠ b) : gamma a * gamma b = -(gamma b * gamma a) := by
  rw [eq_neg_iff_add_eq_zero, gamma_anticomm]
  simp [Minkowski.metric, h]

/-- The weight of the covariant projection, in units of `2 m²`. -/
private noncomputable def weight (m : ℝ) (a ρ : Fin 4) : Spin :=
  let N := electronNumerator m (restMomentum m)
  N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) •
        (1 : Spin)) *
    (∑ b, (pauliTransverseMetric m a b : ℂ) • gamma b) +
    N * ((2 * (m : ℂ) ^ 2 * (pauliTransverseMetric m a ρ : ℂ)) • (1 : Spin)) * N

private theorem transverse {m : ℝ} (hm : m ≠ 0) (a b : Fin 4) :
    pauliTransverseMetric m a b = if a = 0 then 0 else if b = a then 1 else 0 := by
  have hm₂ : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  fin_cases a <;> fin_cases b <;>
    simp [pauliTransverseMetric, Minkowski.metric, Minkowski.lower_eq, restMomentum, ← pow_two, hm₂]

private theorem pauliE_temporal (m : ℝ) (a : Fin 4) (ha : a ≠ 0) :
    pauliE m a 0 = 0 ∧ pauliE m 0 a = 0 := by
  have hs := g_swap ha
  have h0 := g0_sq
  have hz : ((1 : Spin) + gamma 0) * (gamma 0 * gamma a) * (1 + gamma 0) = 0 := by
    have h₁ : gamma 0 * gamma a * gamma 0 = -gamma a := by
      rw [Matrix.mul_assoc, hs, Matrix.mul_neg, ← Matrix.mul_assoc, h0, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h₁,
      ← Matrix.mul_assoc, h0]
    simp [hs]
  have hz' : ((1 : Spin) + gamma 0) * (gamma a * gamma 0) * (1 + gamma 0) = 0 := by
    rw [hs, Matrix.mul_neg, Matrix.neg_mul, hz, neg_zero]
  have e : gammaE a = gamma a := by simp [gammaE, ha]
  have e0 : gammaE 0 = (-I) • gamma 0 := by simp [gammaE]
  constructor <;>
    simp only [pauliE, numE_rest, e, e0, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.sub_mul, hz, hz', smul_zero, sub_self]

/-- The weight at rest is a multiple of the Pauli projector of the electron line. -/
private theorem weight_eq {m : ℝ} (hm : m ≠ 0) (a ρ : Fin 4) :
    (phase a * phase ρ) • weight m a ρ = ((m : ℂ) ^ 2) • pauliE m a ρ := by
  by_cases ha : a = 0
  · have hw : weight m a ρ = 0 := by simp [weight, transverse hm, ha]
    rw [hw, smul_zero]
    by_cases hρ : ρ = 0
    · simp [pauliE, ha, hρ]
    · rw [ha, (pauliE_temporal m ρ hρ).2, smul_zero]
  have hb : (∑ b, (pauliTransverseMetric m a b : ℂ) • gamma b) = gamma a := by
    simp [transverse hm, ha, apply_ite (fun x : ℝ => (x : ℂ)), ite_smul]
  have h0 := g0_sq
  by_cases hρ : ρ = 0
  · subst hρ
    rw [(pauliE_temporal m a ha).1, smul_zero]
    have hl : (Minkowski.lower (restMomentum m + restMomentum m) 0 : ℂ) = -(2 * m) := by
      simp [restMomentum, Minkowski.lower_eq]; ring
    have hw : weight m a 0 = 0 := by
      simp only [weight, hb]
      simp only [transverse hm, ha, ite_false, Ne.symm ha, electron_rest, hl,
        gammaLower_eq, Matrix.cons_val_zero, ofReal_zero, mul_zero, zero_smul, Matrix.zero_mul,
        add_zero]
      have hz : (m : ℂ) • ((1 : Spin) + gamma 0) * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • -gamma 0 +
          (-(2 * (m : ℂ) ^ 2) * -(2 * (m : ℂ))) • (1 : Spin)) = 0 := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, h0]
        module
      rw [hz, Matrix.zero_mul]
    rw [hw, smul_zero]
  have hl : (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ) = 0 := by
    fin_cases ρ <;> simp_all [restMomentum, Minkowski.lower_eq]
  have hg : gammaLower ρ = gamma ρ := by
    rw [gammaLower_eq]; fin_cases ρ <;> simp_all
  have ea : gammaE a = gamma a := by simp [gammaE, ha]
  have er : gammaE ρ = gamma ρ := by simp [gammaE, hρ]
  rw [phase_ne ha, phase_ne hρ, one_mul, one_smul]
  simp only [weight, hb]
  simp only [transverse hm, ha, ite_false, electron_rest, hl, hg, pauliE, numE_rest,
    ea, er, mul_zero, zero_smul, add_zero]
  have hN : ((1 : Spin) + gamma 0) * (1 + gamma 0) = (2 : ℂ) • (1 + gamma 0) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h0]
    module
  by_cases h : ρ = a
  · subst h
    simp only [ite_true, ofReal_one, mul_one, Matrix.mul_smul, Matrix.smul_mul, sub_self,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero, Matrix.mul_assoc, g_sq ha, hN]
    simp only [Matrix.mul_neg, Matrix.mul_one]
    module
  · have hs := g_swap h
    have h0c : gamma ρ * gamma a * (1 + gamma 0) = (1 + gamma 0) * (gamma ρ * gamma a) := by
      have : gamma ρ * gamma a * gamma 0 = gamma 0 * (gamma ρ * gamma a) := by
        rw [Matrix.mul_assoc, g_swap ha, Matrix.mul_neg, ← Matrix.mul_assoc, g_swap hρ,
          Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.add_mul, this, Matrix.mul_one, Matrix.one_mul]
    have hc : gamma ρ * gamma a - gamma a * gamma ρ = (2 : ℂ) • (gamma ρ * gamma a) := by
      rw [g_swap (Ne.symm h), sub_neg_eq_add]; module
    rw [hc]
    simp only [h, ite_false, ofReal_zero, mul_zero, zero_smul, Matrix.zero_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gamma ρ), h0c, ← Matrix.mul_assoc (1 + gamma 0) (1 + gamma 0), hN]
    simp only [Matrix.smul_mul]
    module

/-- The covariant projection of a tensor whose indices carry the Wick factors. -/
theorem covariantPauliValue_wick {m : ℝ} (hm : m ≠ 0)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue 1 m (fun μ ρ => (phase μ * phase ρ) • W μ ρ) =
      1 / (48 * m) * ∑ u, ∑ ρ, (W u ρ * pauliE m u ρ).trace := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  rw [covariantPauliValue_eq_transverse]
  change (m : ℂ) * (∑ a, ∑ ρ, trace ((phase a * phase ρ) • W a ρ * weight m a ρ)) /
    (((1 : ℝ) : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) / 3 = _
  have h (a ρ : Fin 4) : trace ((phase a * phase ρ) • W a ρ * weight m a ρ) =
      (m : ℂ) ^ 2 * trace (W a ρ * pauliE m a ρ) := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, weight_eq hm, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  simp only [h, ← Finset.mul_sum]
  push_cast
  field_simp
  ring

end QED.TotalProof.Lbl.Word

end
