/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckNumer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The set (e) trace as a sum of jobs

`seCov_eq_jobs` writes `96` times the quotient of the numerator and the denominator of one insertion
as the sum of the values of its jobs over their denominators.
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-! ### The projector -/

/-- The rest spin sum. -/
local notation "H" => sdRestSpinSum

theorem gammaLower_smul (μ : Fin 4) : gammaLower μ = sdTraceMetricSign μ • gamma μ := by
  rw [gammaLower_eq]
  fin_cases μ <;> simp [sdTraceMetricSign]

theorem sign_sq (μ : Fin 4) : sdTraceMetricSign μ * sdTraceMetricSign μ = 1 := by
  unfold sdTraceMetricSign; split_ifs <;> norm_num

theorem slashV_rest : slashV sdUnitRestMomentum = -gamma 0 := by
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

theorem gamma_zero_sq : gamma 0 * gamma 0 = 1 := by
  have h := slashV_sq sdUnitRestMomentum
  rw [slashV_rest, dotV_rest] at h
  simpa using h

theorem rest_mul : H * gamma 0 = H := by
  rw [sdRestSpinSum, Matrix.add_mul, gamma_zero_sq, Matrix.one_mul, add_comm]

theorem mul_rest : gamma 0 * H = H := by
  rw [sdRestSpinSum, Matrix.mul_add, gamma_zero_sq, Matrix.mul_one, add_comm]

/-- The commutator with `γ^μ` between two spin sums. -/
@[expose] noncomputable def sandwich (μ : Fin 4) (A : SeSpinMatrix) : SeSpinMatrix :=
  H * (gamma μ * A - A * gamma μ) * H

/-- The projector on the undifferentiated vertex. -/
@[expose] noncomputable def side (μ : Fin 4) (A : SeSpinMatrix) : SeSpinMatrix :=
  H * (gamma μ * A - A * gamma μ) * A - A * (gamma μ * A - A * gamma μ) * H

theorem sandwich_zero (μ : Fin 4) : sandwich μ (gamma 0) = 0 := by
  unfold sandwich
  have h : H * (gamma μ * gamma 0 - gamma 0 * gamma μ) * H =
      H * gamma μ * (gamma 0 * H) - (H * gamma 0) * gamma μ * H := by noncomm_ring
  rw [h, mul_rest, rest_mul, sub_self]

theorem sandwich_add (μ : Fin 4) (A B : SeSpinMatrix) :
    sandwich μ (A + B) = sandwich μ A + sandwich μ B := by
  unfold sandwich; noncomm_ring

theorem sandwich_smul (μ : Fin 4) (c : ℂ) (A : SeSpinMatrix) :
    sandwich μ (c • A) = c • sandwich μ A := by
  simp only [sandwich, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

theorem sandwich_slashV (μ : Fin 4) (v : Fin 4 → ℂ) :
    sandwich μ (slashV v) = ∑ a : Fin 3, v a.succ • sandwich μ (gamma a.succ) := by
  have h : slashV v = (-v 0) • gamma 0 + (v 1 • gamma 1 + (v 2 • gamma 2 + v 3 • gamma 3)) := by
    simp [slashV, Fin.sum_univ_four, Minkowski.metric, add_assoc]
  rw [h]
  simp only [sandwich_add, sandwich_smul, sandwich_zero, smul_zero, zero_add]
  simp [Fin.sum_univ_succ]

theorem side_neg (μ : Fin 4) (A : SeSpinMatrix) : side μ (-A) = side μ A := by
  unfold side; noncomm_ring

/-- The functional on a pair consisting of a vertex and a derivative that is a combination of
contracted lines. -/
theorem value_eq (V : Fin 4 → SeSpinMatrix) (X : Fin 6 → Fin 4 → Fin 4 → SeSpinMatrix)
    (s : Fin 6 → ℂ) (y : Fin 6 → Fin 3 → ℂ) :
    96 * seCovPauliValue V (fun a μ => ∑ i : Fin 6, (s i / 2) • (X i a.succ μ + y i a • V μ)) =
      (∑ i : Fin 6, -s i * ∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
        (sandwich μ (gamma a) * X i a μ).trace) +
      (∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
        (side μ (gamma a) * V μ).trace) +
      (∑ μ : Fin 4, sdTraceMetricSign μ * (side μ (gamma 0) * V μ).trace) +
      18 * (∑ μ : Fin 4, sdTraceMetricSign μ * (H * gamma μ * H * V μ).trace) +
      ∑ a : Fin 3, (∑ i : Fin 6, -s i * y i a) *
        ∑ μ : Fin 4, sdTraceMetricSign μ * (sandwich μ (gamma a.succ) * V μ).trace := by
  have hs : ∀ a : Fin 3, sdTraceMetricSign a.succ = 1 := fun a => by
    simp [sdTraceMetricSign, Fin.succ_ne_zero]
  have h0 : sdTraceMetricSign 0 = -1 := rfl
  have e1 : ∀ (a : Fin 3) (μ : Fin 4) (M : SeSpinMatrix),
      ((-(H * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) * H)) * M).trace =
        -(sdTraceMetricSign μ * (sandwich μ (gamma a.succ) * M).trace) := by
    intro a μ M
    simp only [gammaLower_smul, sandwich, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∀ (a : Fin 3) (μ : Fin 4) (M : SeSpinMatrix),
      ((H * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) * gamma a.succ -
        gamma a.succ * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) * H) *
          M).trace = sdTraceMetricSign μ * (side μ (gamma a.succ) * M).trace := by
    intro a μ M
    simp only [gammaLower_smul, side, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      Matrix.trace_smul, smul_eq_mul]
  have e3 : ∀ (μ : Fin 4) (M : SeSpinMatrix), (H * -gammaLower μ * H * M).trace =
      -(sdTraceMetricSign μ * (H * gamma μ * H * M).trace) := by
    intro μ M
    simp only [gammaLower_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  unfold seCovPauliValue
  simp only [e1, e2, e3]
  simp only [Fin.sum_univ_succ (n := 3), sandwich_zero, Matrix.zero_mul, Matrix.trace_zero, hs, h0]
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

theorem pauli_smul (w : ℂ) (V : Fin 4 → SeSpinMatrix) (W : Fin 3 → Fin 4 → SeSpinMatrix) :
    seCovPauliValue (fun μ => w • V μ) (fun a μ => w • W a μ) = w * seCovPauliValue V W := by
  unfold seCovPauliValue
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

/-! ### Values of the jobs -/

variable (fam : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ)

/-- The sign of slot `i` relative to insertion `j`. -/
@[expose] def slotSign (i : Fin 6) : ℤ := if i.val ≤ j.val then 1 else -1

local notation "L" => letterV fam k₁ k₂ k₃

theorem matL_rest (σ : ℕ → Fin 4) : matL L σ 9 = -gamma 0 := by
  simp [matL, letterV, slashV_rest]

theorem matL_spin (σ : ℕ → Fin 4) : matL L σ 19 = H := by
  simp [matL, letterV, slashV_rest, sdRestSpinSum]

theorem matL_mu (r : Fin 3 → Fin 4) (μ a : Fin 4) : matL L (env r μ a) 23 = gamma μ := by
  simp [matL, env]

theorem matL_al (r : Fin 3 → Fin 4) (μ a : Fin 4) : matL L (env r μ a) 24 = gamma a := by
  simp [matL, env]

theorem jobA_val : (jobA fam j).val L =
    (∑ i : Fin 6, -(slotSign j i : ℂ) * ∑ a : Fin 4, sdTraceMetricSign a *
      ∑ μ : Fin 4, sdTraceMetricSign μ *
        (sandwich μ (gamma a) * lineX fam j k₁ k₂ k₃ i a μ).trace) +
    ∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
      (side μ (gamma a) * lineV fam j k₁ k₂ k₃ μ).trace := by
  have h1 : ∀ i : Fin 6, ∑ a : Fin 4, sdTraceMetricSign a *
      ∑ μ : Fin 4, sdTraceMetricSign μ *
        (sandwich μ (gamma a) * lineX fam j k₁ k₂ k₃ i a μ).trace =
      sumI [24, 23, 20, 21, 22]
        (fun σ => (prodL L σ ([19, 23, 24, 19] ++ lineG fam j i)).trace) (fun _ => 0) -
      sumI [24, 23, 20, 21, 22]
        (fun σ => (prodL L σ ([19, 24, 23, 19] ++ lineG fam j i)).trace) (fun _ => 0) := by
    intro i
    rw [val_fiveG fam j k₁ k₂ k₃ i _ (fun a μ => H * (gamma μ * (gamma a * H)))
        fun r μ a => by
          simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_al, Matrix.mul_one],
      val_fiveG fam j k₁ k₂ k₃ i _ (fun a μ => H * (gamma a * (gamma μ * H)))
        fun r μ a => by
          simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_al, Matrix.mul_one]]
    simp only [← Finset.sum_sub_distrib, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul]
    simp only [sandwich, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : ∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
      (side μ (gamma a) * lineV fam j k₁ k₂ k₃ μ).trace =
      sumI [24, 23, 20, 21, 22]
        (fun σ => (prodL L σ ([19, 23, 24, 24] ++ lineU fam j)).trace) (fun _ => 0) -
      sumI [24, 23, 20, 21, 22]
        (fun σ => (prodL L σ ([19, 24, 23, 24] ++ lineU fam j)).trace) (fun _ => 0) -
      (sumI [24, 23, 20, 21, 22]
        (fun σ => (prodL L σ ([24, 23, 24, 19] ++ lineU fam j)).trace) (fun _ => 0) -
      sumI [24, 23, 20, 21, 22]
        (fun σ => (prodL L σ ([24, 24, 23, 19] ++ lineU fam j)).trace) (fun _ => 0)) := by
    rw [val_fiveU fam j k₁ k₂ k₃ _ (fun a μ => H * (gamma μ * (gamma a * gamma a)))
        fun r μ a => by
          simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_al, Matrix.mul_one],
      val_fiveU fam j k₁ k₂ k₃ _ (fun a μ => H * (gamma a * (gamma μ * gamma a)))
        fun r μ a => by
          simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_al, Matrix.mul_one],
      val_fiveU fam j k₁ k₂ k₃ _ (fun a μ => gamma a * (gamma μ * (gamma a * H)))
        fun r μ a => by
          simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_al, Matrix.mul_one],
      val_fiveU fam j k₁ k₂ k₃ _ (fun a μ => gamma a * (gamma a * (gamma μ * H)))
        fun r μ a => by
          simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_al, Matrix.mul_one]]
    simp only [← Finset.sum_sub_distrib, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul]
    simp only [side, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [h1, h2]
  simp only [Job.val, jobA, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
    Fin.sum_univ_zero, slotSign]
  push_cast
  ring_nf

theorem jobB_val : (jobB fam j).val L =
    (∑ μ : Fin 4, sdTraceMetricSign μ *
      (side μ (gamma 0) * lineV fam j k₁ k₂ k₃ μ).trace) +
    18 * ∑ μ : Fin 4, sdTraceMetricSign μ *
      (H * gamma μ * H * lineV fam j k₁ k₂ k₃ μ).trace := by
  simp only [Job.val, jobB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [val_four fam j k₁ k₂ k₃ _ (fun μ => H * (gamma μ * (gamma 0 * gamma 0)))
      fun r μ => by simp [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_rest],
    val_four fam j k₁ k₂ k₃ _ (fun μ => H * (gamma 0 * (gamma μ * gamma 0)))
      fun r μ => by simp [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_rest],
    val_four fam j k₁ k₂ k₃ _ (fun μ => gamma 0 * (gamma μ * (gamma 0 * H)))
      fun r μ => by simp [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_rest],
    val_four fam j k₁ k₂ k₃ _ (fun μ => gamma 0 * (gamma 0 * (gamma μ * H)))
      fun r μ => by simp [prodL_cons, prodL_nil, matL_spin, matL_mu, matL_rest],
    val_four fam j k₁ k₂ k₃ _ (fun μ => H * (gamma μ * H))
      fun r μ => by simp [prodL_cons, prodL_nil, matL_spin, matL_mu]]
  simp only [side, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.trace_sub,
    Fin.sum_univ_four]
  push_cast
  ring

/-- The momentum of segment `s`. -/
@[expose] noncomputable def segMom (s : Fin 5) : Fin 4 → ℂ :=
  seTraceMomentum fam k₁ k₂ k₃ (seTraceSegmentOrder fam s)

/-- The sign of segment `s` relative to insertion `j`. -/
@[expose] def segSign (s : Fin 5) : ℤ :=
  if s.val < j.val then 1 else if s.val = j.val then 0 else -1

theorem jobS_val (s : Fin 5) : (jobS fam j s).val L =
    -2 * (segSign j s : ℂ) * ∑ a : Fin 3, segMom fam k₁ k₂ k₃ s a.succ *
      ∑ μ : Fin 4, sdTraceMetricSign μ *
        (sandwich μ (gamma a.succ) * lineV fam j k₁ k₂ k₃ μ).trace := by
  have hlt : (seTraceSegmentOrder fam s).val < 9 := (seTraceSegmentOrder fam s).isLt
  have hm : ∀ σ, matL L σ (seTraceSegmentOrder fam s).val = slashV (segMom fam k₁ k₂ k₃ s) := by
    intro σ
    simp only [matL, show (seTraceSegmentOrder fam s).val < 10 by omega, ite_true, letterV, hlt,
      dite_true]
    rfl
  have h : ∑ a : Fin 3, segMom fam k₁ k₂ k₃ s a.succ * ∑ μ : Fin 4, sdTraceMetricSign μ *
      (sandwich μ (gamma a.succ) * lineV fam j k₁ k₂ k₃ μ).trace =
      ∑ μ : Fin 4, sdTraceMetricSign μ *
        (sandwich μ (slashV (segMom fam k₁ k₂ k₃ s)) * lineV fam j k₁ k₂ k₃ μ).trace := by
    simp only [sandwich_slashV, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  simp only [Job.val, jobS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [val_four fam j k₁ k₂ k₃ _
      (fun μ => H * (gamma μ * (slashV (segMom fam k₁ k₂ k₃ s) * H)))
      fun r μ => by simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, hm, Matrix.mul_one],
    val_four fam j k₁ k₂ k₃ _
      (fun μ => H * (slashV (segMom fam k₁ k₂ k₃ s) * (gamma μ * H)))
      fun r μ => by simp only [prodL_cons, prodL_nil, matL_spin, matL_mu, hm, Matrix.mul_one]]
  have hc : (((if s.val < j.val then 2 else if s.val = j.val then 0 else -2 : ℤ)) : ℂ) =
      2 * (segSign j s : ℂ) := by
    unfold segSign; split_ifs <;> simp
  simp only [Int.cast_neg, hc, sandwich, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.trace_sub, Fin.sum_univ_four]
  ring

/-! ### The insertion -/

/-- The product of the electron denominators. -/
@[expose] noncomputable def elDen : ℂ := ∏ i : Fin 6, seTraceElectronDen fam j k₁ k₂ k₃ i

theorem mass_segment (s : Fin 5) : seTraceMassSq fam (seTraceSegmentOrder fam s) = 1 := by
  revert fam s; decide

theorem slot_sum (f : Fin 5 → ℂ) :
    ∑ i : Fin 6, (slotSign j i : ℂ) * f (seTraceSlot j i) =
      ∑ s : Fin 5, (segSign j s : ℂ) * f s := by
  fin_cases j <;> simp [slotSign, segSign, Fin.sum_univ_succ, seTraceSlot]

/-- **One insertion as a sum of jobs.** -/
theorem seCov_eq_jobs (hD : ∀ i, seTraceDen fam k₁ k₂ k₃ i ≠ 0) :
    96 * (seCovNumerator fam j k₁ k₂ k₃ / seCovDenominator fam j k₁ k₂ k₃) =
      ((jobA fam j).val L + (jobB fam j).val L +
        ∑ s : Fin 5, (jobS fam j s).val L / seTraceDen fam k₁ k₂ k₃ (seTraceSegmentOrder fam s)) /
      (seTraceDen fam k₁ k₂ k₃ 0 * seTraceDen fam k₁ k₂ k₃ 1 * seTraceDen fam k₁ k₂ k₃ 2 *
        elDen fam j k₁ k₂ k₃) := by
  set De := seTraceElectronDen fam j k₁ k₂ k₃ with hDe
  set N := seTraceElectronNum fam j k₁ k₂ k₃ with hN
  set w := elDen fam j k₁ k₂ k₃ with hw
  have hDe0 : ∀ i, De i ≠ 0 := fun i => hD _
  have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hDe0 i
  let mom : Fin 6 → Fin 4 → ℂ := fun i => segMom fam k₁ k₂ k₃ (seTraceSlot j i)
  let y : Fin 6 → Fin 3 → ℂ := fun i a => 2 * mom i a.succ / De i
  have hDm : ∀ i, De i = dotV (mom i) (mom i) + 1 := by
    intro i
    change dotV _ _ + ((seTraceMassSq fam (seTraceSegmentOrder fam (seTraceSlot j i)) : ℤ) : ℂ) = _
    rw [mass_segment]
    simp [mom, segMom]
  have hNN : ∀ i (a : Fin 4), N i * gamma a * N i = De i • gamma a + (2 * mom i a) • N i := by
    intro i a
    rw [hDm]
    exact num_gamma_num _ a
  have hW : ∀ (a : Fin 3) (μ : Fin 4), (seTracePhotonContract fun r => ∑ i : Fin 6,
      (seTraceDerivativeCoeff j i * ∏ l ∈ Finset.univ.erase i, De l) •
        seTraceOpenLine fam j r μ (fun l => if l = i then N l * gamma a.succ * N l else N l)) =
      w • ∑ i : Fin 6, ((slotSign j i : ℂ) / 2) •
        (lineX fam j k₁ k₂ k₃ i a.succ μ + y i a • lineV fam j k₁ k₂ k₃ μ) := by
    intro a μ
    rw [contract_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contract_smul]
    have h1 : ∀ r, seTraceOpenLine fam j r μ
        (fun l => if l = i then N l * gamma a.succ * N l else N l) =
        De i • seTraceOpenLine fam j r μ (fun l => if l = i then gamma a.succ else N l) +
        (2 * mom i a.succ) • seTraceOpenLine fam j r μ N := by
      intro r
      have h2 : (fun l => if l = i then N l * gamma a.succ * N l else N l) =
          fun l => if l = i then De i • gamma a.succ + (2 * mom i a.succ) • N i else N l := by
        funext l
        split_ifs with h
        · subst h; exact hNN l _
        · rfl
      have h3 : (fun l => if l = i then N i else N l) = N := by
        funext l
        split_ifs with h
        · rw [h]
        · rfl
      rw [h2, openLine_add, h3]
    simp only [h1, contract_add, contract_smul]
    have hp : De i * ∏ l ∈ Finset.univ.erase i, De l = w :=
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    have hc : seTraceDerivativeCoeff j i = (slotSign j i : ℂ) / 2 := by
      unfold seTraceDerivativeCoeff slotSign; split_ifs <;> norm_num
    rw [hc, ← hp]
    change _ • (De i • lineX fam j k₁ k₂ k₃ i a.succ μ +
      (2 * mom i a.succ) • lineV fam j k₁ k₂ k₃ μ) = _
    simp only [y, smul_add, smul_smul]
    congr 2
    · ring
    · have := hDe0 i
      field_simp
  have hnum : seCovNumerator fam j k₁ k₂ k₃ = w * seCovPauliValue (lineV fam j k₁ k₂ k₃)
      (fun a μ => ∑ i : Fin 6, ((slotSign j i : ℂ) / 2) •
        (lineX fam j k₁ k₂ k₃ i a.succ μ + y i a • lineV fam j k₁ k₂ k₃ μ)) := by
    rw [← pauli_smul]
    unfold seCovNumerator
    simp only [← hDe, ← hN, hW]
    rfl
  have hden : seCovDenominator fam j k₁ k₂ k₃ = seTraceDen fam k₁ k₂ k₃ 0 *
      seTraceDen fam k₁ k₂ k₃ 1 * seTraceDen fam k₁ k₂ k₃ 2 * w ^ 2 := rfl
  have hS : ∑ s : Fin 5, (jobS fam j s).val L /
      seTraceDen fam k₁ k₂ k₃ (seTraceSegmentOrder fam s) =
      ∑ a : Fin 3, (∑ i : Fin 6, -(slotSign j i : ℂ) * y i a) *
        ∑ μ : Fin 4, sdTraceMetricSign μ *
          (sandwich μ (gamma a.succ) * lineV fam j k₁ k₂ k₃ μ).trace := by
    have h1 : ∀ a : Fin 3, ∑ i : Fin 6, -(slotSign j i : ℂ) * y i a =
        -∑ s : Fin 5, (segSign j s : ℂ) * (2 * segMom fam k₁ k₂ k₃ s a.succ /
          seTraceDen fam k₁ k₂ k₃ (seTraceSegmentOrder fam s)) := by
      intro a
      rw [← slot_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [neg_mul]; rfl
    simp only [h1, jobS_val]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    ring
  have hval := value_eq (lineV fam j k₁ k₂ k₃) (lineX fam j k₁ k₂ k₃)
    (fun i => (slotSign j i : ℂ)) y
  have h0 := hD 0
  have h1 := hD 1
  have h2 := hD 2
  rw [hnum, hden, jobA_val, jobB_val, hS]
  rw [show ∀ P : ℂ, 96 * (w * P / (seTraceDen fam k₁ k₂ k₃ 0 * seTraceDen fam k₁ k₂ k₃ 1 *
      seTraceDen fam k₁ k₂ k₃ 2 * w ^ 2)) = (96 * P) / (seTraceDen fam k₁ k₂ k₃ 0 *
      seTraceDen fam k₁ k₂ k₃ 1 * seTraceDen fam k₁ k₂ k₃ 2 * w) from fun P => by
        field_simp, hval]
  ring

end QED.ThreeLoopE.SetETrace.Check
