/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckKin
public import QED.ThreeLoopE.SetETraceCheckJobs
public import QED.ThreeLoopE.SetETraceLabels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The numerator of the set (e) trace as a combination of words

For the numerator `N = 1 - v̸` and the denominator `D = v² + 1` of an electron line,
`N γᵃ N = D γᵃ + 2 vᵃ N`. This removes the doubled numerators of the transfer derivative, and the
quotient of `seCovNumerator` by `seCovDenominator` becomes a combination of the values of the jobs
`jobA`, `jobB` and `jobS` (`seCov_eq_jobs`).
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-! ### The derivative of a propagator -/

theorem num_gamma_num (v : Fin 4 → ℂ) (a : Fin 4) :
    sdUnitNumerator v * gamma a * sdUnitNumerator v =
      (dotV v v + 1) • gamma a + (2 * v a) • sdUnitNumerator v := by
  have h1 : slashV v * gamma a = -(gamma a * slashV v) - (2 * v a) • 1 := by
    rw [gamma_mul_slashV]; module
  have h2 := slashV_sq v
  unfold sdUnitNumerator
  have h3 : (1 - slashV v) * gamma a = gamma a * (1 + slashV v) + (2 * v a) • 1 := by
    rw [Matrix.sub_mul, h1, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have h4 : (1 + slashV v) * (1 - slashV v) = (dotV v v + 1) • 1 := by
    have : (1 + slashV v) * (1 - slashV v) = 1 - slashV v * slashV v := by noncomm_ring
    rw [this, h2]; module
  rw [h3, Matrix.add_mul, Matrix.mul_assoc, h4]
  simp

/-! ### The open line -/

variable (fam : Fin 10) (j : Fin 5)

/-- The matrix of vertex `i` of the open line. -/
@[expose] noncomputable def vertM (r : Fin 3 → Fin 4) (μ : Fin 4) (i : Fin 7) : SeSpinMatrix :=
  if i.val = j.val + 1 then gamma μ else
    let v : Fin 6 :=
      if h : i.val < j.val + 1 then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
    gamma (r (seTracePhotonOrder fam v))

/-- The product of seven vertices and six propagators. -/
@[expose] noncomputable def prodG (G : Fin 7 → SeSpinMatrix) (P : Fin 6 → SeSpinMatrix) :
    SeSpinMatrix :=
  G 6 * (P 5 * (G 5 * (P 4 * (G 4 * (P 3 * (G 3 * (P 2 * (G 2 * (P 1 * (G 1 *
    (P 0 * G 0)))))))))))

theorem openLine_eq (r : Fin 3 → Fin 4) (μ : Fin 4) (P : Fin 6 → SeSpinMatrix) :
    seTraceOpenLine fam j r μ P = prodG (vertM fam j r μ) P := by
  unfold seTraceOpenLine
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
  rfl

theorem openLine_add (r : Fin 3 → Fin 4) (μ : Fin 4) (P : Fin 6 → SeSpinMatrix) (i : Fin 6)
    (x y : ℂ) (A B : SeSpinMatrix) :
    seTraceOpenLine fam j r μ (fun l => if l = i then x • A + y • B else P l) =
      x • seTraceOpenLine fam j r μ (fun l => if l = i then A else P l) +
      y • seTraceOpenLine fam j r μ (fun l => if l = i then B else P l) := by
  simp only [openLine_eq]
  generalize vertM fam j r μ = G
  unfold prodG
  fin_cases i <;> simp [Matrix.mul_add, Matrix.add_mul]

theorem contract_add (A B : (Fin 3 → Fin 4) → SeSpinMatrix) :
    seTracePhotonContract (fun r => A r + B r) =
      seTracePhotonContract A + seTracePhotonContract B := by
  simp only [seTracePhotonContract, smul_add, Finset.sum_add_distrib]

theorem contract_smul (c : ℂ) (A : (Fin 3 → Fin 4) → SeSpinMatrix) :
    seTracePhotonContract (fun r => c • A r) = c • seTracePhotonContract A := by
  simp only [seTracePhotonContract, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem contract_sum {ι : Type*} (s : Finset ι) (A : ι → (Fin 3 → Fin 4) → SeSpinMatrix) :
    seTracePhotonContract (fun r => ∑ i ∈ s, A i r) =
      ∑ i ∈ s, seTracePhotonContract (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seTracePhotonContract]
  | insert a s ha ih => simp only [Finset.sum_insert ha, contract_add, ih]

/-! ### Values of the words -/

/-- The assignment of the index letters. -/
@[expose] def env (r : Fin 3 → Fin 4) (μ a : Fin 4) (n : ℕ) : Fin 4 :=
  if n = 20 then r 0 else if n = 21 then r 1 else if n = 22 then r 2 else
    if n = 23 then μ else if n = 24 then a else 0

/-- The sum over the photon indices. -/
@[expose] noncomputable def sumR (F : (Fin 3 → Fin 4) → ℂ) : ℂ :=
  ∑ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ r₃ : Fin 4,
    (sdTraceMetricSign r₁ * sdTraceMetricSign r₂ * sdTraceMetricSign r₃) * F ![r₁, r₂, r₃]

theorem sumR_sum (c : Fin 4 → ℂ) (F : Fin 4 → (Fin 3 → Fin 4) → ℂ) :
    sumR (fun r => ∑ a, c a * F a r) = ∑ a, c a * sumR (F a) := by
  simp only [sumR, Fin.sum_univ_four]
  ring

theorem sumI_four (F : (ℕ → Fin 4) → ℂ) : sumI [23, 20, 21, 22] F (fun _ => 0) =
    ∑ μ : Fin 4, sdTraceMetricSign μ * sumR fun r => F (env r μ 0) := by
  have h : ∀ x₃ x₂ x₁ μ : Fin 4, Function.update (Function.update (Function.update
      (Function.update (fun _ : ℕ => (0 : Fin 4)) 22 x₃) 21 x₂) 20 x₁) 23 μ =
        env ![x₁, x₂, x₃] μ 0 := by
    intro x₃ x₂ x₁ μ
    funext n
    simp only [Function.update_apply, env]
    split_ifs <;> first | rfl | omega
  simp only [sumI, h, sumR, Finset.mul_sum]
  calc _ = ∑ x₃ : Fin 4, ∑ x₂ : Fin 4, ∑ μ : Fin 4, ∑ x₁ : Fin 4, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₃ : Fin 4, ∑ μ : Fin 4, ∑ x₂ : Fin 4, ∑ x₁ : Fin 4, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ x₃ : Fin 4, ∑ x₂ : Fin 4, ∑ x₁ : Fin 4, _ := Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ x₃ : Fin 4, ∑ x₁ : Fin 4, ∑ x₂ : Fin 4, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ x₁ : Fin 4, ∑ x₃ : Fin 4, ∑ x₂ : Fin 4, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ x₁ : Fin 4, ∑ x₂ : Fin 4, ∑ x₃ : Fin 4, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

theorem sumI_five (F : (ℕ → Fin 4) → ℂ) : sumI [24, 23, 20, 21, 22] F (fun _ => 0) =
    ∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
      sumR fun r => F (env r μ a) := by
  have h : ∀ (r : Fin 3 → Fin 4) (μ a : Fin 4),
      Function.update (env r μ 0) 24 a = env r μ a := by
    intro r μ a
    funext n
    simp only [Function.update_apply, env]
    split_ifs <;> first | rfl | omega
  change sumI [23, 20, 21, 22] (fun σ => ∑ x : Fin 4, sdTraceMetricSign x *
    F (Function.update σ 24 x)) (fun _ => 0) = _
  rw [sumI_four]
  simp only [h, sumR_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem trace_contract (A : SeSpinMatrix) (L : (Fin 3 → Fin 4) → SeSpinMatrix) :
    (A * seTracePhotonContract L).trace = sumR fun r => (A * L r).trace := by
  simp only [seTracePhotonContract, sumR, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

section Words

variable (k₁ k₂ k₃ : Fin 4 → ℂ)

/-- The contracted open line. -/
@[expose] noncomputable def lineV (μ : Fin 4) : SeSpinMatrix :=
  seTracePhotonContract fun r => seTraceOpenLine fam j r μ (seTraceElectronNum fam j k₁ k₂ k₃)

/-- The contracted open line with a gamma matrix in slot `i`. -/
@[expose] noncomputable def lineX (i : Fin 6) (a μ : Fin 4) : SeSpinMatrix :=
  seTracePhotonContract fun r => seTraceOpenLine fam j r μ fun l =>
    if l = i then gamma a else seTraceElectronNum fam j k₁ k₂ k₃ l

theorem matL_vert (v : ℕ → Fin 4 → ℂ) (r : Fin 3 → Fin 4) (μ a : Fin 4) (i : Fin 7) :
    matL v (env r μ a) (vertNum fam j i) = vertM fam j r μ i := by
  have h : ∀ x : Fin 3, matL v (env r μ a) (20 + x.val) = gamma (r x) := by
    intro x
    fin_cases x <;> simp [matL, env]
  unfold vertNum vertM
  split_ifs
  · simp [matL, env]
  · exact h _
  · exact h _

theorem matL_slot (σ : ℕ → Fin 4) (i : Fin 6) :
    matL (letterV fam k₁ k₂ k₃) σ (10 + slotNum fam j i) =
      seTraceElectronNum fam j k₁ k₂ k₃ i := by
  have h : slotNum fam j i < 9 := (seTraceSegmentOrder fam (seTraceSlot j i)).isLt
  simp only [matL, show ¬ 10 + slotNum fam j i < 10 by omega,
    show 10 + slotNum fam j i < 20 by omega, ite_true, ite_false, letterV,
    show 10 + slotNum fam j i - 10 = slotNum fam j i by omega, h, dite_true]
  rfl

theorem prodL_line (v : ℕ → Fin 4 → ℂ) (r : Fin 3 → Fin 4) (μ a : Fin 4) (P : Fin 6 → ℕ) :
    prodL v (env r μ a) (lineWord fam j P) =
      seTraceOpenLine fam j r μ fun i => matL v (env r μ a) (P i) := by
  rw [openLine_eq]
  simp only [lineWord, prodL_cons, prodL_nil, matL_vert, Matrix.mul_one, prodG]

theorem prodL_lineU (r : Fin 3 → Fin 4) (μ a : Fin 4) :
    prodL (letterV fam k₁ k₂ k₃) (env r μ a) (lineU fam j) =
      seTraceOpenLine fam j r μ (seTraceElectronNum fam j k₁ k₂ k₃) := by
  simp only [lineU, prodL_line, matL_slot]

theorem prodL_lineG (i : Fin 6) (r : Fin 3 → Fin 4) (μ a : Fin 4) :
    prodL (letterV fam k₁ k₂ k₃) (env r μ a) (lineG fam j i) =
      seTraceOpenLine fam j r μ fun l =>
        if l = i then gamma a else seTraceElectronNum fam j k₁ k₂ k₃ l := by
  simp only [lineG, prodL_line]
  congr 1
  funext l
  split_ifs
  · simp [matL, env]
  · exact matL_slot fam j k₁ k₂ k₃ _ l

/-- The value of a word without the index of the transfer derivative. -/
theorem val_four (w : List ℕ) (A : Fin 4 → SeSpinMatrix)
    (hA : ∀ r μ, prodL (letterV fam k₁ k₂ k₃) (env r μ 0) w = A μ) :
    sumI [23, 20, 21, 22] (fun σ => (prodL (letterV fam k₁ k₂ k₃) σ (w ++ lineU fam j)).trace)
      (fun _ => 0) =
    ∑ μ : Fin 4, sdTraceMetricSign μ * (A μ * lineV fam j k₁ k₂ k₃ μ).trace := by
  simp only [sumI_four, prodL_append, hA, prodL_lineU, lineV, trace_contract]

/-- The value of a word with the index of the transfer derivative in the projector. -/
theorem val_fiveU (w : List ℕ) (A : Fin 4 → Fin 4 → SeSpinMatrix)
    (hA : ∀ r μ a, prodL (letterV fam k₁ k₂ k₃) (env r μ a) w = A a μ) :
    sumI [24, 23, 20, 21, 22]
      (fun σ => (prodL (letterV fam k₁ k₂ k₃) σ (w ++ lineU fam j)).trace) (fun _ => 0) =
    ∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
      (A a μ * lineV fam j k₁ k₂ k₃ μ).trace := by
  simp only [sumI_five, prodL_append, hA, prodL_lineU, lineV, trace_contract]

/-- The value of a word with the index of the transfer derivative in the line. -/
theorem val_fiveG (i : Fin 6) (w : List ℕ) (A : Fin 4 → Fin 4 → SeSpinMatrix)
    (hA : ∀ r μ a, prodL (letterV fam k₁ k₂ k₃) (env r μ a) w = A a μ) :
    sumI [24, 23, 20, 21, 22]
      (fun σ => (prodL (letterV fam k₁ k₂ k₃) σ (w ++ lineG fam j i)).trace) (fun _ => 0) =
    ∑ a : Fin 4, sdTraceMetricSign a * ∑ μ : Fin 4, sdTraceMetricSign μ *
      (A a μ * lineX fam j k₁ k₂ k₃ i a μ).trace := by
  simp only [sumI_five, prodL_append, hA, prodL_lineG, lineX, trace_contract]

end Words

end QED.ThreeLoopE.SetETrace.Check
