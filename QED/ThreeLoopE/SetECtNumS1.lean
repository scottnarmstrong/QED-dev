/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumLines
public import QED.ThreeLoopE.SetECertF1aS0
public import QED.ThreeLoopE.SetECertF1aS1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The one-loop self-energy on the shell and the certificate targets `S0`, `S1` at `d = 4`

`seCtSelfOne n` is the trace with `1 + γ⁰` of the open line of the one-loop self-energy with `n`
unit insertions, at the external electron at rest and unit mass, with all denominators.

* `seCtSelfOne_zero`: it is `-2` times the labels of `f1aS0Target`, completed by the scaleless
  label `seCtS0OneRem`.
* `seCtSelfOne_one`: with one insertion it is `2` times the labels of `f1aS1Target`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.ThreeLoopE.SetECert
open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-- The open line of the one-loop self-energy with the power `n + 1` of the electron numerator. -/
noncomputable def seCtSelfOneNum (n : ℕ) (k : Fin 4 → ℂ) : SeSpinMatrix :=
  ∑ r : Fin 4, sdTraceMetricSign r •
    (gamma r * sdUnitNumerator (sdUnitRestMomentum - k) ^ (n + 1) * gamma r)

/-- The trace with `1 + γ⁰` of the one-loop self-energy with `n` unit insertions. -/
noncomputable def seCtSelfOne (n : ℕ) (k : Fin 4 → ℂ) : ℂ :=
  (dotV k k)⁻¹ * (seCtDen1 k 1 ^ (n + 1))⁻¹ * ((1 + gamma 0) * seCtSelfOneNum n k).trace

/-- The scaleless label that `f1aS0Target` omits, for general `d`. -/
def seCtS0OneRem : LinComb := [([1, 0], [2, -1])]

/-! ### The checks -/

/-- The words. -/
def ctS1Item (n : Fin 2) : CtItem :=
  ![([0, 3], [20], 1, [19, 20, 13, 20]), ([0, 3, 3], [20], 1, [19, 20, 13, 13, 20])] n

/-- The trace polynomials. -/
def ctS1Claim : Fin 2 → CtClaim :=
  ![([1, 0, 0, 1, 0, 0, 0, 0, 0], [([], -8), ([0], 4), ([3], -4)]),
    ([1, 0, 0, 2, 0, 0, 0, 0, 0], [([], -16), ([0], 8), ([3], 8)])]

private theorem ctS1_pre (n : Fin 2) : ctPre [0, 3] [ctS1Item n] [ctS1Claim n] = true := by
  revert n; decide +kernel

private theorem ctS1_check (n : Fin 2) :
    ctCheckT ctKinA (ctRun (ctSel (ctS1Claim n).1 [ctS1Item n])) (ctS1Claim n).2 = true := by
  revert n; exact Fin.forall_fin_two.2 ⟨by decide +kernel, by decide +kernel⟩

private theorem ctS1_final0 :
    ctFinal ctEmbF1a 2 [ctS1Claim 0] f1aS0Target seCtS0OneRem = true := by decide +kernel

private theorem ctS1_final1 : ctFinal ctEmbF1a (-2) [ctS1Claim 1] f1aS1Target [] = true := by
  decide +kernel

/-! ### The traces as items -/

variable {k : Fin 4 → ℂ}

private theorem s1_use (hD : ∀ i, seCtDen1 k i ≠ 0) :
    ∀ e (h : e < 9), e ∈ [0, 3] → seTraceDen 0 k 0 0 ⟨e, h⟩ ≠ 0 := by
  intro e h he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun h0 => hD 0 ((ctDen1_eq k 0 0).trans h0)
  · exact fun h0 => hD 1 ((ctDen1_eq k 0 1).trans h0)

private theorem s1_trace (n : Fin 2) :
    ((1 + gamma 0) * seCtSelfOneNum n k).trace = sumI [20] (fun σ =>
      (prodL (letterV 0 k 0 0) σ (ctS1Item n).2.2.2).trace) fun _ => 0 := by
  have h9 : ∀ σ, matL (letterV 0 k 0 0) σ 19 = 1 + gamma 0 := by
    intro σ
    have : matL (letterV 0 k 0 0) σ 19 = 1 - slashV (letterV 0 k 0 0 9) := by simp [matL]
    rw [this, ctV_nine]
    simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]
  have h13 : ∀ σ, matL (letterV 0 k 0 0) σ 13 = sdUnitNumerator (sdUnitRestMomentum - k) := by
    intro σ
    have h : letterV 0 k 0 0 3 = sdUnitRestMomentum - k := by
      funext x
      simp [letterV, seTraceMomentum, seTraceMomentumCoeffs, Fin.sum_univ_four]
      ring
    have : matL (letterV 0 k 0 0) σ 13 = 1 - slashV (letterV 0 k 0 0 3) := by simp [matL]
    rw [this, h, sdUnitNumerator]
  have h20 : ∀ σ : ℕ → Fin 4, matL (letterV 0 k 0 0) σ 20 = gamma (σ 20) := fun σ => by
    simp [matL]
  rw [seCtSelfOneNum, Finset.mul_sum, Matrix.trace_sum]
  simp only [sumI]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 2
  revert n
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp [ctS1Item, prodL_cons, prodL_nil, h9, h13, h20, pow_succ, Matrix.mul_assoc]

private theorem s1_val (n : Fin 2) :
    seCtSelfOne n k = ([ctS1Item n].map (ctVal (letterV 0 k 0 0)
      (ctD (seTraceDen 0 k 0 0)))).sum := by
  have h0 : ctD (seTraceDen 0 k 0 0) 0 = dotV k k :=
    (ctDen1_eq k 0 0).symm
  have h1 : ctD (seTraceDen 0 k 0 0) 3 = seCtDen1 k 1 := (ctDen1_eq k 0 1).symm
  have hms : ∀ n, (ctS1Item n).2.1 = [20] := by decide
  rw [List.map_singleton, List.sum_singleton, ctVal, seCtSelfOne, s1_trace, hms n]
  generalize sumI _ _ _ = T
  revert n
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [ctS1Item, h0, h1]
  · simp [ctS1Item, h0, h1, pow_succ]

/-- **The one-loop self-energy on the shell.** -/
theorem seCtSelfOne_zero (hD : ∀ i, seCtDen1 k i ≠ 0) :
    seCtSelfOne 0 k = -2 * (LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 f1aS0Target +
      LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 seCtS0OneRem) := by
  refine (s1_val 0).trans ((ctItems_sound ctKinA_ok k 0 _ (s1_use hD) _ _ (ctS1_pre 0) ?_).trans
    ((ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ ctS1_final0).trans (by push_cast; rfl)))
  simpa only [List.forall_mem_singleton] using ctS1_check 0

/-- **The one-loop self-energy on the shell with one unit insertion.** -/
theorem seCtSelfOne_one (hD : ∀ i, seCtDen1 k i ≠ 0) :
    seCtSelfOne 1 k = 2 * LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 f1aS1Target := by
  refine (s1_val 1).trans ((ctItems_sound ctKinA_ok k 0 _ (s1_use hD) _ _ (ctS1_pre 1) ?_).trans
    ((ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ ctS1_final1).trans (by simp)))
  simpa only [List.forall_mem_singleton] using ctS1_check 1

end QED.ThreeLoopE.SetETrace

end
