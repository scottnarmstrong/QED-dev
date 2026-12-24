/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumLines
public import QED.ThreeLoopE.SetECertF2aS0
public import QED.ThreeLoopE.SetECertF2bS0
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The two-loop self-energy on the shell and the certificate targets `S0` at `d = 4`

`seCtSelf s` is the trace with `1 + γ⁰` of the open line of the crossed (`s = 0`) or rainbow
(`s = 1`) two-loop self-energy graph at the external electron at rest, unit mass, with the
denominators of the electrons and of the photons. It is `-2` times the sum of the labels of
`f2aS0Target` or `f2bS0Target`, completed by the scaleless labels `seCtS0Rem`, at `d = 4`
(`seCtSelf_eq`). The trace is a polynomial in the denominators, checked by `Check.ctCheckT`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.ThreeLoopE.SetECert
open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-! ### Definitions -/

/-- The open line of the two-loop self-energy skeleton `s`, photon indices contracted, without
denominators; vertices from the incoming end on the right. -/
noncomputable def seCtSelfNum (s : Fin 2) (k₁ k₂ : Fin 4 → ℂ) : SeSpinMatrix :=
  let q := fun i => sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s i))
  ∑ r : Fin 2 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
    (gamma (r (seCtOrd2 s 3)) * q 2 * gamma (r (seCtOrd2 s 2)) * q 1 * gamma (r (seCtOrd2 s 1)) *
      q 0 * gamma (r (seCtOrd2 s 0)))

/-- The trace with `1 + γ⁰` of the two-loop self-energy skeleton `s`, with all denominators. -/
noncomputable def seCtSelf (s : Fin 2) (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  (dotV k₁ k₁ * dotV k₂ k₂)⁻¹ * (∏ i, seCtDen2 s k₁ k₂ (seCtSeg2 s i))⁻¹ *
    ((1 + gamma 0) * seCtSelfNum s k₁ k₂).trace

/-- The scaleless labels that the targets `S0` omit, for general `d`. -/
def seCtS0Rem : Fin 2 → LinComb :=
  ![[([1, 1, 0, 0, 1], [4, -2]), ([1, 1, 1, 0, 0], [4, -2])],
    [([0, 1, 2, 0, 0], [-4, 4, -1]), ([1, 1, 2, 0, 0], [8, -4])]]

/-- The targets `S0` of `f2a` (`s = 0`) and `f2b` (`s = 1`). -/
noncomputable def seCtS0Target : Fin 2 → LinComb := ![f2aS0Target, f2bS0Target]

/-! ### The checks -/

/-- The word of the skeleton `s`. -/
def ctS0Item (s : Fin 2) : CtItem :=
  ![([0, 1, 3, 4, 5], [20, 21], 1, [19, 21, 15, 20, 14, 21, 13, 20]),
    ([0, 1, 3, 4, 3], [20, 21], 1, [19, 20, 13, 21, 14, 21, 13, 20])] s

/-- The trace polynomials. -/
def ctS0Claim : Fin 2 → CtClaim :=
  ![([1, 1, 0, 1, 1, 1, 0, 0, 0], [
      ([], 32), ([0, 0], -8), ([0, 1], -16), ([0, 3], 8), ([0, 4], 8), ([0, 5], 8), ([1, 1], -8),
      ([1, 3], 8), ([1, 4], 8), ([1, 5], 8), ([3], -8), ([3, 4], -8), ([4], -8), ([4, 5], -8),
      ([5], -8)]),
    ([1, 1, 0, 2, 1, 0, 0, 0, 0], [
      ([], 32), ([0], -16), ([0, 1], 8), ([0, 3], -8), ([0, 4], -8), ([1], -16), ([1, 3], -8),
      ([3], -16), ([3, 3], 8), ([3, 6], 8), ([4], 16)])]

private theorem ctS0_pre (s : Fin 2) :
    ctPre [0, 1, 3, 4, ![5, 6] s] [ctS0Item s] [ctS0Claim s] = true := by
  revert s; decide +kernel

private theorem ctS0_check0 :
    ctCheckT ctKinA (ctRun (ctSel (ctS0Claim 0).1 [ctS0Item 0])) (ctS0Claim 0).2 = true := by
  decide +kernel

private theorem ctS0_check1 :
    ctCheckT ctKinH (ctRun (ctSel (ctS0Claim 1).1 [ctS0Item 1])) (ctS0Claim 1).2 = true := by
  decide +kernel

private theorem ctS0_final0 :
    ctFinal ctEmbF2a 2 [ctS0Claim 0] (seCtS0Target 0) (seCtS0Rem 0) = true := by
  decide +kernel

private theorem ctS0_final1 :
    ctFinal ctEmbF2b 2 [ctS0Claim 1] (seCtS0Target 1) (seCtS0Rem 1) = true := by
  decide +kernel

/-! ### The trace as an item -/

variable {k₁ k₂ : Fin 4 → ℂ}

private theorem s0_use {s : Fin 2} (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
    ∀ e (h : e < 9), e ∈ [0, 1, 3, 4, ![5, 6] s] →
      seTraceDen (ctFam s) k₁ k₂ 0 ⟨e, h⟩ ≠ 0 := by
  intro e h he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact fun h0 => hD 0 ((ctDen2_eq k₁ k₂ s 0).trans h0)
  · exact fun h0 => hD 1 ((ctDen2_eq k₁ k₂ s 1).trans h0)
  · exact fun h0 => hD 2 ((ctDen2_eq k₁ k₂ s 2).trans h0)
  · exact fun h0 => hD 3 ((ctDen2_eq k₁ k₂ s 3).trans h0)
  · refine fun h0 => hD 4 ((ctDen2_eq k₁ k₂ s 4).trans (Eq.trans ?_ h0))
    congr 1
    revert s
    intro s
    fin_cases s <;> intros <;> rfl

private theorem s0_num (s : Fin 2) (i : Fin 3) (σ : ℕ → Fin 4) :
    matL (letterV (ctFam s) k₁ k₂ 0) σ (10 + ctNum2 s i) =
      sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s i)) := by
  have h1 : ctNum2 s i < 10 := by revert s i; decide
  have h : letterV (ctFam s) k₁ k₂ 0 (ctNum2 s i) = seCtMom2 s k₁ k₂ (seCtSeg2 s i) := by
    funext x
    fin_cases s <;> fin_cases i <;>
      simp [letterV, ctFam, ctNum2, seCtMom2, seCtSeg2, seTraceMomentum, seTraceMomentumCoeffs,
        Fin.sum_univ_four] <;> ring
  rw [← h, sdUnitNumerator, matL, ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

private theorem s0_spin (fam : Fin 10) (σ : ℕ → Fin 4) :
    matL (letterV fam k₁ k₂ 0) σ 19 = 1 + gamma 0 := by
  have : matL (letterV fam k₁ k₂ 0) σ 19 = 1 - slashV (letterV fam k₁ k₂ 0 9) := by simp [matL]
  rw [this, ctV_nine]
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

/-- The trace of the skeleton as the contracted word. -/
private theorem s0_trace (s : Fin 2) :
    ((1 + gamma 0) * seCtSelfNum s k₁ k₂).trace = sumI [20, 21] (fun σ =>
      (prodL (letterV (ctFam s) k₁ k₂ 0) σ (ctS0Item s).2.2.2).trace) fun _ => 0 := by
  have hw : ∀ σ : ℕ → Fin 4, prodL (letterV (ctFam s) k₁ k₂ 0) σ (ctS0Item s).2.2.2 =
      (1 + gamma 0) * (gamma (σ (20 + (seCtOrd2 s 3).val)) *
        sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s 2)) * gamma (σ (20 + (seCtOrd2 s 2).val)) *
        sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s 1)) * gamma (σ (20 + (seCtOrd2 s 1).val)) *
        sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s 0)) *
        gamma (σ (20 + (seCtOrd2 s 0).val))) := by
    intro σ
    have e : (ctS0Item s).2.2.2 = [19, 20 + (seCtOrd2 s 3).val, 10 + ctNum2 s 2,
        20 + (seCtOrd2 s 2).val, 10 + ctNum2 s 1, 20 + (seCtOrd2 s 1).val, 10 + ctNum2 s 0,
        20 + (seCtOrd2 s 0).val] := by revert s; decide
    have g : ∀ n : ℕ, matL (letterV (ctFam s) k₁ k₂ 0) σ (20 + n) = gamma (σ (20 + n)) :=
      fun n => by rw [matL, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]
    simp only [prodL_cons, prodL_nil, s0_num, s0_spin, g, Matrix.mul_one, Matrix.mul_assoc]
  simp only [hw, sumI]
  rw [seCtSelfNum, Finset.mul_sum, Matrix.trace_sum,
    ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Fin.prod_univ_two]
  have hσ : ∀ c : Fin 2, Function.update (Function.update (fun _ : ℕ => (0 : Fin 4)) 21 b) 20 a
      (20 + c.val) = (finTwoArrowEquiv (Fin 4)).symm (a, b) c := by
    intro c
    fin_cases c <;> simp [Function.update]
  simp only [hσ]
  simp
  ring

/-- **The two-loop self-energy on the shell is the completed target `S0`**, at `d = 4`. -/
theorem seCtSelf_eq (s : Fin 2) (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
    seCtSelf s k₁ k₂ = -2 *
      (LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (seCtS0Target s) +
        LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (seCtS0Rem s)) := by
  have hv : seCtSelf s k₁ k₂ = ([ctS0Item s].map (ctVal (letterV (ctFam s) k₁ k₂ 0)
      (ctD (seTraceDen (ctFam s) k₁ k₂ 0)))).sum := by
    have hd : ∀ i : Fin 5, ctD (seTraceDen (ctFam s) k₁ k₂ 0) ((![0, 1, 3, 4, ![5, 6] s] :
        Fin 5 → Fin 9) i) = seCtDen2 s k₁ k₂ i := fun i => by
      rw [ctDen2_eq, ctD, dite_eq_left (Fin.isLt _)]
    have hms : ∀ s, (ctS0Item s).2.1 = [20, 21] := by decide
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    have h3 := hd 3
    have h4 := hd 4
    rw [List.map_singleton, List.sum_singleton, ctVal, seCtSelf, s0_trace,
      show dotV k₁ k₁ = seCtDen2 s k₁ k₂ 0 by simp [seCtDen2, seCtMom2],
      show dotV k₂ k₂ = seCtDen2 s k₁ k₂ 1 by simp [seCtDen2, seCtMom2], Fin.prod_univ_three]
    rw [show (ctS0Item s).2.1 = [20, 21] from hms s]
    generalize sumI _ _ _ = T
    fin_cases s
    · simp [ctS0Item, seCtSeg2, ctFam] at h0 h1 h2 h3 h4 ⊢
      rw [h0, h1, h2, h3, h4]
      exact Or.inl (by ring)
    · simp [ctS0Item, seCtSeg2, ctFam] at h0 h1 h2 h3 ⊢
      rw [h0, h1, h2, h3]
      exact Or.inl (by ring)
  rw [hv]
  revert s
  refine Fin.forall_fin_two.2 ⟨fun hD _ => ?_, fun hD _ => ?_⟩
  · refine (ctItems_sound ctKinA_ok k₁ k₂ _ (s0_use (s := 0) hD) _ _ (ctS0_pre 0) ?_).trans
      ((ctFinal_sound _ _ _ (ctEmbF2a_eq k₁ k₂) _ _ _ _ ctS0_final0).trans (by push_cast; rfl))
    simpa only [List.forall_mem_singleton] using ctS0_check0
  · refine (ctItems_sound ctKinH_ok k₁ k₂ _ (s0_use (s := 1) hD) _ _ (ctS0_pre 1) ?_).trans
      ((ctFinal_sound _ _ _ (ctEmbF2b_eq k₁ k₂) _ _ _ _ ctS0_final1).trans (by push_cast; rfl))
    simpa only [List.forall_mem_singleton] using ctS0_check1

end QED.ThreeLoopE.SetETrace

end
