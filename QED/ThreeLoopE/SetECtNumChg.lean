/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumLines
public import QED.ThreeLoopE.SetECtDens
public import QED.ThreeLoopE.SetECertF1aV0t
public import QED.ThreeLoopE.SetECertF1aV1t
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The charge projection of the vertex at zero transfer and the targets `V0t`, `V1t` at `d = 4`

`seCtChg s j` is the trace with `1 + γ⁰` of the open line of the crossed (`s = 0`) or rainbow
(`s = 1`) two-loop skeleton with `γ⁰` inserted between two propagators of the segment `j`, at the
external electron at rest, zero transfer and unit mass, with all denominators.
`seCtChgOne n` is the one-loop trace with `n` unit insertions on the line, summed over their
positions before and after `γ⁰`.

* `seCtChg_eq`: twice the sum of `seCtChg s j` over `j` is the sum of the labels of the numerator
  of `ctF₂`, at `d = 4`.
* `seCtChgOne_zero`, `seCtChgOne_one`: the same for `ctF₁` and, with the opposite sign, for `ctF₁'`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.ThreeLoopE.SetECert
open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-! ### Definitions -/

/-- The segment `i` of the two-loop skeleton `s`: a numerator, or `γ⁰` between two numerators on
the segment `j`. -/
noncomputable def seCtChgSeg (s : Fin 2) (j : Fin 3) (k₁ k₂ : Fin 4 → ℂ) (i : Fin 3) :
    SeSpinMatrix :=
  let q := sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s i))
  if i = j then q * gamma 0 * q else q

/-- The open line of the two-loop skeleton `s` with `γ⁰` in segment `j`, photon indices contracted,
without denominators; vertices from the incoming end on the right. -/
noncomputable def seCtChgNum (s : Fin 2) (j : Fin 3) (k₁ k₂ : Fin 4 → ℂ) : SeSpinMatrix :=
  let q := seCtChgSeg s j k₁ k₂
  ∑ r : Fin 2 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
    (gamma (r (seCtOrd2 s 3)) * q 2 * gamma (r (seCtOrd2 s 2)) * q 1 * gamma (r (seCtOrd2 s 1)) *
      q 0 * gamma (r (seCtOrd2 s 0)))

/-- The trace with `1 + γ⁰` of the two-loop skeleton `s` with `γ⁰` in segment `j`, with all
denominators. -/
noncomputable def seCtChg (s : Fin 2) (j : Fin 3) (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  (dotV k₁ k₁ * dotV k₂ k₂)⁻¹ *
    ((∏ i, seCtDen2 s k₁ k₂ (seCtSeg2 s i)) * seCtDen2 s k₁ k₂ (seCtSeg2 s j))⁻¹ *
      ((1 + gamma 0) * seCtChgNum s j k₁ k₂).trace

/-- The open line of the one-loop vertex at zero transfer with `n` unit insertions. -/
noncomputable def seCtChgOneNum (n : ℕ) (k : Fin 4 → ℂ) : SeSpinMatrix :=
  let q := sdUnitNumerator (sdUnitRestMomentum - k)
  ∑ r : Fin 4, sdTraceMetricSign r •
    (gamma r * (∑ a ∈ Finset.range (n + 1), q ^ (a + 1) * gamma 0 * q ^ (n - a + 1)) * gamma r)

/-- The trace with `1 + γ⁰` of the one-loop vertex at zero transfer with `n` unit insertions. -/
noncomputable def seCtChgOne (n : ℕ) (k : Fin 4 → ℂ) : ℂ :=
  (dotV k k)⁻¹ * (seCtDen1 k 1 ^ (n + 2))⁻¹ * ((1 + gamma 0) * seCtChgOneNum n k).trace

/-- The labels of the numerator of `ctF₂`, for `f2a` (`s = 0`) and `f2b` (`s = 1`). -/
noncomputable def ctChgLab (s : Fin 2) : LinComb :=
  ![f2aV0tTarget ++ ctF2aV0tRem, f2bV0tTarget ++ F2bBare.v0tCompletion] s

/-! ### The checks -/

/-- The letters of a segment. The letter `9` is `-γ⁰`. -/
def ctChgSegW (s : Fin 2) (j i : Fin 3) : List ℕ :=
  if i = j then [10 + ctNum2 s i, 9, 10 + ctNum2 s i] else [10 + ctNum2 s i]

/-- The word of the skeleton `(s, j)`, with the factor `2`. -/
def ctChgItem (s : Fin 2) (j : Fin 3) : CtItem :=
  ([0, 1, ctNum2 s 0, ctNum2 s 1, ctNum2 s 2, ctNum2 s j], [20, 21], -2,
    [19, 20 + (seCtOrd2 s 3).val] ++ ctChgSegW s j 2 ++ [20 + (seCtOrd2 s 2).val] ++
      ctChgSegW s j 1 ++ [20 + (seCtOrd2 s 1).val] ++ ctChgSegW s j 0 ++
        [20 + (seCtOrd2 s 0).val])

/-- The words of the skeleton `s`. -/
def ctChgItems (s : Fin 2) : List CtItem := [ctChgItem s 0, ctChgItem s 1, ctChgItem s 2]

/-- The words of the one-loop vertex. -/
def ctChgOneItems : Fin 2 → List CtItem :=
  ![[([0, 3, 3], [20], -2, [19, 20, 13, 9, 13, 20])],
    [([0, 3, 3, 3], [20], -2, [19, 20, 13, 9, 13, 13, 20]),
      ([0, 3, 3, 3], [20], -2, [19, 20, 13, 13, 9, 13, 20])]]

/-- A trace polynomial. -/
def ctChgOneClaim0 : CtClaim :=
  ([1, 0, 0, 2, 0, 0, 0, 0, 0],
    [([], -32), ([0, 0], 8), ([0, 3], -16), ([3], 16), ([3, 3], 8)])

/-- A trace polynomial. -/
def ctChgOneClaim1 : CtClaim :=
  ([1, 0, 0, 3, 0, 0, 0, 0, 0],
    [([], -128), ([0, 0], 32), ([0, 3], -32), ([3], 96)])

/-- A trace polynomial. -/
def ctChgClaimA0 : CtClaim :=
  ([1, 1, 0, 2, 1, 1, 0, 0, 0],
    [([], 128), ([0], 64), ([0, 0], -32), ([0, 0, 0], -16), ([0, 0, 1], -32), ([0, 0, 3], 32), ([0,
      0, 4], 16), ([0, 0, 5], 16), ([0, 1], -64), ([0, 1, 1], -16), ([0, 1, 3], 32), ([0, 1, 4],
      16), ([0, 1, 5], 16), ([0, 3, 3], -16), ([0, 3, 4], -32), ([0, 4], 16), ([0, 4, 5], -16),
      ([0, 5], 16), ([1, 1], -32), ([1, 3, 4], -16), ([1, 3, 5], 16), ([1, 4], 32), ([1, 5], 32),
      ([3], -64), ([3, 3], 32), ([3, 3, 4], 16), ([3, 3, 5], -16), ([3, 4], -16), ([3, 4, 5], 16),
      ([3, 5], 48), ([3, 5, 5], -16), ([4], -32), ([4, 5], -32), ([5], -32)])

/-- A trace polynomial. -/
def ctChgClaimA1 : CtClaim :=
  ([1, 1, 0, 1, 2, 1, 0, 0, 0],
    [([], 128), ([0], 64), ([0, 0], -32), ([0, 0, 0], -16), ([0, 0, 1], -48), ([0, 0, 3], 32), ([0,
      0, 4], 16), ([0, 0, 5], 32), ([0, 1], -64), ([0, 1, 1], -48), ([0, 1, 3], 64), ([0, 1, 4],
      32), ([0, 1, 5], 64), ([0, 3], 16), ([0, 3, 3], -16), ([0, 3, 4], -32), ([0, 3, 5], -32),
      ([0, 4, 5], -32), ([0, 5], 16), ([0, 5, 5], -16), ([1], 64), ([1, 1], -32), ([1, 1, 1], -16),
      ([1, 1, 3], 32), ([1, 1, 4], 16), ([1, 1, 5], 32), ([1, 3], 16), ([1, 3, 3], -16), ([1, 3,
      4], -32), ([1, 3, 5], -32), ([1, 4, 5], -32), ([1, 5], 16), ([1, 5, 5], -16), ([3], -96),
      ([3, 3], 16), ([3, 3, 4], 16), ([3, 4], -32), ([3, 4, 5], 32), ([3, 5], 32), ([4, 4], 32),
      ([4, 5], -32), ([4, 5, 5], 16), ([5], -96), ([5, 5], 16)])

/-- A trace polynomial. -/
def ctChgClaimA2 : CtClaim :=
  ([1, 1, 0, 1, 1, 2, 0, 0, 0],
    [([], 128), ([0, 0], -32), ([0, 0, 1], -16), ([0, 1], -64), ([0, 1, 1], -32), ([0, 1, 3], 16),
      ([0, 1, 4], 16), ([0, 1, 5], 32), ([0, 3], 32), ([0, 3, 5], 16), ([0, 4], 32), ([0, 4, 5],
      -16), ([1], 64), ([1, 1], -32), ([1, 1, 1], -16), ([1, 1, 3], 16), ([1, 1, 4], 16), ([1, 1,
      5], 32), ([1, 3], 16), ([1, 3, 4], -16), ([1, 4], 16), ([1, 4, 5], -32), ([1, 5, 5], -16),
      ([3], -32), ([3, 3, 5], -16), ([3, 4], -32), ([3, 4, 5], 16), ([3, 5], 48), ([3, 5, 5], -16),
      ([4], -32), ([4, 5], -16), ([4, 5, 5], 16), ([5], -64), ([5, 5], 32)])

/-- A trace polynomial. -/
def ctChgClaimB0 : CtClaim :=
  ([1, 1, 0, 3, 1, 0, 0, 0, 0],
    [([], 256), ([0, 0], -64), ([0, 0, 1], 32), ([0, 0, 3], -32), ([0, 0, 4], -32), ([0, 1, 3],
      -64), ([0, 3], 64), ([0, 3, 3], 64), ([0, 3, 4], 32), ([0, 3, 6], 32), ([1], -128), ([1, 3],
      32), ([1, 3, 3], 32), ([3], -192), ([3, 3], -32), ([3, 3, 3], -32), ([3, 3, 6], -32), ([3,
      4], -32), ([4], 128)])

/-- A trace polynomial. -/
def ctChgClaimB1 : CtClaim :=
  ([1, 1, 0, 2, 2, 0, 0, 0, 0],
    [([], 128), ([0], -64), ([0, 0, 4], 16), ([0, 1], 32), ([0, 1, 4], -16), ([0, 1, 6], 16), ([0,
      3], -32), ([0, 3, 4], -16), ([0, 3, 6], -16), ([0, 4, 4], 16), ([0, 4, 6], -16), ([0, 6],
      -32), ([1], -64), ([1, 3], -32), ([1, 3, 4], 16), ([1, 3, 6], -16), ([1, 4], 32), ([1, 6],
      -32), ([3], -64), ([3, 3], 32), ([3, 3, 6], 16), ([3, 4], 64), ([3, 4, 6], -16), ([3, 6, 6],
      16), ([4], -64), ([4, 4], -32), ([4, 6], 32), ([6], 64)])

/-- The trace polynomials of the skeletons. -/
def ctChgClaims : Fin 2 → List CtClaim :=
  ![[ctChgClaimA0, ctChgClaimA1, ctChgClaimA2], [ctChgClaimB0, ctChgClaimB1]]

private theorem chg_pre (s : Fin 2) :
    ctPre [0, 1, 3, 4, ![5, 6] s] (ctChgItems s) (ctChgClaims s) = true := by
  revert s; decide +kernel

private theorem chg_A0 :
    ctCheckT ctKinA (ctRun (ctSel ctChgClaimA0.1 (ctChgItems 0))) ctChgClaimA0.2 = true := by
  decide +kernel

private theorem chg_A1 :
    ctCheckT ctKinA (ctRun (ctSel ctChgClaimA1.1 (ctChgItems 0))) ctChgClaimA1.2 = true := by
  decide +kernel

private theorem chg_A2 :
    ctCheckT ctKinA (ctRun (ctSel ctChgClaimA2.1 (ctChgItems 0))) ctChgClaimA2.2 = true := by
  decide +kernel

private theorem chg_B0 :
    ctCheckT ctKinH (ctRun (ctSel ctChgClaimB0.1 (ctChgItems 1))) ctChgClaimB0.2 = true := by
  decide +kernel

private theorem chg_B1 :
    ctCheckT ctKinH (ctRun (ctSel ctChgClaimB1.1 (ctChgItems 1))) ctChgClaimB1.2 = true := by
  decide +kernel

private theorem chg_finalA :
    ctFinal ctEmbF2a (-1) (ctChgClaims 0) f2aV0tTarget ctF2aV0tRem = true := by decide +kernel

private theorem chg_finalB :
    ctFinal ctEmbF2b (-1) (ctChgClaims 1) f2bV0tTarget F2bBare.v0tCompletion = true := by
  decide +kernel

private theorem chg_one_pre0 : ctPre [0, 3] (ctChgOneItems 0) [ctChgOneClaim0] = true := by
  decide +kernel

private theorem chg_one_pre1 : ctPre [0, 3] (ctChgOneItems 1) [ctChgOneClaim1] = true := by
  decide +kernel

private theorem chg_one0 : ctCheckT ctKinA (ctRun (ctSel ctChgOneClaim0.1 (ctChgOneItems 0)))
    ctChgOneClaim0.2 = true := by decide +kernel

private theorem chg_one1 : ctCheckT ctKinA (ctRun (ctSel ctChgOneClaim1.1 (ctChgOneItems 1)))
    ctChgOneClaim1.2 = true := by decide +kernel

private theorem chg_one_final0 :
    ctFinal ctEmbF1a (-1) [ctChgOneClaim0] f1aV0tTarget ctF1aV0tRem = true := by decide +kernel

private theorem chg_one_final1 :
    ctFinal ctEmbF1a 1 [ctChgOneClaim1] f1aV1tTarget [] = true := by decide +kernel

/-! ### The traces as items -/

private theorem eval_append (J : List ℤ → ℂ) (x : ℂ) (S T : LinComb) :
    LinComb.eval J x (S ++ T) = LinComb.eval J x S + LinComb.eval J x T := by
  simp [LinComb.eval_eq_sum]

variable {k₁ k₂ : Fin 4 → ℂ}

private theorem chg_use {s : Fin 2} (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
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

private theorem chg_num (s : Fin 2) (i : Fin 3) (σ : ℕ → Fin 4) :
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

private theorem chg_nine (fam : Fin 10) (σ : ℕ → Fin 4) :
    matL (letterV fam k₁ k₂ 0) σ 9 = -gamma 0 := by
  have : matL (letterV fam k₁ k₂ 0) σ 9 = slashV (letterV fam k₁ k₂ 0 9) := by simp [matL]
  rw [this, ctV_nine]
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

private theorem chg_spin (fam : Fin 10) (σ : ℕ → Fin 4) :
    matL (letterV fam k₁ k₂ 0) σ 19 = 1 + gamma 0 := by
  have : matL (letterV fam k₁ k₂ 0) σ 19 = 1 - slashV (letterV fam k₁ k₂ 0 9) := by simp [matL]
  rw [this, ctV_nine]
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

private theorem prodL_app (v : ℕ → Fin 4 → ℂ) (σ : ℕ → Fin 4) (a b : List ℕ) :
    prodL v σ (a ++ b) = prodL v σ a * prodL v σ b := by simp [prodL]

private theorem chg_segW (s : Fin 2) (j i : Fin 3) (σ : ℕ → Fin 4) :
    prodL (letterV (ctFam s) k₁ k₂ 0) σ (ctChgSegW s j i) =
      (if i = j then (-1 : ℂ) else 1) • seCtChgSeg s j k₁ k₂ i := by
  unfold ctChgSegW seCtChgSeg
  split_ifs <;> simp [prodL_cons, prodL_nil, chg_num, chg_nine, Matrix.mul_assoc]

/-- The trace of the skeleton as the contracted word. -/
private theorem chg_trace (s : Fin 2) (j : Fin 3) :
    -((1 + gamma 0) * seCtChgNum s j k₁ k₂).trace = sumI [20, 21] (fun σ =>
      (prodL (letterV (ctFam s) k₁ k₂ 0) σ (ctChgItem s j).2.2.2).trace) fun _ => 0 := by
  have hw : ∀ σ : ℕ → Fin 4, prodL (letterV (ctFam s) k₁ k₂ 0) σ (ctChgItem s j).2.2.2 =
      (-1 : ℂ) • ((1 + gamma 0) * (gamma (σ (20 + (seCtOrd2 s 3).val)) *
        seCtChgSeg s j k₁ k₂ 2 * gamma (σ (20 + (seCtOrd2 s 2).val)) *
        seCtChgSeg s j k₁ k₂ 1 * gamma (σ (20 + (seCtOrd2 s 1).val)) *
        seCtChgSeg s j k₁ k₂ 0 * gamma (σ (20 + (seCtOrd2 s 0).val)))) := by
    intro σ
    have g : ∀ n : ℕ, matL (letterV (ctFam s) k₁ k₂ 0) σ (20 + n) = gamma (σ (20 + n)) :=
      fun n => by rw [matL, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [ctChgItem, prodL_app, chg_segW, prodL_cons, prodL_nil, chg_spin, g, Matrix.mul_one]
    generalize seCtChgSeg s j k₁ k₂ = q
    fin_cases j <;> simp [Matrix.mul_assoc]
  simp only [hw, sumI, Matrix.trace_smul]
  rw [seCtChgNum, Finset.mul_sum, Matrix.trace_sum,
    ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Fin.prod_univ_two]
  have hσ : ∀ c : Fin 2, Function.update (Function.update (fun _ : ℕ => (0 : Fin 4)) 21 b) 20 a
      (20 + c.val) = (finTwoArrowEquiv (Fin 4)).symm (a, b) c := by
    intro c
    fin_cases c <;> simp [Function.update]
  simp only [hσ]
  simp
  ring

private theorem chg_val (s : Fin 2) (j : Fin 3) : 2 * seCtChg s j k₁ k₂ =
    ctVal (letterV (ctFam s) k₁ k₂ 0) (ctD (seTraceDen (ctFam s) k₁ k₂ 0)) (ctChgItem s j) := by
  have hd : ∀ i : Fin 5, ctD (seTraceDen (ctFam s) k₁ k₂ 0) ((![0, 1, 3, 4, ![5, 6] s] :
      Fin 5 → Fin 9) i) = seCtDen2 s k₁ k₂ i := fun i => by
    rw [ctDen2_eq, ctD, dite_eq_left (Fin.isLt _)]
  have hs : ∀ i : Fin 3, ctD (seTraceDen (ctFam s) k₁ k₂ 0) (ctNum2 s i) =
      seCtDen2 s k₁ k₂ (seCtSeg2 s i) := fun i => by
    have h : ∀ (s : Fin 2) (i : Fin 3), ctNum2 s i =
        ((![0, 1, 3, 4, ![5, 6] s] : Fin 5 → Fin 9) (seCtSeg2 s i)).val := by decide
    rw [← hd, h s i]
  have h0 : ctD (seTraceDen (ctFam s) k₁ k₂ 0) 0 = dotV k₁ k₁ :=
    (hd 0).trans (by simp [seCtDen2, seCtMom2])
  have h1 : ctD (seTraceDen (ctFam s) k₁ k₂ 0) 1 = dotV k₂ k₂ :=
    (hd 1).trans (by simp [seCtDen2, seCtMom2])
  rw [ctVal, show (ctChgItem s j).2.1 = [20, 21] from rfl, ← chg_trace, seCtChg,
    Fin.prod_univ_three]
  simp only [ctChgItem, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, h1, hs,
    mul_inv]
  push_cast
  ring

/-- **The charge projection at two loops is the numerator of `ctF₂`**, at `d = 4`. -/
theorem seCtChg_eq (s : Fin 2) (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
    2 * ∑ j, seCtChg s j k₁ k₂ =
      LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (ctChgLab s) := by
  have hv : 2 * ∑ j, seCtChg s j k₁ k₂ = ((ctChgItems s).map (ctVal (letterV (ctFam s) k₁ k₂ 0)
      (ctD (seTraceDen (ctFam s) k₁ k₂ 0)))).sum := by
    simp only [Fin.sum_univ_three, mul_add, chg_val, ctChgItems, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rw [hv]
  revert s
  refine Fin.forall_fin_two.2 ⟨fun hD _ => ?_, fun hD _ => ?_⟩
  · refine (ctItems_sound ctKinA_ok k₁ k₂ _ (chg_use (s := 0) hD) _ _ (chg_pre 0) ?_).trans
      ((ctFinal_sound _ _ _ (ctEmbF2a_eq k₁ k₂) _ _ _ _ chg_finalA).trans ?_)
    · simp only [ctChgClaims, Matrix.cons_val_zero, List.forall_mem_cons]
      exact ⟨chg_A0, chg_A1, chg_A2, by simp⟩
    · exact Eq.trans (by push_cast; ring) (eval_append _ _ f2aV0tTarget ctF2aV0tRem).symm
  · refine (ctItems_sound ctKinH_ok k₁ k₂ _ (chg_use (s := 1) hD) _ _ (chg_pre 1) ?_).trans
      ((ctFinal_sound _ _ _ (ctEmbF2b_eq k₁ k₂) _ _ _ _ chg_finalB).trans ?_)
    · change ∀ c ∈ [ctChgClaimB0, ctChgClaimB1], _
      simp only [List.forall_mem_cons]
      exact ⟨chg_B0, chg_B1, by simp⟩
    · exact Eq.trans (by push_cast; ring)
        (eval_append _ _ f2bV0tTarget F2bBare.v0tCompletion).symm

/-! ### One loop -/

variable {k : Fin 4 → ℂ}

private theorem chg_one_use (hD : ∀ i, seCtDen1 k i ≠ 0) :
    ∀ e (h : e < 9), e ∈ [0, 3] → seTraceDen 0 k 0 0 ⟨e, h⟩ ≠ 0 := by
  intro e h he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun h0 => hD 0 ((ctDen1_eq k 0 0).trans h0)
  · exact fun h0 => hD 1 ((ctDen1_eq k 0 1).trans h0)

private theorem chg_one_val (n : Fin 2) : 2 * seCtChgOne n k =
    ((ctChgOneItems n).map (ctVal (letterV 0 k 0 0) (ctD (seTraceDen 0 k 0 0)))).sum := by
  have h0 : ctD (seTraceDen 0 k 0 0) 0 = dotV k k := (ctDen1_eq k 0 0).symm
  have h1 : ctD (seTraceDen 0 k 0 0) 3 = seCtDen1 k 1 := (ctDen1_eq k 0 1).symm
  have h13 : ∀ σ, matL (letterV 0 k 0 0) σ 13 = sdUnitNumerator (sdUnitRestMomentum - k) :=
    fun σ => (chg_num (k₁ := k) (k₂ := 0) 0 0 σ).trans rfl
  have h20 : ∀ σ : ℕ → Fin 4, matL (letterV 0 k 0 0) σ 20 = gamma (σ 20) := fun σ => by
    simp [matL]
  revert n
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [ctChgOneItems, ctVal, h0, h1, seCtChgOne, seCtChgOneNum, sumI, prodL_cons, prodL_nil,
      chg_spin, chg_nine, h13, h20, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_assoc, pow_succ]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · simp [ctChgOneItems, ctVal, h0, h1, seCtChgOne, seCtChgOneNum, sumI, prodL_cons, prodL_nil,
      chg_spin, chg_nine, h13, h20, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_assoc, pow_succ,
      Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul]
    ring_nf
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- **The one-loop charge projection is the numerator of `ctF₁`**, at `d = 4`. -/
theorem seCtChgOne_zero (hD : ∀ i, seCtDen1 k i ≠ 0) : 2 * seCtChgOne 0 k =
    LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 (f1aV0tTarget ++ ctF1aV0tRem) := by
  refine (chg_one_val 0).trans ((ctItems_sound ctKinA_ok k 0 _ (chg_one_use hD) _ _
    chg_one_pre0 ?_).trans ((ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ chg_one_final0).trans
      ?_))
  · simpa only [List.forall_mem_singleton] using chg_one0
  · rw [eval_append]
    push_cast
    ring

/-- **The one-loop charge projection with one unit insertion is minus the numerator of `ctF₁'`**,
at `d = 4`. -/
theorem seCtChgOne_one (hD : ∀ i, seCtDen1 k i ≠ 0) : 2 * seCtChgOne 1 k =
    -LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 f1aV1tTarget := by
  refine (chg_one_val 1).trans ((ctItems_sound ctKinA_ok k 0 _ (chg_one_use hD) _ _
    chg_one_pre1 ?_).trans ((ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ chg_one_final1).trans
      (by simp)))
  simpa only [List.forall_mem_singleton] using chg_one1

end QED.ThreeLoopE.SetETrace

end
