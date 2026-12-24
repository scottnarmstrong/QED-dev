/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumF1aV0
public import QED.ThreeLoopE.SetECtNumF1aV1
public import QED.ThreeLoopE.SetECtNumF1aV2
public import QED.ThreeLoopE.SetECtNumF2aV0
public import QED.ThreeLoopE.SetECtNumF2aV1
public import QED.ThreeLoopE.SetECtNumF2bV0
public import QED.ThreeLoopE.SetECtNumF2bV1
import Mathlib.Tactic.LinearCombination

/-!
# The counterterm classes of set (e) and the lower-loop certificate targets at `d = 4`

For the 71 counterterm graphs of `QED.ChainProof.SetEEnum`, the soft Pauli traces of
`QED/ThreeLoopE/SetECtNumDefs.lean`, summed over each class, are combinations of the targets of the
pieces `f1aV0p`, `f1aV1p`, `f1aV2p`, `f2aV0p`, `f2aV1p`, `f2bV0p`, `f2bV1p` at
`d = 4`. The target of a piece is completed by the scaleless terms that the certificate drops
(`ctF1aV0Rem`, …); each of their labels lies in a declared zero sector (`ctF1aV0Rem_scaleless`, …).
The factor `48` is the one of the ten three-loop families.

With `μ = δm - δ₂`, the multipliers of the pieces are:

| classes | multiplier of `V0` | of `V1` | of `V2` |
| --- | --- | --- | --- |
| `seTwoG` (15 for each skeleton) | `5 δ₁` | | |
| `seTwoF` (12 for each skeleton) | `-4 δ₂` | `μ` | |
| `seOneGG` | `3 δ₁²` | | |
| `seOneGF` | `-6 δ₁ δ₂` | `3 δ₁ μ` | |
| `seOneFF` | `3 δ₂²` | `-3 δ₂ μ` | `μ²` |
| `repS2`, `repS3`, `repS4` (level `1`) | `3 δ₁` | | |
| `repS0`, `repS1` (level `1`) | `-2 δ₂` | `μ` | |

The denominators are the mostly-plus ones; `seCtEvalKira` evaluates a label of the certificates.
These are identities of integrands: nothing is said here about integrals or about the values of
the counterterms.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace

open Check QED.Algebra.IBPCert QED.ThreeLoopE.SetECert

/-! ### The completed targets -/

/-- The completed target of `f1a` with `n = 0, 1, 2` unit insertions, at `d = 4`. -/
noncomputable def seCtTarget1 (n : Fin 3) (k : Fin 4 → ℂ) : ℂ :=
  LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 (![f1aV0pTarget, f1aV1pTarget, f1aV2pTarget] n) +
    LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 (![ctF1aV0Rem, ctF1aV1Rem, ctF1aV2Rem] n)

/-- The completed target of `f2a` (`s = 0`) or `f2b` (`s = 1`) with `n = 0, 1` unit insertions, at
`d = 4`. -/
noncomputable def seCtTarget2 (s n : Fin 2) (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4
      (![![f2aV0pTarget, f2aV1pTarget], ![f2bV0pTarget, f2bV1pTarget]] s n) +
    LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4
      (![![ctF2aV0Rem, ctF2aV1Rem], ![ctF2bV0Rem, ctF2bV1Rem]] s n)

/-! ### The seven pieces -/

variable {k k₁ k₂ : Fin 4 → ℂ}

private theorem ctUse2 {s : Fin 2} (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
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

private theorem ctUse1 (hD : ∀ i, seCtDen1 k i ≠ 0) :
    ∀ e (h : e < 9), e ∈ [0, 3] → seTraceDen 0 k 0 0 ⟨e, h⟩ ≠ 0 := by
  intro e h he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun h0 => hD 0 ((ctDen1_eq k 0 0).trans h0)
  · exact fun h0 => hD 1 ((ctDen1_eq k 0 1).trans h0)

private theorem ctF2aV0_value (hD : ∀ i, seCtDen2 0 k₁ k₂ i ≠ 0) :
    (ctF2aV0Items.map (ctVal (letterV 0 k₁ k₂ 0) (ctD (seTraceDen 0 k₁ k₂ 0)))).sum =
      -((-2 : ℤ) : ℂ) *
        (LinComb.eval (seCtEvalKira (seCtDen2 0 k₁ k₂)) 4 f2aV0pTarget +
          LinComb.eval (seCtEvalKira (seCtDen2 0 k₁ k₂)) 4 ctF2aV0Rem) :=
  (ctItems_sound ctKinA_ok k₁ k₂ [0, 1, 3, 4, 5] (ctUse2 (s := 0) hD) _ _
    ctF2aV0_pre ctF2aV0_checks).trans
    (ctFinal_sound _ _ _ (ctEmbF2a_eq k₁ k₂) _ _ _ _ ctF2aV0_final)

private theorem ctF2bV0_value (hD : ∀ i, seCtDen2 1 k₁ k₂ i ≠ 0) :
    (ctF2bV0Items.map (ctVal (letterV 7 k₁ k₂ 0) (ctD (seTraceDen 7 k₁ k₂ 0)))).sum =
      -((-2 : ℤ) : ℂ) *
        (LinComb.eval (seCtEvalKira (seCtDen2 1 k₁ k₂)) 4 f2bV0pTarget +
          LinComb.eval (seCtEvalKira (seCtDen2 1 k₁ k₂)) 4 ctF2bV0Rem) :=
  (ctItems_sound ctKinH_ok k₁ k₂ [0, 1, 3, 4, 6] (ctUse2 (s := 1) hD) _ _
    ctF2bV0_pre ctF2bV0_checks).trans
    (ctFinal_sound _ _ _ (ctEmbF2b_eq k₁ k₂) _ _ _ _ ctF2bV0_final)

private theorem ctF2aV1_value (hD : ∀ i, seCtDen2 0 k₁ k₂ i ≠ 0) :
    (ctF2aV1Items.map (ctVal (letterV 0 k₁ k₂ 0) (ctD (seTraceDen 0 k₁ k₂ 0)))).sum =
      -((2 : ℤ) : ℂ) *
        (LinComb.eval (seCtEvalKira (seCtDen2 0 k₁ k₂)) 4 f2aV1pTarget +
          LinComb.eval (seCtEvalKira (seCtDen2 0 k₁ k₂)) 4 ctF2aV1Rem) :=
  (ctItems_sound ctKinA_ok k₁ k₂ [0, 1, 3, 4, 5] (ctUse2 (s := 0) hD) _ _
    ctF2aV1_pre ctF2aV1_checks).trans
    (ctFinal_sound _ _ _ (ctEmbF2a_eq k₁ k₂) _ _ _ _ ctF2aV1_final)

private theorem ctF2bV1_value (hD : ∀ i, seCtDen2 1 k₁ k₂ i ≠ 0) :
    (ctF2bV1Items.map (ctVal (letterV 7 k₁ k₂ 0) (ctD (seTraceDen 7 k₁ k₂ 0)))).sum =
      -((2 : ℤ) : ℂ) *
        (LinComb.eval (seCtEvalKira (seCtDen2 1 k₁ k₂)) 4 f2bV1pTarget +
          LinComb.eval (seCtEvalKira (seCtDen2 1 k₁ k₂)) 4 ctF2bV1Rem) :=
  (ctItems_sound ctKinH_ok k₁ k₂ [0, 1, 3, 4, 6] (ctUse2 (s := 1) hD) _ _
    ctF2bV1_pre ctF2bV1_checks).trans
    (ctFinal_sound _ _ _ (ctEmbF2b_eq k₁ k₂) _ _ _ _ ctF2bV1_final)

/-- **The two-loop skeletons without insertion.** -/
theorem seCtTwoU_zero (s : Fin 2) (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
    48 * ∑ j, seCtTwoU s j 0 k₁ k₂ = seCtTarget2 s 0 k₁ k₂ := by
  have h0 : ∀ s, ∑ j, ((ctIns2 0).map fun m => seCtTwoU s j m k₁ k₂).sum =
      ∑ j, seCtTwoU s j 0 k₁ k₂ := fun s => by simp [ctIns2]
  revert s
  refine Fin.forall_fin_two.2 ⟨fun hD => ?_, fun hD => ?_⟩
  · have h1 := (ctTwoU_sum k₁ k₂ 0 0).trans (ctF2aV0_value hD)
    rw [h0] at h1
    change _ = (LinComb.eval _ 4 f2aV0pTarget + LinComb.eval _ 4 ctF2aV0Rem)
    push_cast at h1
    linear_combination h1 / 2
  · have h1 := (ctTwoU_sum k₁ k₂ 1 0).trans (ctF2bV0_value hD)
    rw [h0] at h1
    change _ = (LinComb.eval _ 4 f2bV0pTarget + LinComb.eval _ 4 ctF2bV0Rem)
    push_cast at h1
    linear_combination h1 / 2

/-- **The two-loop skeletons with one unit insertion.** -/
theorem seCtTwoU_one (s : Fin 2) (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) :
    48 * ∑ j, ∑ l, seCtTwoU s j (Pi.single l 1) k₁ k₂ = -seCtTarget2 s 1 k₁ k₂ := by
  have h0 : ∀ s, ∑ j, ((ctIns2 1).map fun m => seCtTwoU s j m k₁ k₂).sum =
      ∑ j, ∑ l, seCtTwoU s j (Pi.single l 1) k₁ k₂ := fun s => by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ctIns2, one_ne_zero, ite_false, List.map_map, Function.comp_def]
    exact (Fin.sum_univ_def _).symm
  revert s
  refine Fin.forall_fin_two.2 ⟨fun hD => ?_, fun hD => ?_⟩
  · have h1 := (ctTwoU_sum k₁ k₂ 0 1).trans (ctF2aV1_value hD)
    rw [h0] at h1
    change _ = -(LinComb.eval _ 4 f2aV1pTarget + LinComb.eval _ 4 ctF2aV1Rem)
    push_cast at h1
    linear_combination h1 / 2
  · have h1 := (ctTwoU_sum k₁ k₂ 1 1).trans (ctF2bV1_value hD)
    rw [h0] at h1
    change _ = -(LinComb.eval _ 4 f2bV1pTarget + LinComb.eval _ 4 ctF2bV1Rem)
    push_cast at h1
    linear_combination h1 / 2

/-- **The one-loop vertex without insertion.** -/
theorem seCtOneU_zero (hD : ∀ i, seCtDen1 k i ≠ 0) :
    48 * seCtOneU 0 k = seCtTarget1 0 k := by
  have h := ctOneU_sum k 0 0
  have h1 := ctItems_sound ctKinA_ok k 0 _ (ctUse1 hD) _ _ ctF1aV0_pre ctF1aV0_checks
  have h2 := ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ ctF1aV0_final
  have h3 := h.trans (h1.trans h2)
  simp [ctIns1] at h3
  change _ = LinComb.eval _ 4 f1aV0pTarget + LinComb.eval _ 4 ctF1aV0Rem
  linear_combination h3 / 2

/-- **The one-loop vertex with one unit insertion.** -/
theorem seCtOneU_one (hD : ∀ i, seCtDen1 k i ≠ 0) :
    48 * (seCtOneU ![1, 0] k + seCtOneU ![0, 1] k) = -seCtTarget1 1 k := by
  have h := ctOneU_sum k 0 1
  have h1 := ctItems_sound ctKinA_ok k 0 _ (ctUse1 hD) _ _ ctF1aV1_pre ctF1aV1_checks
  have h2 := ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ ctF1aV1_final
  have h3 := h.trans (h1.trans h2)
  simp [ctIns1] at h3
  change _ = -(LinComb.eval _ 4 f1aV1pTarget + LinComb.eval _ 4 ctF1aV1Rem)
  linear_combination h3 / 2

/-- **The one-loop vertex with two unit insertions.** -/
theorem seCtOneU_two (hD : ∀ i, seCtDen1 k i ≠ 0) :
    48 * (seCtOneU ![2, 0] k + seCtOneU ![1, 1] k + seCtOneU ![0, 2] k) = seCtTarget1 2 k := by
  have h := ctOneU_sum k 0 2
  have h1 := ctItems_sound ctKinA_ok k 0 _ (ctUse1 hD) _ _ ctF1aV2_pre ctF1aV2_checks
  have h2 := ctFinal_sound _ _ _ (ctEmbF1a_eq k 0) _ _ _ _ ctF1aV2_final
  have h3 := h.trans (h1.trans h2)
  simp [ctIns1] at h3
  change _ = LinComb.eval _ 4 f1aV2pTarget + LinComb.eval _ 4 ctF1aV2Rem
  linear_combination h3 / 2

/-! ### The classes -/

/-- **`seTwoG`**: a level-`0` `gaugeCt` on the two-loop skeleton `s`. -/
theorem seCtTwoG_sum (s : Fin 2) (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) (δ₁ : ℂ) :
    48 * ∑ j, ∑ v, seCtTwoG s j v δ₁ k₁ k₂ = 5 * δ₁ * seCtTarget2 s 0 k₁ k₂ := by
  simp only [seCtTwoG_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  push_cast
  linear_combination 5 * δ₁ * seCtTwoU_zero s hD

/-- **`seTwoF`**: a level-`0` `fermionCt` on the two-loop skeleton `s`. -/
theorem seCtTwoF_sum (s : Fin 2) (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0) (δ₂ δm : ℂ) :
    48 * ∑ j, ∑ l, seCtTwoF s j l δ₂ δm k₁ k₂ =
      -4 * δ₂ * seCtTarget2 s 0 k₁ k₂ + (δm - δ₂) * seCtTarget2 s 1 k₁ k₂ := by
  simp only [seCtTwoF_eq hD, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  linear_combination -4 * δ₂ * seCtTwoU_zero s hD + (δ₂ - δm) * seCtTwoU_one s hD

private theorem single_zero : (Pi.single 0 1 : Fin 2 → ℕ) = ![1, 0] := by decide

private theorem single_one : (Pi.single 1 1 : Fin 2 → ℕ) = ![0, 1] := by decide

/-- **`seOneGG`**: two level-`0` `gaugeCt` on the one-loop vertex. -/
theorem seCtOneGG_sum (hD : ∀ i, seCtDen1 k i ≠ 0) (δ₁ : ℂ) :
    48 * ∑ v, seCtOneGG v δ₁ k = 3 * δ₁ ^ 2 * seCtTarget1 0 k := by
  simp only [seCtOneGG_eq, Fin.sum_univ_three]
  linear_combination 3 * δ₁ ^ 2 * seCtOneU_zero hD

/-- **`seOneGF`**: a level-`0` `gaugeCt` and a level-`0` `fermionCt` on the one-loop vertex. -/
theorem seCtOneGF_sum (hD : ∀ i, seCtDen1 k i ≠ 0) (δ₁ δ₂ δm : ℂ) :
    48 * ∑ v, ∑ l, seCtOneGF v l δ₁ δ₂ δm k =
      -6 * δ₁ * δ₂ * seCtTarget1 0 k + 3 * δ₁ * (δm - δ₂) * seCtTarget1 1 k := by
  simp only [seCtOneGF_eq hD, Fin.sum_univ_three, Fin.sum_univ_two, single_zero, single_one]
  linear_combination -6 * δ₁ * δ₂ * seCtOneU_zero hD + 3 * δ₁ * (δ₂ - δm) * seCtOneU_one hD

/-- **`seOneFF`**: two level-`0` `fermionCt` on the one-loop vertex. -/
theorem seCtOneFF_sum (hD : ∀ i, seCtDen1 k i ≠ 0) (δ₂ δm : ℂ) :
    48 * ∑ m, seCtOneFF m δ₂ δm k = 3 * δ₂ ^ 2 * seCtTarget1 0 k -
      3 * δ₂ * (δm - δ₂) * seCtTarget1 1 k + (δm - δ₂) ^ 2 * seCtTarget1 2 k := by
  simp only [seCtOneFF_eq hD, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination 3 * δ₂ ^ 2 * seCtOneU_zero hD + 3 * δ₂ * (δm - δ₂) * seCtOneU_one hD +
    (δm - δ₂) ^ 2 * seCtOneU_two hD

/-- **`repS0`, `repS1`**: one level-`1` `fermionCt` on the one-loop vertex. -/
theorem seCtOneF_sum (hD : ∀ i, seCtDen1 k i ≠ 0) (δ₂ δm : ℂ) :
    48 * ∑ l, seCtOneF l δ₂ δm k =
      -2 * δ₂ * seCtTarget1 0 k + (δm - δ₂) * seCtTarget1 1 k := by
  simp only [seCtOneF_eq hD, Fin.sum_univ_two, single_zero, single_one]
  linear_combination -2 * δ₂ * seCtOneU_zero hD + (δ₂ - δm) * seCtOneU_one hD

/-- **`repS2`, `repS3`, `repS4`**: one level-`1` `gaugeCt` on the one-loop vertex. -/
theorem seCtOneG_sum (hD : ∀ i, seCtDen1 k i ≠ 0) (δ₁ : ℂ) :
    48 * ∑ v, seCtOneG v δ₁ k = 3 * δ₁ * seCtTarget1 0 k := by
  simp only [seCtOneG_eq, Fin.sum_univ_three]
  linear_combination 3 * δ₁ * seCtOneU_zero hD

end QED.ThreeLoopE.SetETrace

end
