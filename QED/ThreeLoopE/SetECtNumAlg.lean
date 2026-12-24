/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumDefs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Counterterm insertions as unit insertions

On a line with propagator `P`, the insertion `δ₂ slash q + δm` is `δ₂ P⁻¹ + μ` with `μ = δm - δ₂`,
also for the transfer derivatives. Hence `-(P X P) = -(δ₂ P + μ P²)`, and every counterterm class is
a combination of the traces `seCtTwoU`, `seCtOneU` of lines with slots `P ^ (m + 1)`.

## Main results

* `seCtTwoF_eq`, `seCtTwoG_eq`, `seCtOneFF_eq`, `seCtOneGF_eq`, `seCtOneGG_eq`, `seCtOneF_eq`,
  `seCtOneG_eq`.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-! ### Scalars -/

instance seCtDual_isScalarTower : IsScalarTower ℂ SeCtDual SeCtDual where
  smul_assoc c x y := by
    refine TrivSqZeroExt.ext (Matrix.smul_mul c x.1 y.1) ?_
    change (c • x.1) * y.2 + (c • x.2) * y.1 = c • (x.1 * y.2 + x.2 * y.1)
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_add]

instance seCtDual_smulCommClass : SMulCommClass ℂ SeCtDual SeCtDual where
  smul_comm c x y := by
    refine TrivSqZeroExt.ext (Matrix.mul_smul x.1 c y.1).symm ?_
    change c • (x.1 * y.2 + x.2 * y.1) = x.1 * (c • y.2) + x.2 * (c • y.1)
    rw [Matrix.mul_smul, Matrix.mul_smul, smul_add]

/-! ### Slots -/

/-- The inverse propagator with its transfer derivative. -/
private noncomputable def ctInv (c : ℂ) (q : Fin 4 → ℂ) (a : Fin 3) : SeCtDual :=
  (1 + slashV q, c • gamma a.succ)

private theorem slashV_sq (q : Fin 4 → ℂ) : slashV q * slashV q = (-dotV q q) • 1 := by
  have h := slashV_mul_slashV_add q q
  have h2 := congrArg (fun M => (1 / 2 : ℂ) • M) h
  simp only [← two_smul ℂ (slashV q * slashV q), smul_smul] at h2
  norm_num at h2
  rw [h2]; simp

private theorem num_mul (q : Fin 4 → ℂ) :
    sdUnitNumerator q * (1 + slashV q) = (dotV q q + 1) • 1 := by
  have h : sdUnitNumerator q * (1 + slashV q) = 1 - slashV q * slashV q := by
    unfold sdUnitNumerator; noncomm_ring
  rw [h, slashV_sq]; module

private theorem mul_num (q : Fin 4 → ℂ) :
    (1 + slashV q) * sdUnitNumerator q = (dotV q q + 1) • 1 := by
  have h : (1 + slashV q) * sdUnitNumerator q = 1 - slashV q * slashV q := by
    unfold sdUnitNumerator; noncomm_ring
  rw [h, slashV_sq]; module

private theorem prop_mul_inv {q : Fin 4 → ℂ} (hq : dotV q q + 1 ≠ 0) (c : ℂ) (a : Fin 3) :
    seCtProp c q a * ctInv c q a = 1 := by
  have h : ((dotV q q + 1)⁻¹ • sdUnitNumerator q) * (1 + slashV q) = 1 := by
    rw [Matrix.smul_mul, num_mul, smul_smul, inv_mul_cancel₀ hq, one_smul]
  refine TrivSqZeroExt.ext h ?_
  change ((dotV q q + 1)⁻¹ • sdUnitNumerator q) * (c • gamma a.succ) +
    -(c • ((dotV q q + 1)⁻¹ • sdUnitNumerator q * gamma a.succ *
      ((dotV q q + 1)⁻¹ • sdUnitNumerator q))) * (1 + slashV q) = 0
  generalize (dotV q q + 1)⁻¹ • sdUnitNumerator q = P at h ⊢
  rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc _ _ (1 + slashV q), h, Matrix.mul_one,
    Matrix.mul_smul, add_neg_cancel]

private theorem inv_mul_prop {q : Fin 4 → ℂ} (hq : dotV q q + 1 ≠ 0) (c : ℂ) (a : Fin 3) :
    ctInv c q a * seCtProp c q a = 1 := by
  have h : (1 + slashV q) * ((dotV q q + 1)⁻¹ • sdUnitNumerator q) = 1 := by
    rw [Matrix.mul_smul, mul_num, smul_smul, inv_mul_cancel₀ hq, one_smul]
  refine TrivSqZeroExt.ext h ?_
  change (1 + slashV q) * -(c • ((dotV q q + 1)⁻¹ • sdUnitNumerator q * gamma a.succ *
      ((dotV q q + 1)⁻¹ • sdUnitNumerator q))) +
    (c • gamma a.succ) * ((dotV q q + 1)⁻¹ • sdUnitNumerator q) = 0
  generalize (dotV q q + 1)⁻¹ • sdUnitNumerator q = P at h ⊢
  rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc _ (gamma _), ← Matrix.mul_assoc (1 + _),
    h, Matrix.one_mul, Matrix.smul_mul, neg_add_cancel]

private theorem ins_eq (δ₂ δm c : ℂ) (q : Fin 4 → ℂ) (a : Fin 3) :
    seCtIns δ₂ δm c q a = δ₂ • ctInv c q a + (δm - δ₂) • 1 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · change δ₂ • slashV q + δm • (1 : SeSpinMatrix) = δ₂ • (1 + slashV q) + (δm - δ₂) • 1
    module
  · change (δ₂ * c) • gamma a.succ = δ₂ • c • gamma a.succ + (δm - δ₂) • (0 : SeSpinMatrix)
    module

private theorem prop_ins {q : Fin 4 → ℂ} (hq : dotV q q + 1 ≠ 0) (δ₂ δm c : ℂ) (a : Fin 3) :
    seCtProp c q a * seCtIns δ₂ δm c q a = δ₂ • 1 + (δm - δ₂) • seCtProp c q a := by
  rw [ins_eq, mul_add, mul_smul_comm, mul_smul_comm, prop_mul_inv hq, mul_one]

theorem seCtSlot_one {q : Fin 4 → ℂ} (hq : dotV q q + 1 ≠ 0) (δ₂ δm c : ℂ) (a : Fin 3) :
    seCtSlot δ₂ δm c q a 1 =
      (-δ₂) • seCtProp c q a ^ (0 + 1) + (δ₂ - δm) • seCtProp c q a ^ (1 + 1) := by
  change -(seCtProp c q a * seCtIns δ₂ δm c q a * seCtProp c q a) = _
  rw [prop_ins hq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, zero_add, pow_one, pow_two]
  module

theorem seCtSlot_two {q : Fin 4 → ℂ} (hq : dotV q q + 1 ≠ 0) (δ₂ δm c : ℂ) (a : Fin 3) :
    seCtSlot δ₂ δm c q a 2 = (δ₂ ^ 2) • seCtProp c q a ^ (0 + 1) +
      ((2 * δ₂ * (δm - δ₂)) • seCtProp c q a ^ (1 + 1) +
        ((δm - δ₂) ^ 2) • seCtProp c q a ^ (2 + 1)) := by
  change -(seCtProp c q a * seCtIns δ₂ δm c q a * seCtSlot δ₂ δm c q a 1) = _
  rw [prop_ins hq, seCtSlot_one hq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, ← pow_succ']
  simp only [zero_add, Nat.reduceAdd]
  module

/-! ### Linearity -/

private theorem prodRev_linear {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (x y : ℂ) :
    ∀ {n : ℕ} (F F₁ F₂ : Fin n → R) (i : Fin n), F i = x • F₁ i + y • F₂ i →
      (∀ l, l ≠ i → F l = F₁ l ∧ F l = F₂ l) →
      (List.ofFn F).reverse.prod = x • (List.ofFn F₁).reverse.prod +
        y • (List.ofFn F₂).reverse.prod
  | 0, _, _, _, i, _, _ => i.elim0
  | n + 1, F, F₁, F₂, i, hi, h => by
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    refine Fin.cases (fun hi h => ?_) (fun i hi h => ?_) i hi h
    · have h1 : (fun l : Fin n => F l.succ) = fun l => F₁ l.succ :=
        funext fun l => (h _ (Fin.succ_ne_zero l)).1
      have h2 : (fun l : Fin n => F l.succ) = fun l => F₂ l.succ :=
        funext fun l => (h _ (Fin.succ_ne_zero l)).2
      rw [hi, ← h1, ← h2, mul_add, mul_smul_comm, mul_smul_comm]
    · have h0 := h 0 (Fin.succ_ne_zero i).symm
      rw [prodRev_linear x y (fun l : Fin n => F l.succ) (fun l => F₁ l.succ)
        (fun l => F₂ l.succ) i hi fun l hl => h _ fun e => hl (Fin.succ_injective _ e),
        add_mul, smul_mul_assoc, smul_mul_assoc, ← h0.1, ← h0.2]

private theorem prodRev_smul {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] :
    ∀ {n : ℕ} (w : Fin n → ℂ) (F : Fin n → R),
      (List.ofFn fun i => w i • F i).reverse.prod = (∏ i, w i) • (List.ofFn F).reverse.prod
  | 0, _, _ => by simp
  | n + 1, w, F => by
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [prodRev_smul (fun i : Fin n => w i.succ), Fin.prod_univ_succ, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_comm]

theorem seCovPauliValue_linear (x y : ℂ) (V V' : Fin 4 → SeSpinMatrix)
    (W W' : Fin 3 → Fin 4 → SeSpinMatrix) :
    seCovPauliValue (fun μ => x • V μ + y • V' μ) (fun a μ => x • W a μ + y • W' a μ) =
      x * seCovPauliValue V W + y * seCovPauliValue V' W' := by
  simp only [seCovPauliValue, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

variable {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n)

/-- The trace is linear in every slot. -/
theorem seCtTrace_linear (w : Fin (n + 2) → ℂ) (x y : ℂ) (S S₁ S₂ : Fin (n + 1) → Fin 3 → SeCtDual)
    (i : Fin (n + 1)) (hi : ∀ a, S i a = x • S₁ i a + y • S₂ i a)
    (h : ∀ l, l ≠ i → S l = S₁ l ∧ S l = S₂ l) :
    seCtTrace ord j w S = x * seCtTrace ord j w S₁ + y * seCtTrace ord j w S₂ := by
  have key : ∀ a μ, seCtContract ord j w (fun i => S i a) μ =
      x • seCtContract ord j w (fun i => S₁ i a) μ +
        y • seCtContract ord j w (fun i => S₂ i a) μ := by
    intro a μ
    simp only [seCtContract, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_comm x, smul_comm y, ← smul_add]
    congr 1
    unfold seCtLine
    dsimp only
    rw [prodRev_linear x y _ _ _ i (by rw [hi a, add_mul, smul_mul_assoc, smul_mul_assoc])
      fun l hl => ⟨by rw [(h l hl).1], by rw [(h l hl).2]⟩, mul_add, mul_smul_comm, mul_smul_comm]
  unfold seCtTrace
  rw [← seCovPauliValue_linear]
  simp only [key, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.snd_smul]

/-- The vertex weights factor out. -/
theorem seCtTrace_weight (w : Fin (n + 2) → ℂ) (S : Fin (n + 1) → Fin 3 → SeCtDual) :
    seCtTrace ord j w S = (∏ i, w i) * seCtTrace ord j 1 S := by
  have key : ∀ a μ, seCtContract ord j w (fun i => S i a) μ =
      (∏ i, w i) • seCtContract ord j 1 (fun i => S i a) μ +
        (0 : ℂ) • seCtContract ord j 1 (fun i => S i a) μ := by
    intro a μ
    rw [zero_smul, add_zero]
    simp only [seCtContract, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_comm (∏ i, w i)]
    congr 1
    unfold seCtLine
    simp only [Pi.one_apply, one_smul, TrivSqZeroExt.inl_smul, mul_smul_comm]
    have hs := prodRev_smul (fun i : Fin (n + 1) => w i.castSucc)
      fun i => S i a * TrivSqZeroExt.inl (seCtVertex ord j r μ i.castSucc)
    refine (congrArg _ hs).trans ?_
    rw [Fin.prod_univ_castSucc w, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (w _)]
  have h := seCovPauliValue_linear (∏ i, w i) 0
    (fun μ => (seCtContract ord j 1 (fun i => S i 0) μ).fst)
    (fun μ => (seCtContract ord j 1 (fun i => S i 0) μ).fst)
    (fun a μ => (seCtContract ord j 1 (fun i => S i a) μ).snd)
    (fun a μ => (seCtContract ord j 1 (fun i => S i a) μ).snd)
  rw [zero_mul, add_zero] at h
  unfold seCtTrace
  rw [← h]
  simp only [key, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.snd_smul]

/-! ### The classes -/

/-- The two-loop skeleton `(s, j)` with slots `P ^ (m i + 1)`. -/
@[expose] noncomputable def seCtTwoU (s : Fin 2) (j : Fin 3) (m : Fin 4 → ℕ)
    (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  (dotV k₁ k₁ * dotV k₂ k₂)⁻¹ * seCtTrace (seCtOrd2 s) j 1
    fun i a => seCtProp (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) a ^ (m i + 1)

/-- The one-loop vertex with slots `P ^ (m i + 1)`. -/
@[expose] noncomputable def seCtOneU (m : Fin 2 → ℕ) (k : Fin 4 → ℂ) : ℂ :=
  (dotV k k)⁻¹ * seCtTrace seCtOrd1 0 1
    fun i a => seCtProp (seCtCoeff 0 i) (sdUnitRestMomentum - k) a ^ (m i + 1)

private theorem seCtQ2_ne {s : Fin 2} {k₁ k₂ : Fin 4 → ℂ} (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0)
    (j : Fin 3) (i : Fin 4) : dotV (seCtQ2 s j k₁ k₂ i) (seCtQ2 s j k₁ k₂ i) + 1 ≠ 0 := by
  have h : ∀ x : Fin 3, (![0, 0, 1, 1, ![1, 0] s] (seCtSeg2 s x) : ℂ) = 1 := by
    intro x; fin_cases s <;> fin_cases x <;> rfl
  have := hD (seCtSeg2 s (j.predAbove i))
  rwa [seCtDen2, h] at this

theorem seCtTwoF_eq {s : Fin 2} {k₁ k₂ : Fin 4 → ℂ} (hD : ∀ i, seCtDen2 s k₁ k₂ i ≠ 0)
    (j : Fin 3) (l : Fin 4) (δ₂ δm : ℂ) :
    seCtTwoF s j l δ₂ δm k₁ k₂ = -δ₂ * seCtTwoU s j 0 k₁ k₂ +
      (δ₂ - δm) * seCtTwoU s j (Pi.single l 1) k₁ k₂ := by
  unfold seCtTwoF seCtTwo seCtTwoU
  rw [seCtTrace_linear (seCtOrd2 s) j 1 (-δ₂) (δ₂ - δm) _
    (fun i a => seCtProp (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) a ^ ((0 : Fin 4 → ℕ) i + 1))
    (fun i a => seCtProp (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) a ^
      ((Pi.single l 1 : Fin 4 → ℕ) i + 1)) l
    (fun a => by
      simp only [Pi.single_eq_same, Pi.zero_apply]
      exact seCtSlot_one (seCtQ2_ne hD j l) δ₂ δm _ a)
    fun i hi => by simp [Pi.single_eq_of_ne hi, seCtSlot]]
  ring

theorem seCtTwo_weight (s : Fin 2) (j : Fin 3) (w : Fin 5 → ℂ) (k₁ k₂ : Fin 4 → ℂ) :
    seCtTwo s j w 0 0 0 k₁ k₂ = (∏ i, w i) * seCtTwoU s j 0 k₁ k₂ := by
  unfold seCtTwo seCtTwoU
  rw [seCtTrace_weight]
  simp only [Pi.zero_apply, seCtSlot, zero_add, pow_one]
  ring

theorem seCtTwoG_eq (s : Fin 2) (j : Fin 3) (v : Fin 5) (δ₁ : ℂ) (k₁ k₂ : Fin 4 → ℂ) :
    seCtTwoG s j v δ₁ k₁ k₂ = δ₁ * seCtTwoU s j 0 k₁ k₂ := by
  rw [seCtTwoG, seCtTwo_weight, Finset.prod_update_of_mem (Finset.mem_univ v)]
  simp

theorem seCtOneF_eq {k : Fin 4 → ℂ} (hD : ∀ i, seCtDen1 k i ≠ 0) (l : Fin 2) (δ₂ δm : ℂ) :
    seCtOneF l δ₂ δm k = -δ₂ * seCtOneU 0 k + (δ₂ - δm) * seCtOneU (Pi.single l 1) k := by
  unfold seCtOneF seCtOne seCtOneU
  rw [seCtTrace_linear seCtOrd1 0 1 (-δ₂) (δ₂ - δm) _
    (fun i a => seCtProp (seCtCoeff 0 i) (sdUnitRestMomentum - k) a ^ ((0 : Fin 2 → ℕ) i + 1))
    (fun i a => seCtProp (seCtCoeff 0 i) (sdUnitRestMomentum - k) a ^
      ((Pi.single l 1 : Fin 2 → ℕ) i + 1)) l
    (fun a => by
      simp only [Pi.single_eq_same, Pi.zero_apply]
      exact seCtSlot_one (hD 1) δ₂ δm _ a)
    fun i hi => by simp [Pi.single_eq_of_ne hi, seCtSlot]]
  ring

theorem seCtOne_weight (w : Fin 3 → ℂ) (ν : Fin 2 → ℕ) (δ₂ δm : ℂ) (k : Fin 4 → ℂ) :
    seCtOne w ν δ₂ δm k = (∏ i, w i) * seCtOne 1 ν δ₂ δm k := by
  unfold seCtOne
  rw [seCtTrace_weight]
  ring

theorem seCtOne_zero (k : Fin 4 → ℂ) : seCtOne 1 0 0 0 k = seCtOneU 0 k := by
  simp only [seCtOne, seCtOneU, Pi.zero_apply, seCtSlot, zero_add, pow_one]

theorem seCtOneG_eq (v : Fin 3) (δ₁ : ℂ) (k : Fin 4 → ℂ) :
    seCtOneG v δ₁ k = δ₁ * seCtOneU 0 k := by
  rw [seCtOneG, seCtOne_weight, seCtOne_zero, Finset.prod_update_of_mem (Finset.mem_univ v)]
  simp

theorem seCtOneGG_eq (v : Fin 3) (δ₁ : ℂ) (k : Fin 4 → ℂ) :
    seCtOneGG v δ₁ k = δ₁ ^ 2 * seCtOneU 0 k := by
  rw [seCtOneGG, seCtOne_weight, seCtOne_zero, Finset.prod_update_of_mem (Finset.mem_univ v)]
  simp [Finset.card_sdiff]

theorem seCtOneFF_eq {k : Fin 4 → ℂ} (hD : ∀ i, seCtDen1 k i ≠ 0) (m : Fin 3) (δ₂ δm : ℂ) :
    seCtOneFF m δ₂ δm k = δ₂ ^ 2 * seCtOneU 0 k +
      ![2 * δ₂ * (δm - δ₂) * seCtOneU ![1, 0] k + (δm - δ₂) ^ 2 * seCtOneU ![2, 0] k,
        δ₂ * (δm - δ₂) * (seCtOneU ![1, 0] k + seCtOneU ![0, 1] k) +
          (δm - δ₂) ^ 2 * seCtOneU ![1, 1] k,
        2 * δ₂ * (δm - δ₂) * seCtOneU ![0, 1] k + (δm - δ₂) ^ 2 * seCtOneU ![0, 2] k] m := by
  let P : Fin 2 → Fin 3 → SeCtDual := fun i a =>
    seCtProp (seCtCoeff 0 i) (sdUnitRestMomentum - k) a
  let F : Fin 2 → ℕ → Fin 3 → SeCtDual := fun i n a =>
    seCtSlot δ₂ δm (seCtCoeff 0 i) (sdUnitRestMomentum - k) a n
  let R : (Fin 2 → Fin 3 → SeCtDual) → ℂ := seCtTrace seCtOrd1 0 1
  have h1 : ∀ i a, F i 1 a = (-δ₂) • P i a ^ (0 + 1) + (δ₂ - δm) • P i a ^ (1 + 1) :=
    fun i a => seCtSlot_one (hD 1) δ₂ δm _ a
  have h2 : ∀ i a, F i 2 a = (δ₂ ^ 2) • P i a ^ (0 + 1) +
      (1 : ℂ) • ((2 * δ₂ * (δm - δ₂)) • P i a ^ (1 + 1) + ((δm - δ₂) ^ 2) • P i a ^ (2 + 1)) :=
    fun i a => by rw [one_smul]; exact seCtSlot_two (hD 1) δ₂ δm _ a
  have L0 : ∀ (x y : ℂ) (A B C E : Fin 3 → SeCtDual), (∀ a, A a = x • B a + y • C a) →
      R ![A, E] = x * R ![B, E] + y * R ![C, E] := fun x y A B C E h =>
    seCtTrace_linear seCtOrd1 0 1 x y _ _ _ 0 h fun l hl => by
      obtain rfl : l = 1 := by revert hl; revert l; decide
      exact ⟨rfl, rfl⟩
  have L1 : ∀ (x y : ℂ) (A B C E : Fin 3 → SeCtDual), (∀ a, A a = x • B a + y • C a) →
      R ![E, A] = x * R ![E, B] + y * R ![E, C] := fun x y A B C E h =>
    seCtTrace_linear seCtOrd1 0 1 x y _ _ _ 1 h fun l hl => by
      obtain rfl : l = 0 := by revert hl; revert l; decide
      exact ⟨rfl, rfl⟩
  have hU : ∀ m : Fin 2 → ℕ, seCtOneU m k =
      (dotV k k)⁻¹ * R ![fun a => P 0 a ^ (m 0 + 1), fun a => P 1 a ^ (m 1 + 1)] := by
    intro m
    unfold seCtOneU
    congr 2
    funext i
    fin_cases i <;> rfl
  have hV : ∀ ν : Fin 2 → ℕ, seCtOne 1 ν δ₂ δm k = (dotV k k)⁻¹ * R ![F 0 (ν 0), F 1 (ν 1)] := by
    intro ν
    unfold seCtOne
    congr 2
    funext i
    fin_cases i <;> rfl
  have h0 : ∀ i, F i 0 = fun a => P i a ^ (0 + 1) := fun i => by
    funext a; rw [zero_add, pow_one]; rfl
  unfold seCtOneFF
  rw [hV]
  simp only [hU]
  fin_cases m
  · change (dotV k k)⁻¹ * R ![F 0 2, F 1 0] = _
    rw [L0 _ _ _ _ _ _ (h2 0), L0 _ _ _ _ _ _ (fun a => rfl), h0]
    simp
    ring
  · change (dotV k k)⁻¹ * R ![F 0 1, F 1 1] = _
    rw [L0 _ _ _ _ _ _ (h1 0), L1 _ _ _ _ _ _ (h1 1), L1 _ _ _ _ _ _ (h1 1)]
    simp
    ring
  · change (dotV k k)⁻¹ * R ![F 0 0, F 1 2] = _
    rw [L1 _ _ _ _ _ _ (h2 1), L1 _ _ _ _ _ _ (fun a => rfl), h0]
    simp
    ring

theorem seCtOneGF_eq {k : Fin 4 → ℂ} (hD : ∀ i, seCtDen1 k i ≠ 0) (v : Fin 3) (l : Fin 2)
    (δ₁ δ₂ δm : ℂ) :
    seCtOneGF v l δ₁ δ₂ δm k =
      δ₁ * (-δ₂ * seCtOneU 0 k + (δ₂ - δm) * seCtOneU (Pi.single l 1) k) := by
  rw [← seCtOneF_eq hD, seCtOneGF, seCtOne_weight, seCtOneF,
    Finset.prod_update_of_mem (Finset.mem_univ v)]
  simp

end QED.ThreeLoopE.SetETrace

end
