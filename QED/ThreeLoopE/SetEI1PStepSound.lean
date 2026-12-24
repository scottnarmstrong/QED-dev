/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PStepData
public import QED.ThreeLoopE.SetEI1PStepFP
public import QED.ThreeLoopE.SetEI1S2Ray
public import QED.ThreeLoopE.SetEI1UStep
import Mathlib.Tactic.FieldSimp

/-!
# The `p` step on side A: values of the formal sums

`i1pC q t` are the letters of the words at infinity in `p`, and `i1pVal q t S` is the value of a
formal sum. `i1p_checked`: a check gives an identity for all `q, t > 0`.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The letters in `q`. -/
noncomputable def i1pRatQ (t : ℝ) : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | 2 => ((0, 1, 0), (t, t + 1, 0))
  | 3 => ((1, 0, 0), (t + 1, 0, 0))
  | 4 => ((0, 1, 0), (t + 1, t + 1, 0))
  | 5 => ((t, t + 1, 0), ((t + 1) ^ 2, (t + 1) ^ 2, 0))
  | 6 => ((t, 0, 0), (1, 0, 0))
  | _ => ((0, 0, 0), (1, 0, 0))

/-- The letters in `t`. -/
noncomputable def i1pRatT : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | 2 => ((0, 1, 0), (1, 0, 0))
  | 3 => ((1, 0, 0), (0, 1, 0))
  | 4 => ((1, 0, 0), (1, 1, 0))
  | 5 => ((0, 1, 0), (1, 2, 1))
  | _ => ((0, 0, 0), (1, 0, 0))

theorem i1p_gapsQ {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1pTabQ.gaps, I1UGap (i1uKerQ t) (i1pRatQ t) y p := by
  simp only [i1pTabQ, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg]
  and_intros <;> i1u_unfold [i1pRatQ, i1uKerQ] <;> i1u_frac

theorem i1p_gapsT {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1pTabT.gaps, I1UGap (i7FibKernel i1uRootT) i1pRatT y p := by
  simp only [i1pTabT, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  and_intros <;> i1u_unfold [i1pRatT, i7FibKernel, i1uRootT, ite_true, one_ne_zero, ite_false]
      <;> i1u_frac

/-- The family of the letters in `q`. -/
theorem i1p_familyQ {t : ℝ} (ht : 0 < t) (B : ℝ) : MwordFamily i1pTabQ B 0
    (fun i => i1uRat (i1pRatQ t i)) (fun i => i1uRat' (i1pRatQ t i)) (i1uKerQ t)
    fun i => i1uRat (i1pRatT i) t := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_) (i1uKerQ_good ht B)
    (fun p hp y hy => i1p_gapsQ ht hy p hp)
    (by simp [i1pRatT, i1uRat, i1uQuad]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [i1pTabQ, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1pRatQ] <;> constructor <;> positivity
  · simp only [i1pTabQ, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1pTabQ, i1pRatT] <;> positivity
  · simp only [i1pTabQ, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1pTabQ, i1pRatQ, i1pRatT]
  · simp [i1pTabQ]

/-- The family of the letters in `t`. -/
theorem i1p_familyT (B : ℝ) : MwordFamily i1pTabT B 0 (fun i => i1uRat (i1pRatT i))
    (fun i => i1uRat' (i1pRatT i)) (i7FibKernel i1uRootT) i1uRootT := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_)
    (i7Fib_kernel_good (by simp [i1uRootT]) (by simp [i1uRootT]) B)
    (fun p hp y hy => i1p_gapsT hy p hp)
    (by simp [i1uRootT]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [i1pTabT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1pRatT] <;> constructor <;> positivity
  · simp only [i1pTabT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1pTabT, i1uRootT, ite_true, one_ne_zero, ite_false] <;>
      positivity
  · simp only [i1pTabT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1pTabT, i1pRatT, i1uRootT, ite_true, one_ne_zero, ite_false]
  · have h := mwordInf_mul [1] [0, 0] (by simp) (by simp)
    have h1 : mwordInf [1, 0, 0] = 0 := by
      simp [HPL.shuffle, HPL.shuffleAux, mwordInf_c1, mwordInf_c010, mwordInf_c001] at h
      linarith
    have e : [1, 0, 0].map i1uRootT = [1, 0, 0] := by simp [i1uRootT]
    simp only [i1pTabT, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, (i1u_familyT 1).atom⟩
    · simp [i1uRootT, mwordInf_c001]
    · simp [i1uRootT, mwordInf_c010]
    · rw [e, h1]; rfl

/-! ### Values of formal sums -/

/-- The letters of the words at infinity. -/
noncomputable def i1pC (q t : ℝ) (i : ℕ) : ℝ := i1uRat (i1pRatQ t i) q

/-- The value of a formal sum. -/
noncomputable def i1pVal (q t : ℝ) (S : MwordSum) : ℝ :=
  value 0 (i1pC q t) (fun w => mwordK (i1uKerQ t) 0 w q) S

variable {p q t : ℝ}

theorem i1pC_zero : i1pC q t 0 = 0 := by simp [i1pC, i1pRatQ, i1uRat, i1uQuad]

theorem i1pC_one : i1pC q t 1 = 1 := by simp [i1pC, i1pRatQ, i1uRat, i1uQuad]

theorem i1pC_two : i1pC q t 2 = q / (q * t + q + t) := by
  simp only [i1pC, i1pRatQ, i1uRat, i1uQuad]; congr 1 <;> ring

theorem i1pC_three : i1pC q t 3 = 1 / (t + 1) := by simp [i1pC, i1pRatQ, i1uRat, i1uQuad]

theorem i1pC_four : i1pC q t 4 = q / ((q + 1) * (t + 1)) := by
  simp only [i1pC, i1pRatQ, i1uRat, i1uQuad]; congr 1 <;> ring

theorem i1pC_five : i1pC q t 5 = (q * t + q + t) / ((q + 1) * (t + 1) ^ 2) := by
  simp only [i1pC, i1pRatQ, i1uRat, i1uQuad]; congr 1 <;> ring

theorem i1pC_six : i1pC q t 6 = t := by simp [i1pC, i1pRatQ, i1uRat, i1uQuad]

theorem i1pVal_append (S T : MwordSum) :
    i1pVal q t (S ++ T) = i1pVal q t S + i1pVal q t T := value_append _ _ _ S T

theorem i1pVal_flatMap {α : Type} (L : List α) (f : α → MwordSum) :
    i1pVal q t (L.flatMap f) = (L.map fun a => i1pVal q t (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, i1pVal_append, ih, List.map_cons, List.sum_cons]

theorem i1pVal_mul (hq : 0 < q) (ht : 0 < t) (S T : MwordSum) :
    i1pVal q t (i1pMul S T) = i1pVal q t S * i1pVal q t T := by
  have e : i1pMul S T = mulAll S T := by cases S <;> simp [i1pMul, forceSum_eq, mulAll]
  rw [e, i1pVal, ← collect_value]
  exact mul_value _ _ (mwordK_mult (i1uKerQ_good ht (q + 1)) ⟨hq, by linarith⟩) S T

@[simp] theorem i1pVal_nil : i1pVal q t [] = 0 := rfl

@[simp] theorem i1pVal_at (c : ℤ) (w : List ℕ) :
    i1pVal q t (i1pAt c w) = c * mwordInf (w.map (i1pC q t)) := by
  unfold i1pAt
  split_ifs with h <;> simp [i1pVal, keyValue, h]

@[simp] theorem i1pVal_int (c : ℤ) : i1pVal q t (i1pInt c) = c := by
  unfold i1pInt
  split_ifs with h <;> simp [i1pVal, keyValue, h]

/-- A formal sum whose check succeeds has the value `0`. -/
theorem i1p_checked_sum (hq : 0 < q) (ht : 0 < t) {S : MwordSum}
    (h : mwordChain₂ i1pTabQ i1pTabT i1pV (i1pInput (collect S)) [] = true) :
    i1pVal q t S = 0 := by
  have H := mwordChain₂_sound (i1p_familyQ ht (q + 1)) (i1p_familyT (t + 1))
    (by decide +kernel) (by decide +kernel) ⟨hq, by linarith⟩ ⟨ht, by linarith⟩
    (by decide +kernel) h
  rw [i1pVal, ← collect_value]
  simp only [List.map_nil, List.sum_nil] at H
  refine Eq.trans ?_ H
  rw [MwordTable.inputValue, i1pInput, List.map_map, value]
  congr 1
  exact List.map_congr_left fun p _ => congrArg _ (mul_comm _ _)

theorem i1p_checked (hq : 0 < q) (ht : 0 < t) {b : ℕ} (h : i1pCheck b = true) :
    i1pVal q t (i1pAll b) = 0 := by
  rw [i1pCheck, forceSum_eq] at h
  exact i1p_checked_sum hq ht h

/-! ### Words at the point `t` -/

/-- The formal combination `mwordMoeb`. -/
theorem i1pMoeb_eq (ht : 0 < t) {μ : ℕ → ℕ} {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k)
    (hμ : ∀ k, i1pC q t (μ k) = ℓ k / (t + ℓ k)) (w : List ℕ) :
    mwordMoebV t (w.map ℓ) = (i1pMoeb μ w).map fun p => (p.1, p.2.map (i1pC q t)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have : t + ℓ c ≠ 0 := by have := h0 c; positivity
    rw [List.map_cons, mwordMoebV, ite_eq_right this, ih, i1pMoeb]
    simp [Function.comp_def, hμ, i1pC_one]

theorem i1pLog_value (ht : 0 < t) {n : ℕ} (hn : n ≤ 3) :
    i1pVal q t (i1pLog n) = 6 * (log t ^ n / (n.factorial : ℝ)) := by
  have h : mwordInf [t] = -log t := mwordInf_singleton ht
  interval_cases n
  · simp [i1pLog]
  all_goals
    simp [i1pLog, i1pVal, keyValue, i1pC_six, h, Nat.factorial]
    try ring

theorem splits_length {w : List ℕ} : ∀ p ∈ splits w, p.1.length + p.2.length = w.length := by
  induction w with
  | nil => simp [splits]
  | cons a w ih =>
    simp only [splits, List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, List.length_cons, List.length_nil, zero_add, true_and]
    intro p hp
    have := ih p hp
    omega

/-- **A word at the point `t`.** -/
theorem i1pFin_value (hq : 0 < q) (ht : 0 < t) {μ : ℕ → ℕ} {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k)
    (hz : ∀ k, ℓ k = 0 ↔ k = 0) (hμ : ∀ k, i1pC q t (μ k) = ℓ k / (t + ℓ k)) {w : List ℕ}
    (hw : w.length ≤ 3) : i1pVal q t (i1pFin μ w) = 6 * mword (w.map ℓ) t := by
  rw [mword_eq_left ht (List.forall_mem_map.2 fun k _ => h0 k), mwordLeft, mwordConv_map,
    mwordConv_splits, i1pFin, i1pVal_flatMap, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hl := splits_length p hp
  have e : p.2.all (Nat.beq 0) = true ↔ MwordZeros 0 (p.2.map ℓ) := by
    simp only [List.all_eq_true, MwordZeros, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, hz]
    exact forall₂_congr fun k _ => ⟨fun h => (Nat.eq_of_beq_eq_true h).symm,
      fun h => by rw [h]; rfl⟩
  by_cases hp2 : p.2.all (Nat.beq 0) = true
  · rw [ite_eq_left hp2, i1pVal_mul hq ht, i1pLog_value ht (by omega), mwordTan,
      ite_eq_left (e.1 hp2), List.length_map, i1pVal_flatMap, mwordVal, i1pMoeb_eq ht h0 hμ,
      mwordComb, List.map_map]
    have h1 : ∀ a : ℤ × List ℕ, i1pVal q t (if a.2 = [] then i1pInt a.1 else i1pAt a.1 a.2) =
        a.1 * mwordInf (a.2.map (i1pC q t)) := fun a => by
      split_ifs with h
      · simp [h]
      · simp
    simp only [h1, Function.comp_def]
    ring
  · rw [ite_eq_right hp2, mwordTan, ite_eq_right fun h => hp2 (e.2 h)]
    simp

theorem wordCuts_length (f : ℕ → Option ℕ) {w : List ℕ} :
    ∀ p ∈ wordCuts f w, p.1.length + p.2.length = w.length := by
  induction w with
  | nil => simp [wordCuts]
  | cons a w ih =>
    intro p hp
    rw [wordCuts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · cases h : f a with
      | none => simp [h] at hp
      | some b =>
        simp only [h, List.mem_map] at hp
        obtain ⟨p', hp', rfl⟩ := hp
        have := ih p' hp'
        simp only [List.length_cons]
        omega

theorem wordTrans_length (f : ℕ → Option ℕ) {w : List ℕ} :
    ∀ v ∈ wordTrans f w, v.length = w.length := by
  induction w with
  | nil => simp [wordTrans]
  | cons a w ih =>
    intro v hv
    rw [wordTrans] at hv
    cases h : f a with
    | none => simp [h] at hv
    | some b =>
      simp only [h, List.mem_map] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      simp [ih v' hv']

/-- The coefficient of a term. -/
theorem i1pCst_value (a : List ℕ × ℤ × ℤ × ℤ) : i1pVal q t (i1pCst a) =
    a.2.1 + a.2.2.1 * (π ^ 2 / 6) + a.2.2.2 * zeta3 := by
  simp only [i1pCst, i1pVal_append, i1pVal_int, i1pVal_at, List.map_cons, List.map_nil, i1pC_zero,
    i1pC_one, mwordInf_c01, mwordInf_c011]
  ring

theorem i1pVal_word (v : List ℕ) : i1pVal q t [([v], [1])] = mwordK (i1uKerQ t) 0 v q := by
  simp [i1pVal, keyValue]

/-- The part of a word in `q` and `t`. -/
theorem i1pRest_value (hq : 0 < q) (ht : 0 < t) {w : List ℕ} (hw : w.length ≤ 3) :
    i1pVal q t (i1pRest w) = 6 * mwordConv (i1uInQ q t) (i1uInT t) w := by
  have hT (u : List ℕ) : mwordK (i7FibKernel i1uRootT) 0 u t = mword (u.map i1uRootT) t :=
    mwordK_eq_mword (fun k _ => by simp [i1uRootT]) (fun _ _ _ => rfl) t
  rw [show i1uInQ q t = _ from funext (i1uInQ_eq ht), mwordConv_code, i1pRest, i1pVal_flatMap,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  have hl := wordCuts_length _ v hv
  have e : i1pVal q t ((wordTrans i1uCodeT v.2).flatMap (i1pFin i1pLetT)) =
      6 * ((wordTrans i1uCodeT v.2).map fun u => mwordK (i7FibKernel i1uRootT) 0 u t).sum := ?_
  · rw [i1pVal_mul hq ht, i1pVal_word, i1uInT_eq, wordCode_eq, e]
    ring
  rw [i1pVal_flatMap, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hl' := wordTrans_length _ x hx
  rw [i1pFin_value hq ht (ℓ := i1uRootT) (fun k => by unfold i1uRootT; split_ifs <;> simp)
    (fun k => by unfold i1uRootT; split_ifs <;> simp [*]) (fun k => ?_) (by omega), hT]
  rcases k with - | k
  · simp [i1pLetT, i1uRootT, i1pC_zero]
  · simp [i1pLetT, i1uRootT, i1pC_three]

/-! ### The 201 terms -/

/-- The letters in `t` of `s2F`. -/
noncomputable def i1pRootS (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => q / (1 + q)

theorem i1pRootS_nonneg (hq : 0 < q) : ∀ k, 0 ≤ i1pRootS q k
  | 0 => le_rfl
  | 1 => zero_le_one
  | _ + 2 => (by positivity : 0 ≤ q / (1 + q))

theorem i1pRootS_zero (hq : 0 < q) : ∀ k, i1pRootS q k = 0 ↔ k = 0
  | 0 => by simp [i1pRootS]
  | 1 => by simp [i1pRootS]
  | k + 2 => by
    have : q / (1 + q) ≠ 0 := by positivity
    simpa [i1pRootS] using this

theorem i1pRootS_letter (hq : 0 < q) (ht : 0 < t) :
    ∀ k, i1pC q t (i1pLetS k) = i1pRootS q k / (t + i1pRootS q k)
  | 0 => by simp [i1pLetS, i1pC_zero, i1pRootS]
  | 1 => by simp [i1pLetS, i1pC_three, i1pRootS]
  | k + 2 => by
    simp only [i1pLetS, i1pC_two, i1pRootS]
    field_simp
    ring

theorem i1p_s2InT (w : List ℕ) : s2InT q t w = wordCode i1pCodeT (fun u =>
    mword (u.map (i1pRootS q)) t) w := by
  have h := wordCode_ite (f := i1pCodeT) (g := s2Let q) (r := i1pRootS q) (S := [0, 2, 4])
    (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v t) w
  · rw [← h, s2InT]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [s2Let, i1pRootS]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    unfold i1pCodeT; split <;> simp_all

theorem i1p_s2InQ (w : List ℕ) :
    s2InQ q w = wordCode i1pCodeQ (fun u => mwordK (i1uKerQ t) 0 u q) w := by
  have h := wordCode_ite (f := i1pCodeQ) (g := fun i => if i = 3 then (1 : ℝ) else 0)
    (r := fun k => if k = 0 then (0 : ℝ) else 1) (S := [1, 3, 4])
    (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v q) w
  · rw [s2InQ]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [h]
    refine wordCode_congr (S := {0, 1}) (fun i k hk => ?_) (fun u hu => ?_) w
    · unfold i1pCodeQ at hk
      split at hk <;> simp_all
    · refine (mwordK_eq_mword (fun k hk => ?_) (fun k hk y => ?_) q).symm
      all_goals
        have h := hu k hk
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with rfl | rfl <;> simp [i1uKerQ]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact ⟨_, rfl, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    unfold i1pCodeQ; split <;> simp_all

/-- Value of one term of `s2F`. -/
theorem i1pRight_term (hq : 0 < q) (ht : 0 < t) {w : List ℕ} (hw : w.length ≤ 3) :
    ((wordCuts i1pCodeT w).map fun u => i1pVal q t (i1pFin i1pLetS u.1) *
      i1pVal q t ((wordTrans i1pCodeQ u.2).flatMap fun v => [([v], [1])])).sum =
        6 * mwordConv (s2InT q t) (s2InQ q) w := by
  rw [show s2InT q t = _ from funext i1p_s2InT, mwordConv_code, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun u hu => ?_
  have hl := wordCuts_length _ u hu
  rw [i1pFin_value hq ht (i1pRootS_nonneg hq) (i1pRootS_zero hq) (i1pRootS_letter hq ht)
    (by omega), i1pVal_flatMap, i1p_s2InQ (t := t), wordCode_eq]
  simp only [i1pVal_word]
  ring

/-- Value of a list of terms of `s2F`. -/
theorem i1pRight_value (hq : 0 < q) (ht : 0 < t) (e : ℤ) {L : List (List ℕ × ℤ × ℤ × ℤ)}
    (hL : ∀ a ∈ L, a.1.length ≤ 3) : i1pVal q t (i1pRight e L) = 6 * e * s2Sum L t q := by
  rw [i1pRight, i1pVal_flatMap, s2Sum, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have h := i1pRight_term hq ht (w := a.1.reverse) (by simpa using hL a ha)
  rw [i1pVal_flatMap, s2Word, ← i1pCst_value (q := q) (t := t)]
  simp only [i1pVal_mul hq ht, i1pVal_int, List.sum_map_mul_left]
  rw [h]
  ring

end QED.ThreeLoopE
