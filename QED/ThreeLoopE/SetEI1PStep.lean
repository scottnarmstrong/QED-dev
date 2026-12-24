/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PStepSound
public import QED.ThreeLoopE.SetEI1S2Ray
import Mathlib.Tactic.FieldSimp

/-!
# The `p` step on side A

`i1u_hasFP_p`: for all `q, t > 0` the finite part of `i1uF p q t` over `p` for the measure `dp / p`
is `s2F t q`, the function of the swap test S2.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {p q t : ℝ}

/-- The prefactors of the five parts of `i1uF`. -/
noncomputable def i1pPre (q t : ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  match k with
  | 1 => q / (2 * (t + 1) * i1UDen p q t)
  | 2 => p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2)
  | 3 => q * t / (2 * (t + 1) * i1UDen p q t)
  | 4 => p * q / (2 * i1UDen p q t)
  | 5 => p * t * (q * t + q + t) * (p * q * t + p * q + p * t + p + q) /
      (2 * (t + 1) * i1UDen p q t ^ 2)
  | _ => 0

/-- The sum over the three prefactors `1 / (t + 1)`, `t / (t + 1)`, `q / (q t + q + t)`. -/
noncomputable def i1pSum (q t : ℝ) (f : ℕ → ℝ) : ℝ :=
  1 / (t + 1) * f 0 + t / (t + 1) * f 1 + q / (q * t + q + t) * f 2

theorem i1pSum_mul (c : ℝ) (f : ℕ → ℝ) :
    i1pSum q t (fun b => f b * c) = i1pSum q t f * c := by
  unfold i1pSum; ring

theorem i1pSum_list {α : Type} (L : List α) (f : ℕ → α → ℝ) :
    i1pSum q t (fun b => (L.map (f b)).sum) = (L.map fun a => i1pSum q t fun b => f b a).sum := by
  induction L with
  | nil => simp [i1pSum]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    unfold i1pSum
    ring

theorem i1pC_nonneg (hq : 0 < q) (ht : 0 < t) (k : ℕ) : 0 ≤ i1pC q t (i1pLet k) := by
  match k with
  | 0 => exact i1pC_zero.ge
  | 1 => rw [i1pLet, i1pC_three]; positivity
  | 2 => rw [i1pLet, i1pC_four]; positivity
  | k + 3 => change 0 ≤ i1pC q t 5; rw [i1pC_five]; positivity

theorem i1pDen_eq (hq : 0 < q) (ht : 0 < t) : i1UDen p q t =
    (q * t + q + t) * (p + q / (q * t + q + t)) := by
  unfold i1UDen
  field_simp

/-- The coefficients of the double pole. -/
theorem i1pCoef_sum (hq : 0 < q) (ht : 0 < t) {x : ℕ} (hx : x = 0 ∨ x = 3 ∨ x = 4) :
    q / (q * t + q + t) ≠ i1pC q t x ∧ i1pSum q t (fun b => i1pCoef x b) =
      q * t / ((t + 1) * (q * t + q + t) ^ 2) * (q / (q * t + q + t) - i1pC q t x)⁻¹ := by
  rcases hx with rfl | rfl | rfl
  · rw [i1pC_zero, sub_zero]
    refine ⟨by positivity, ?_⟩
    simp [i1pSum, i1pCoef]
    field_simp
    ring
  · have e : q / (q * t + q + t) - i1pC q t 3 = -(t / ((t + 1) * (q * t + q + t))) := by
      rw [i1pC_three]; field_simp; ring
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, sub_self] at e
      have : 0 < t / ((t + 1) * (q * t + q + t)) := by positivity
      linarith
    · rw [e]
      simp [i1pSum, i1pCoef]
      field_simp
  · have e : q / (q * t + q + t) - i1pC q t 4 =
        q / ((q * t + q + t) * ((q + 1) * (t + 1))) := by
      rw [i1pC_four]; field_simp; ring
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, sub_self] at e
      have : 0 < q / ((q * t + q + t) * ((q + 1) * (t + 1))) := by positivity
      linarith
    · rw [e]
      simp [i1pSum, i1pCoef]
      field_simp
      ring

/-- The double pole. -/
theorem i1pDouble_value (hq : 0 < q) (ht : 0 < t) {u : List ℕ} (hu : u.head? ≠ some 3)
    (hu' : ∀ k ∈ u, k ≤ 3) : i1pSum q t (fun b => i1pVal q t (i1pDouble b (u.map i1pLet))) =
      q * t / ((t + 1) * (q * t + q + t) ^ 2) *
        mwordPole 1 (q / (q * t + q + t)) ((u.map i1pLet).map (i1pC q t)) := by
  cases u with
  | nil =>
    have h := (i1pCoef_sum hq ht (x := 0) (by simp)).2
    rw [i1pC_zero, sub_zero] at h
    simpa [i1pDouble, mwordPole_one_nil] using h
  | cons k v =>
    have hk : i1pLet k = 0 ∨ i1pLet k = 3 ∨ i1pLet k = 4 := by
      have h1 := hu' k (by simp)
      have h2 : k ≠ 3 := by simpa using hu
      have h3 : k < 3 := by omega
      interval_cases k <;> simp [i1pLet]
    obtain ⟨h1, h2⟩ := i1pCoef_sum hq ht hk
    rw [List.map_cons, List.map_cons, mwordPole_one_cons h1.symm,
      div_eq_mul_inv (mwordInf _ - mwordInf _), mul_comm (mwordInf _ - mwordInf _),
      ← mul_assoc, ← h2, ← i1pSum_mul]
    congr 1
    funext b
    simp only [i1pDouble, i1pVal_append, i1pVal_at, List.map_cons, i1pC_two]
    push_cast
    ring

/-- **One word in `p`**, for the five parts. -/
theorem i1pRow_hasFP (hq : 0 < q) (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 5) {u : List ℕ}
    (hu : k = 2 ∨ k = 5 → u.head? ≠ some 3) (hu' : ∀ k ∈ u, k ≤ 3) :
    HasFP (fun p => i1pPre q t k p * mword ((u.map i1pLet).map (i1pC q t)) p)
      (1 / 2 * i1pSum q t fun b => i1pVal q t (i1pRow k b (u.map i1pLet))) := by
  have hw : ∀ x ∈ (u.map i1pLet).map (i1pC q t), 0 ≤ x := by
    simpa using fun k _ => i1pC_nonneg hq ht k
  set m := q * t + q + t with hm
  have hm0 : 0 < m := by positivity
  have hr : 0 < q / m := by positivity
  have f0 := hasFP_word_zero hw
  have f1 := hasFP_word_simple hr hw
  have f2 := hasFP_word_double hr hw
  have hD (p : ℝ) : i1UDen p q t = m * (p + q / m) := i1pDen_eq hq ht
  have s2 (h : k = 2 ∨ k = 5) := i1pDouble_value hq ht (hu h) hu'
  obtain ⟨h1, h5⟩ := hk
  interval_cases k
  · refine ((((f0.sub f1).const_mul (1 / (2 * (t + 1)))).congr fun p hp => ?_)).congr_val ?_
    · have : p + q / m ≠ 0 := by positivity
      rw [i1pPre, hD]
      field_simp
      ring
    · simp [i1pSum, i1pRow, i1pVal_append, i1pC_zero, i1pC_two, ← hm]
      field_simp
      ring
  · refine ((f2.const_mul (q * t / (2 * (t + 1) * m ^ 2))).congr fun p hp => ?_).congr_val ?_
    · have : p + q / m ≠ 0 := by positivity
      rw [i1pPre, hD]
      field_simp
    · simp only [i1pRow]
      rw [s2 (.inl rfl), ← hm]
      field_simp
  · refine ((((f0.sub f1).const_mul (t / (2 * (t + 1)))).congr fun p hp => ?_)).congr_val ?_
    · have : p + q / m ≠ 0 := by positivity
      rw [i1pPre, hD]
      field_simp
      ring
    · simp [i1pSum, i1pRow, i1pVal_append, i1pC_zero, i1pC_two, ← hm]
      field_simp
      ring
  · refine ((f1.const_mul (q / (2 * m))).congr fun p hp => ?_).congr_val ?_
    · have : p + q / m ≠ 0 := by positivity
      rw [i1pPre, hD]
      field_simp
    · simp [i1pSum, i1pRow, i1pC_two, ← hm]
      field_simp
  · refine (((f1.const_mul (t / (2 * (t + 1)) * (1 + 1 / m))).sub
      (f2.const_mul (q * t / (2 * (t + 1) * m ^ 2)))).congr fun p hp => ?_).congr_val ?_
    · have : p + q / m ≠ 0 := by positivity
      rw [i1pPre, show p * q * t + p * q + p * t + p + q = i1UDen p q t + p by
        unfold i1UDen; ring, hD]
      field_simp
      ring
    · have h2 := s2 (.inr rfl)
      simp only [i1pRow, i1pVal_append, i1pVal_mul hq ht, i1pVal_int, i1pVal_at, List.map_cons,
        i1pC_two, ← hm]
      have e : i1pSum q t (fun b => (i1pCoef 4 b : ℝ)) = t / (t + 1) * (1 + 1 / m) := by
        simp [i1pSum, i1pCoef]
        rw [← hm]
        field_simp
        rw [hm]
        ring
      have e' (V : ℝ) (f : ℕ → ℝ) : i1pSum q t (fun b => (i1pCoef 4 b : ℝ) * V +
          ((-1 : ℤ) : ℝ) * f b) = i1pSum q t (fun b => (i1pCoef 4 b : ℝ)) * V - i1pSum q t f := by
        unfold i1pSum; push_cast; ring
      rw [e', e, h2, ← hm]
      field_simp

/-- The condition on the words of the parts `2` and `5`. -/
def i1pHead (k : ℕ) (L : List (List ℕ × ℤ × ℤ × ℤ)) : Bool :=
  L.all fun a => Nat.ble a.1.length 3 && (wordCuts i1uCodeP a.1.reverse).all fun u =>
    u.1.all (fun i => Nat.ble i 3) && (!(k == 2 || k == 5) || !(u.1.headD 0 == 3))

theorem i1p_inP (w : List ℕ) : i1uInP p q t w =
    wordCode i1uCodeP (fun u => mword ((u.map i1pLet).map (i1pC q t)) p) w := by
  simp only [List.map_map]
  refine wordCode_ite (g := i1uLetP q t) (r := i1pC q t ∘ i1pLet) (S := [2, 6, 7, 8])
    (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v p) w
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by
      simp [i1uLetP, i1pLet, i1pC_zero, i1pC_three, i1pC_four, i1pC_five]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    unfold i1uCodeP; split <;> simp_all

/-- **One part.** -/
theorem i1pLeft_hasFP (hq : 0 < q) (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 5)
    {L : List (List ℕ × ℤ × ℤ × ℤ)} (hL : i1pHead k L = true) :
    HasFP (fun p => i1pPre q t k p * i1uSum L p q t)
      (1 / 12 * i1pSum q t fun b => i1pVal q t (i1pLeft k b L)) := by
  have H := hasFP_list_sum L (F := fun a p => ((wordCuts i1uCodeP a.1.reverse).map fun u =>
      (i1pVal q t (i1pCst a) * mwordConv (i1uInQ q t) (i1uInT t) u.2) *
        (i1pPre q t k p * mword ((u.1.map i1pLet).map (i1pC q t)) p)).sum)
    (A := fun a => ((wordCuts i1uCodeP a.1.reverse).map fun u =>
      (i1pVal q t (i1pCst a) * mwordConv (i1uInQ q t) (i1uInT t) u.2) *
        (1 / 2 * i1pSum q t fun b => i1pVal q t (i1pRow k b (u.1.map i1pLet)))).sum)
    fun a ha => hasFP_list_sum _ fun u hu => HasFP.const_mul ?_ _
  · refine (H.congr fun p _ => ?_).congr_val ?_
    · rw [i1uSum, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [i1uWord, show i1uInP p q t = _ from funext i1p_inP, mwordConv_code,
        ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun u _ => ?_
      rw [i1pCst_value]
      ring
    · simp only [i1pLeft, i1pVal_flatMap, i1pSum_list]
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      have h1 := List.all_eq_true.1 hL a ha
      rw [Bool.and_eq_true] at h1
      have h2 := Nat.le_of_ble_eq_true h1.1
      have h3 := wordCuts_length _ u hu
      rw [List.length_reverse] at h3
      simp only [i1pVal_mul hq ht, i1pSum_mul]
      rw [i1pRest_value hq ht (by omega)]
      ring
  · have h1 := List.all_eq_true.1 hL a ha
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.1 h1.2 u hu
    rw [Bool.and_eq_true, List.all_eq_true] at h2
    refine i1pRow_hasFP hq ht hk (fun h3 h4 => ?_) fun i hi => Nat.le_of_ble_eq_true (h2.1 i hi)
    have h5 := h2.2
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.1 h4
    rcases h3 with rfl | rfl <;> simp [hv] at h5

/-- **The `p` step.** For all `q, t > 0` the finite part of the 279 terms over `p` is the sum of
201 terms `s2F t q`. -/
theorem i1u_hasFP_p (hq : 0 < q) (ht : 0 < t) : HasFP (fun p => i1uF p q t) (s2F t q) := by
  have H := ((((i1pLeft_hasFP hq ht (k := 1) (L := i1uWords1) (by simp) (by decide +kernel)).add
    (i1pLeft_hasFP hq ht (k := 2) (L := i1uWords2) (by simp) (by decide +kernel))).add
    (i1pLeft_hasFP hq ht (k := 3) (L := i1uWords3) (by simp) (by decide +kernel))).add
    (i1pLeft_hasFP hq ht (k := 4) (L := i1uWords4) (by simp) (by decide +kernel))).add
    (i1pLeft_hasFP hq ht (k := 5) (L := i1uWords5) (by simp) (by decide +kernel))
  refine (H.congr fun p _ => by simp only [i1pPre, i1uF]).congr_val ?_
  have lA : ∀ a ∈ s2WordsA, a.1.length ≤ 3 := by decide +kernel
  have lB : ∀ a ∈ s2WordsB, a.1.length ≤ 3 := by decide +kernel
  have lC : ∀ a ∈ s2WordsC, a.1.length ≤ 3 := by decide +kernel
  have h0 := i1p_checked hq ht i1p_check₀
  have h1 := i1p_checked hq ht i1p_check₁
  have h2 := i1p_checked hq ht i1p_check₂
  simp only [i1pAll, i1pVal_append, i1pRight_value hq ht _ lA, i1pRight_value hq ht _ lB,
    i1pRight_value hq ht _ lC] at h0 h1 h2
  simp [i1pCoef] at h0 h1 h2
  have e : s2F t q = 1 / 2 * (1 / (t + 1) * s2Sum s2WordsA t q + t / (t + 1) * s2Sum s2WordsC t q +
      q / (q * t + q + t) * (s2Sum s2WordsB t q - s2Sum s2WordsA t q)) := by
    unfold s2F
    generalize s2Sum s2WordsA t q = A
    generalize s2Sum s2WordsB t q = B
    generalize s2Sum s2WordsC t q = C
    rw [show 2 * t ^ 2 * q + 2 * t ^ 2 + 4 * t * q + 2 * t + 2 * q =
      2 * ((t + 1) * (q * t + q + t)) by ring, show 2 * t * q + 2 * t + 2 * q =
      2 * (q * t + q + t) by ring, show 2 * t + 2 = 2 * (t + 1) by ring]
    field_simp
    ring
  rw [e]
  unfold i1pSum
  linear_combination 1 / 12 * (1 / (t + 1)) * h0 + 1 / 12 * (t / (t + 1)) * h1 +
    1 / 12 * (q / (q * t + q + t)) * h2

end QED.ThreeLoopE
