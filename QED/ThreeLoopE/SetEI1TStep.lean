/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PStepSound
public import QED.ThreeLoopE.SetEI1TabWA
import Mathlib.Tactic.FieldSimp

/-!
# The `t` step on side A

`i1A_hasFP_t`: for all `q > 0` the finite part of `s2F t q` over `t` for the measure `dt / t` is
`i1TabWA3 q`. The prefactors have simple poles at the letters `0`, `1` and `q / (q + 1)`; the words
at infinity in these letters are expanded in `q`. The number `s` of the table is `π ^ 4 / 360`.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- Table for the letters `0`, `1`, `q / (q + 1)`; the limit letters are `0` and `1`. -/
def i1AtTab : MwordTable where
  gaps := [(0, 1, []), (0, 2, [(0, 1), (1, -1)]), (1, 2, [(1, -1)])]
  lead := [(0, 0), (0, 1), (1, 1)]
  scales := [0, 1]
  atoms := [([1], []), ([1, 1], []), ([1, 1, 1], []), ([1, 0], [([[], [0, 1]], [-1])]),
    ([1, 0, 1], [([[], [0, 1, 1]], [-2])]), ([1, 1, 0], [([[], [0, 1, 1]], [1])]),
    ([0, 0, 1], []), ([0, 1, 0], []), ([1, 0, 0], []), ([0, 0, 0, 1], [([[]], [0, 7])]),
    ([0, 0, 1, 0], [([[]], [0, -21])]), ([0, 0, 1, 1], [([[]], [0, -7])]),
    ([0, 1, 0, 0], [([[]], [0, 21])]), ([0, 1, 0, 1], [([[]], [0, 19])]),
    ([0, 1, 1, 0], [([[]], [0, -5])]), ([0, 1, 1, 1], [([[]], [0, 4])]),
    ([1, 0, 0, 0], [([[]], [0, -7])]), ([1, 0, 0, 1], [([[]], [0, -5])]),
    ([1, 0, 1, 0], [([[]], [0, -9])]), ([1, 0, 1, 1], [([[]], [0, -12])]),
    ([1, 1, 0, 0], [([[]], [0, 7])]), ([1, 1, 0, 1], [([[]], [0, 12])]),
    ([1, 1, 1, 0], [([[]], [0, -4])]), ([1, 1, 1, 1], [])]

/-- The terms of `s2F` against the poles `r`, a list of coefficients and letters. -/
def i1AtInput (r : List (ℤ × ℕ)) (L : List (List ℕ × ℤ × ℤ × ℤ)) : MwordTable.Input :=
  L.flatMap fun a => (wordCuts i1pCodeT a.1.reverse).flatMap fun u =>
    (wordTrans i1pCodeQ u.2).flatMap fun v => r.flatMap fun e =>
      [([e.1 * a.2.1], [e.2 :: u.1], v), ([e.1 * a.2.2.1], [[0, 1], e.2 :: u.1], v),
        ([e.1 * a.2.2.2], [[0, 1, 1], e.2 :: u.1], v)]

/-- The poles of the three prefactors. -/
def i1AtPole : ℕ → List (ℤ × ℕ)
  | 0 => [(1, 2), (-1, 1)]
  | 1 => [(1, 0), (-1, 2)]
  | _ => [(1, 1)]

/-- The 285 rows. -/
def i1AtIn : MwordTable.Input :=
  i1AtInput (i1AtPole 0) s2WordsA ++ (i1AtInput (i1AtPole 1) s2WordsB ++
    i1AtInput (i1AtPole 2) s2WordsC)

/-- The 16 terms; `ζ(2) ^ 2` occurs also in the form `10 s`. -/
def i1AtOut : MwordSum :=
  (i1TabWords3.flatMap fun a => [([a.1], [a.2.1]), ([a.1, [0, 1]], [a.2.2.1]),
    ([a.1, [0, 1, 1]], [a.2.2.2])]) ++ [([[], [0, 1], [0, 1]], [-5]), ([[]], [0, -35])]

theorem i1At_check : (i1AtTab.okInput i1AtIn && equal (i1AtTab.expand i1AtIn) i1AtOut) = true := by
  decide +kernel

/-- The letters in `q`. -/
noncomputable def i1AtRat : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | _ => ((0, 1, 0), (1, 1, 0))

theorem i1At_gaps {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1AtTab.gaps, I1UGap (i7FibKernel i1uRootT) i1AtRat y p := by
  simp only [i1AtTab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg]
  and_intros <;> i1u_unfold [i1AtRat, i7FibKernel, i1uRootT, ite_true, one_ne_zero, ite_false]
      <;> i1u_frac

theorem i1At_family (B : ℝ) : MwordFamily i1AtTab B (π ^ 4 / 360) (fun i => i1uRat (i1AtRat i))
    (fun i => i1uRat' (i1AtRat i)) (i7FibKernel i1uRootT) i1uRootT := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_)
    (i7Fib_kernel_good (by simp [i1uRootT]) (by simp [i1uRootT]) B)
    (fun p hp y hy => i1At_gaps hy p hp)
    (by simp [i1uRootT]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [i1AtTab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1AtRat] <;> constructor <;> positivity
  · simp only [i1AtTab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1AtTab, i1uRootT, ite_true, one_ne_zero, ite_false] <;>
      positivity
  · simp only [i1AtTab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1AtTab, i1AtRat, i1uRootT, ite_true, one_ne_zero, ite_false]
  · have c1111 : mwordInf [1, 1, 1, 1] = 0 := by
      have h := mwordInf_mul [1] [1, 1, 1] (by simp) (by simp)
      simp [HPL.shuffle, HPL.shuffleAux, mwordInf_c1] at h
      linarith
    have c111 : mwordInf [1, 1, 1] = 0 := by
      have h := mwordInf_mul [1] [1, 1] (by simp) (by simp)
      simp [HPL.shuffle, HPL.shuffleAux, mwordInf_c1] at h
      linarith
    simp only [i1AtTab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp [i1uRootT, keyValue, c1111, c111, mwordInf_c1, mwordInf_c11,
      mwordInf_c10, mwordInf_c01, mwordInf_c001, mwordInf_c010, mwordInf_c011, mwordInf_c100,
      mwordInf_c101, mwordInf_c110, mwordInf_c0001, mwordInf_c0010, mwordInf_c0011,
      mwordInf_c0100, mwordInf_c0101, mwordInf_c0110, mwordInf_c0111, mwordInf_c1000,
      mwordInf_c1001, mwordInf_c1010, mwordInf_c1011, mwordInf_c1100, mwordInf_c1101,
      mwordInf_c1110] <;> ring

variable {q : ℝ}

theorem i1AtRat_eq (k : ℕ) : i1uRat (i1AtRat k) q = i1pRootS q k := by
  match k with
  | 0 => simp [i1AtRat, i1uRat, i1uQuad, i1pRootS]
  | 1 => simp [i1AtRat, i1uRat, i1uQuad, i1pRootS]
  | k + 2 => simp [i1AtRat, i1uRat, i1uQuad, i1pRootS]

/-- The value of a list of rows. -/
noncomputable def i1AtVal (q : ℝ) (F : MwordTable.Input) : ℝ :=
  MwordTable.inputValue (π ^ 4 / 360) (fun i => i1uRat (i1AtRat i)) (i7FibKernel i1uRootT) F q

theorem i1AtVal_append (F G : MwordTable.Input) :
    i1AtVal q (F ++ G) = i1AtVal q F + i1AtVal q G := by
  simp [i1AtVal, MwordTable.inputValue]

theorem i1AtVal_flatMap {α : Type} (L : List α) (f : α → MwordTable.Input) :
    i1AtVal q (L.flatMap f) = (L.map fun a => i1AtVal q (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, i1AtVal_append, ih, List.map_cons, List.sum_cons]

theorem i1At_wordK (v : List ℕ) (x : ℝ) :
    mwordK (i7FibKernel i1uRootT) 0 v x = mword (v.map i1uRootT) x :=
  mwordK_eq_mword (fun k _ => by simp [i1uRootT]) (fun _ _ _ => rfl) x

theorem i1At_s2InQ (w : List ℕ) :
    s2InQ q w = wordCode i1pCodeQ (fun u => mword (u.map i1uRootT) q) w := by
  have h := wordCode_ite (f := i1pCodeQ) (g := fun i => if i = 3 then (1 : ℝ) else 0)
    (r := i1uRootT) (S := [1, 3, 4])
    (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v q) w
  · rw [← h, s2InQ]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [i1uRootT]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    unfold i1pCodeQ; split <;> simp_all

/-- A prefactor: a sum of simple poles. -/
noncomputable def i1AtPre (q : ℝ) (r : List (ℤ × ℕ)) (t : ℝ) : ℝ :=
  (r.map fun e => (e.1 : ℝ) * (t * (t + i1pRootS q e.2)⁻¹)).sum

theorem i1A_hasFP_word_pole {x : ℝ} {w : List ℝ} (hx : 0 ≤ x) (hw : ∀ x ∈ w, 0 ≤ x) :
    HasFP (fun t => t * (t + x)⁻¹ * mword w t) (mwordInf (x :: w)) := by
  rcases hx.eq_or_lt with rfl | hx
  · exact (hasFP_word_zero hw).congr fun t ht => by
      rw [add_zero, mul_inv_cancel₀ ht.ne', one_mul]
  · exact hasFP_word_simple hx hw

/-- **One of the three parts.** -/
theorem i1AtInput_hasFP (hq : 0 < q) (r : List (ℤ × ℕ)) (L : List (List ℕ × ℤ × ℤ × ℤ)) :
    HasFP (fun t => i1AtPre q r t * s2Sum L t q) (i1AtVal q (i1AtInput r L)) := by
  have hw (u : List ℕ) : ∀ x ∈ u.map (i1pRootS q), 0 ≤ x :=
    List.forall_mem_map.2 fun k _ => i1pRootS_nonneg hq k
  have H := hasFP_list_sum L fun a _ => hasFP_list_sum (wordCuts i1pCodeT a.1.reverse) fun u _ =>
    hasFP_list_sum (wordTrans i1pCodeQ u.2) fun v _ => hasFP_list_sum r fun e _ =>
      (i1A_hasFP_word_pole (i1pRootS_nonneg hq e.2) (hw u.1)).const_mul
        ((a.2.1 + a.2.2.1 * (π ^ 2 / 6) + a.2.2.2 * zeta3) * mword (v.map i1uRootT) q * e.1)
  refine (H.congr fun t _ => ?_).congr_val ?_
  · rw [s2Sum, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [s2Word, show s2InT q t = _ from funext i1p_s2InT, mwordConv_code,
      ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    rw [i1At_s2InQ, wordCode_eq, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    rw [i1AtPre, ← List.sum_map_mul_right]
    congr 1
    exact List.map_congr_left fun e _ => by ring
  · simp only [i1AtInput, i1AtVal_flatMap]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    congr 1
    refine List.map_congr_left fun u _ => ?_
    congr 1
    refine List.map_congr_left fun v _ => ?_
    congr 1
    refine List.map_congr_left fun e _ => ?_
    have h : (e.2 :: u.1).map (fun i => i1uRat (i1AtRat i) q) =
        i1pRootS q e.2 :: u.1.map (i1pRootS q) := by simp [i1AtRat_eq]
    simp only [i1AtVal, MwordTable.inputValue, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_cons, List.prod_nil, i1At_wordK, poly_cons, poly_nil] at h ⊢
    have r0 : i1pRootS q 0 = 0 := rfl
    have r1 : i1pRootS q 1 = 1 := rfl
    simp only [i1AtRat_eq, r0, r1, mwordInf_c01, mwordInf_c011]
    push_cast
    ring

/-- **The `t` step.** For all `q > 0` the finite part of the 201 terms over `t` is the sum of the
16 terms `i1TabWA3 q`. -/
theorem i1A_hasFP_t (hq : 0 < q) : HasFP (fun t => s2F t q) (i1TabWA3 q) := by
  have H := (((i1AtInput_hasFP hq (i1AtPole 0) s2WordsA).add (i1AtInput_hasFP hq (i1AtPole 1)
    s2WordsB)).add (i1AtInput_hasFP hq (i1AtPole 2) s2WordsC)).const_mul (1 / 2)
  refine (H.congr fun t ht => ?_).congr_val ?_
  · simp only [i1AtPole, i1AtPre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      i1pRootS]
    unfold s2F
    generalize s2Sum s2WordsA t q = A
    generalize s2Sum s2WordsB t q = B
    generalize s2Sum s2WordsC t q = C
    rw [show 2 * t ^ 2 * q + 2 * t ^ 2 + 4 * t * q + 2 * t + 2 * q =
      2 * ((t + 1) * (q * t + q + t)) by ring, show 2 * t * q + 2 * t + 2 * q =
      2 * (q * t + q + t) by ring, show 2 * t + 2 = 2 * (t + 1) by ring,
      show t + q / (1 + q) = (q * t + q + t) / (1 + q) by field_simp; ring]
    push_cast
    field_simp
    ring
  · have h := (i1At_family (q + 1)).expand_eq (by linarith) (by decide +kernel) i1At_check
      ⟨hq, by linarith⟩
    change i1AtVal q i1AtIn = _ at h
    rw [add_assoc, ← i1AtVal_append, ← i1AtVal_append, ← i1AtIn, h, i1AtOut, i1TabWA3, i1ATabSum]
    simp only [i1TabWords3, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, value_cons, value_nil, keyValue, i1At_wordK, poly_cons, poly_nil,
      List.headD_cons, List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil]
    have e1 : mwordInf [i1uRootT 0, i1uRootT 1] = π ^ 2 / 6 := by simp [i1uRootT, mwordInf_c01]
    have e2 : mwordInf [i1uRootT 0, i1uRootT 1, i1uRootT 1] = zeta3 := by
      simp [i1uRootT, mwordInf_c011]
    rw [e1, e2, mword_nil]
    push_cast
    ring

end QED.ThreeLoopE
