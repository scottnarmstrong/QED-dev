/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1H6Ray
public import QED.ThreeLoopE.SetEI1S2
import Mathlib.Tactic.FieldSimp

/-!
# The exchange of `t` and `p` in `i1uF` at fixed `q`

`h6_swap`: for all `q > 0` both iterated finite parts of `i1uF p q t` exist, and "first `t`, then
`p`" minus "first `p`, then `t`" is `i1TabS1 q`. With `i1TabS1_hasFP` this is `I1H6` (`i1H6`).
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {q v : ℝ}

/-! ### The moments -/

theorem h6_word_pole (hq : 0 < q) (i : ℕ) (w : List ℕ) :
    HasFP (fun v => v * (v + h6Let q i)⁻¹ * mword (w.map (h6Let q)) v)
      (mwordInf ((i :: w).map (h6Let q))) := by
  rcases eq_or_ne i 0 with rfl | hi
  · refine (hasFP_word_zero (h6Let_word hq w)).congr (fun v hv => ?_) |>.congr_val (by simp)
    rw [h6Let_zero, add_zero, mul_inv_cancel₀ hv.ne', one_mul]
  · exact hasFP_word_simple (h6Let_pos hq i hi) (h6Let_word hq w)

/-- The value of a sum of products. -/
noncomputable def h6InVal (q : ℝ) (F : MwordTable.Input) : ℝ :=
  MwordTable.inputValue 0 (fun i => i1uRat (h6Rat i)) (i7FibKernel i1uRootT) F q

theorem h6InVal_flatMap {α : Type} (L : List α) (f : α → MwordTable.Input) :
    h6InVal q (L.flatMap f) = (L.map fun a => h6InVal q (f a)).sum := h6_sum_flatMap L f _

theorem h6InVal_append (F G : MwordTable.Input) :
    h6InVal q (F ++ G) = h6InVal q F + h6InVal q G := by
  simp [h6InVal, MwordTable.inputValue]

theorem h6_mword_root (u : List ℕ) :
    mwordK (i7FibKernel i1uRootT) 0 u q = mword (u.map i1uRootT) q :=
  mwordK_eq_mword (fun k _ => by simp [i1uRootT]) (fun _ _ _ => rfl) q

theorem h6Let_eq : (fun i => i1uRat (h6Rat i) q) = h6Let q := rfl

theorem h6Cst_value (a : List ℕ × ℤ × ℤ × ℤ) (x : ℝ) : ((h6Cst a).map fun b =>
    (b.1 : ℝ) * ((b.2.map fun w => mwordInf (w.map (h6Let q))).prod * x)).sum = h6Zeta a * x := by
  simp [h6Cst, h6Zeta, mwordInf_c01, mwordInf_c011]
  ring

/-- A power of `log v` times a word. -/
theorem h6_log_word (hq : 0 < q) (hv : 0 < v) (n : ℕ) (w : List ℕ) :
    ((HPL.shuffle (List.replicate (n + 1) 0) w).map fun z => mword (z.map (h6Let q)) v).sum =
      log v ^ (n + 1) / ((n + 1).factorial : ℝ) * mword (w.map (h6Let q)) v := by
  have hz : MwordZeros (0 : ℝ) ((List.replicate (n + 1) 0).map (h6Let q)) := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    rw [(List.mem_replicate.1 hi).2, h6Let_zero]
  have h := mword_mul _ _ (h6Let_word hq (List.replicate (n + 1) 0)) (h6Let_word hq w) hv
  rw [s2_shuffle_map, List.map_map, mword, mwordK_of_zeros hz, List.length_map,
    List.length_replicate] at h
  exact h.symm

/-- **The moments of a list of terms.** -/
theorem h6_moment (hq : 0 < q) (H : List (ℕ × ℤ)) {L : List (List ℕ × ℤ × ℤ × ℤ)}
    (hL : h6Small L = true) : HasFP (fun v => (H.map fun h => (h.2 : ℝ) *
      (v * (v + h6Let q h.1)⁻¹)).sum * ∑ k ∈ Finset.range 3, log v ^ (k + 1) / (k + 1) *
        h6Val q L k v) (h6InVal q (h6Mom H L)) := by
  have key := hasFP_list_sum L fun a _ => hasFP_list_sum (h6Cuts a.1.reverse) fun c _ =>
    hasFP_list_sum (HPL.shuffle (List.replicate (c.2.1 + c.2.2.2.1 + 1) 0) c.1) fun z _ =>
      hasFP_list_sum H fun h _ => (h6_word_pole hq h.1 z).const_mul
        (h.2 * ((-1) ^ c.2.1 * ((c.2.1 + c.2.2.2.1).choose c.2.1 : ℝ)) *
          (h6Zeta a * (mwordInf (c.2.2.2.2.map (h6Let q)) * mword (c.2.2.1.map i1uRootT) q)))
  refine (key.congr fun v hv => ?_).congr_val ?_
  · rw [h6Val_sum hL fun k => log v ^ (k + 1) / (k + 1), ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    have e (z : List ℕ) : (H.map fun h => h.2 * ((-1) ^ c.2.1 *
        ((c.2.1 + c.2.2.2.1).choose c.2.1 : ℝ)) * (h6Zeta a * (mwordInf (c.2.2.2.2.map (h6Let q)) *
          mword (c.2.2.1.map i1uRootT) q)) * (v * (v + h6Let q h.1)⁻¹ *
            mword (z.map (h6Let q)) v)).sum = (H.map fun h => (h.2 : ℝ) *
              (v * (v + h6Let q h.1)⁻¹)).sum * ((-1) ^ c.2.1 *
        ((c.2.1 + c.2.2.2.1).choose c.2.1 : ℝ) * (h6Zeta a * (mwordInf (c.2.2.2.2.map (h6Let q)) *
          mword (c.2.2.1.map i1uRootT) q))) * mword (z.map (h6Let q)) v := by
      rw [mul_assoc, ← List.sum_map_mul_right]
      congr 1
      exact List.map_congr_left fun h _ => by ring
    simp only [e]
    rw [List.sum_map_mul_left, h6_log_word hq hv, h6Coef,
      Nat.cast_choose ℝ (Nat.le_add_right c.2.1 c.2.2.2.1), Nat.add_sub_cancel_left,
      Nat.factorial_succ]
    generalize (H.map fun h => (h.2 : ℝ) * (v * (v + h6Let q h.1)⁻¹)).sum = S
    push_cast
    have h1 : ((c.2.1 + c.2.2.2.1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (c.2.1 : ℝ) + c.2.2.2.1 + 1 ≠ 0 := by positivity
    field_simp
  · simp only [h6Mom, h6InVal_flatMap]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    congr 1
    refine List.map_congr_left fun c _ => ?_
    congr 1
    refine List.map_congr_left fun z _ => ?_
    congr 1
    refine List.map_congr_left fun h _ => ?_
    have e : h6InVal q ((h6Cst a).map fun b =>
        ([h.2 * ((-1) ^ c.2.1 * ((c.2.1 + c.2.2.2.1).choose c.2.1 : ℤ)) * b.1],
          (h.1 :: z) :: c.2.2.2.2 :: b.2, c.2.2.1)) = ((h6Cst a).map fun b => (b.1 : ℝ) *
        ((b.2.map fun w => mwordInf (w.map (h6Let q))).prod * (h.2 * ((-1) ^ c.2.1 *
          ((c.2.1 + c.2.2.2.1).choose c.2.1 : ℝ)) * mwordInf ((h.1 :: z).map (h6Let q)) *
            (mwordInf (c.2.2.2.2.map (h6Let q)) * mword (c.2.2.1.map i1uRootT) q)))).sum := by
      rw [h6InVal, MwordTable.inputValue, List.map_map]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, poly_cons, h6_mword_root, h6Let_eq, List.map_cons,
        List.prod_cons]
      push_cast
      simp only [zero_mul, add_zero]
      ring
    rw [e, h6Cst_value]
    ring

/-! ### The table -/

theorem h6_family : MwordFamily h6Tab (q + 1) 0 (fun i => i1uRat (h6Rat i))
    (fun i => i1uRat' (h6Rat i)) (i7FibKernel i1uRootT) i1uRootT := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_)
    (i7Fib_kernel_good (by simp [i1uRootT]) (by simp [i1uRootT]) _) (fun p hp y hy => ?_)
    (by simp [i1uRootT]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) (i1p_familyT 1).atom
  · simp only [h6Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [h6Rat] <;> constructor <;> positivity
  · revert p
    simp only [h6Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
      Int.cast_neg]
    and_intros <;> i1u_unfold [h6Rat, i7FibKernel, i1uRootT, ite_true, one_ne_zero, ite_false]
      <;> i1u_frac
  · simp only [h6Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [h6Tab, i1uRootT, ite_true, one_ne_zero, ite_false] <;>
      positivity
  · simp only [h6Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [h6Tab, h6Rat, i1uRootT, ite_true, one_ne_zero, ite_false]

/-- The value of the table. -/
theorem h6In_value (hq : 0 < q) : h6InVal q h6In = 2 * i1TabS1 q := by
  have h := h6_check
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hx : q ∈ Ioo 0 (q + 1) := ⟨hq, by linarith⟩
  have F := h6_family (q := q)
  have e := value_eq_of_equal (s := 0) (Λ := i1uRootT)
    (Y := fun w => mwordK (i7FibKernel i1uRootT) 0 w q) h3
  rw [mul_value _ _ (mwordK_mult F.good hx), ← expand_value F h1 h2 hx] at e
  have e2 : value 0 i1uRootT (fun w => mwordK (i7FibKernel i1uRootT) 0 w q) h6Out =
      4 * i1TabS1 q := by
    have sum (L : List (List ℕ × ℤ × ℤ × ℤ)) : value 0 i1uRootT
        (fun w => mwordK (i7FibKernel i1uRootT) 0 w q)
        (L.flatMap fun a => (h6Cst a).map fun b => (a.1 :: b.2, [b.1])) = i1ATabSum L q := by
      rw [value, h6_sum_flatMap, i1ATabSum]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      simp [h6Cst, keyValue, h6_mword_root, mwordInf_c01, mwordInf_c011, i1uRootT]
      ring
    rw [h6Out, value_append, sum, i1TabS1]
    simp [keyValue, mwordInf_c01, mwordInf_c0010, mwordInf_c0100, i1uRootT]
    ring
  rw [e2] at e
  simp [keyValue] at e
  rw [h6InVal]
  linarith

/-! ### The exchange -/

theorem h6_swapDecomp (hq : 0 < q) : ∃ m, 3 ≤ m ∧ SwapDecomp m (fun p y => i1uF p q y⁻¹)
    fun k v => if k < 3 then (-1) ^ k * h6A q k v else 0 := by
  have hF (x : ℝ) (hx : 0 < x) (y : ℝ) (hy : 0 < y) : i1uF x q y⁻¹ =
      wexpSide true (fun X Y => i1uF (exp X) q (exp (1 * Y))) x y +
        wexpSide false (fun X Y => i1uF (exp X) q (exp (-1 * Y))) x y := by
    unfold wexpSide
    rcases lt_or_ge y 1 with h | h
    · simp [h, exp_log hx, abs_of_neg (log_neg hy h), exp_neg, exp_log hy]
    · simp [not_lt.2 h, exp_log hx, abs_of_nonneg (log_nonneg h), exp_neg, exp_log hy]
  obtain ⟨m, hm, H⟩ := wexp_swapDecomp (K := 3) (A := fun k T => h6A q k (exp T))
    (h6F_mem_top hq) (h6F_mem_zero hq) hF fun T => (h6F_ray hq T).tendsto
  exact ⟨m, hm, H.congr_profile fun k v hv => by rw [exp_log hv]⟩

/-- The sum of the moments of the profiles. -/
theorem h6_moments (hq : 0 < q) {m : ℕ} (hm : 3 ≤ m)
    (H : ∀ k, ClassE fun v => if k < 3 then (-1) ^ k * h6A q k v else 0) :
    ∑ k ∈ Finset.range (m + 1), FP (fun v => (if k < 3 then (-1) ^ k * h6A q k v else 0) *
      (-log v) ^ (k + 1) / (k + 1)) = -i1TabS1 q := by
  have hE (k : ℕ) : ClassE fun v => (if k < 3 then (-1) ^ k * h6A q k v else 0) *
      (-log v) ^ (k + 1) / (k + 1) :=
    (((H k).mul (classE_log_pow (k + 1))).const_mul ((-1) ^ (k + 1) / (k + 1))).congr
      fun v _ => by rw [neg_pow (log v)]; ring
  have hf := hasFP_finset_sum (Finset.range (m + 1)) fun k _ => (hE k).fpable.hasFP
  refine hf.unique ?_
  have h3 := h6_moment hq [(0, 1), (2, -1)] h6_small₃
  have h5 := h6_moment hq [(2, 1)] h6_small₅
  refine (((h3.add h5).const_mul (-1 / 2)).congr fun v hv => ?_).congr_val ?_
  · rw [← Finset.sum_subset (Finset.range_mono (show 3 ≤ m + 1 by omega)) fun k _ hk => by
      rw [ite_eq_right fun h => hk (Finset.mem_range.2 h)]; simp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6Let_zero, add_zero,
      mul_inv_cancel₀ hv.ne', Finset.sum_range_succ, Finset.sum_range_zero, h6A]
    push_cast
    simp
    ring
  · rw [← h6InVal_append, ← h6In, h6In_value hq]
    ring

/-- **The exchange of `t` and `p`**, for all `q > 0`. -/
theorem h6_swap (hq : 0 < q) : FPable (fun p => FP fun t => i1uF p q t) ∧
    FPable (fun t => FP fun p => i1uF p q t) ∧
    (FP fun p => FP fun t => i1uF p q t) - (FP fun t => FP fun p => i1uF p q t) =
      i1TabS1 q := by
  obtain ⟨m, hm, H⟩ := h6_swapDecomp hq
  obtain ⟨A, B, hA, hB, h⟩ := H.hasIterFP
  rw [h6_moments hq hm H.1] at h
  obtain ⟨-, a2, a3⟩ := hA.fp_eq
  obtain ⟨-, b2, b3⟩ := hB.fp_eq
  have e (p : ℝ) : (FP fun y => i1uF p q y⁻¹) = FP fun t => i1uF p q t := h6_fp_inv _
  simp only [e] at b2 b3
  have a2' : FPable fun t => FP fun p => i1uF p q t := by
    obtain ⟨c, hc⟩ := a2
    exact ⟨c, (h6_hasFP_inv (f := fun t => FP fun p => i1uF p q t)).1 hc⟩
  have a3' := h6_fp_inv fun t => FP fun p => i1uF p q t
  refine ⟨b2, a2', ?_⟩
  rw [← a3', a3, b3]
  linarith

/-- **H6.** -/
theorem i1H6 : I1H6 := ⟨i1TabS1, ae_dlog_pos.mono fun _ hq => ⟨(h6_swap hq).1, (h6_swap hq).2.2⟩,
  i1TabS1_hasFP⟩

end QED.ThreeLoopE

end
