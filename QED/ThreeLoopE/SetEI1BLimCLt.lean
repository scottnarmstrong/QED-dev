/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BH10Lt
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Side B, chart `lt`: the limit `s → ∞` at fixed `w`

`i1BLtLimC_of_inf` reduces `I1BLtLimC` to regularized values at `s = ∞`: for row 1 minus row 2 and
for row 5 the value is `18 ζ(3)`, for the tables without the outermost letters `12 ζ(2)`, and for
row 1 minus row 2 without two letters it is `0`. **These five values are hypotheses here.** The
polynomial in `log s` is then `18 ζ(3) + 12 ζ(2) log s` for both.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- All terms with a nonempty word in `s`, the outermost letter removed. -/
def i1BStripAll (T : List I1TabTerm) : List I1TabTerm :=
  (List.range 9).flatMap fun l => i1BStrip l T

/-- Row 1 minus row 2. -/
def i1BLtD : List I1TabTerm := i1WB2Lt1 ++ i1WB2Lt2.map fun c => (-1 * c.1, c.2)

variable {T : List I1TabTerm} {g : ℝ}

theorem i1BLetters.stripAll (hT : i1BLetters 9 T) : i1BLetters 9 (i1BStripAll T) := fun c hc => by
  obtain ⟨l, _, h⟩ := List.mem_flatMap.1 hc
  exact hT.strip c h

theorem i1BLtAsym_flatMap (L : List ℕ) (F : ℕ → List I1TabTerm) (n : ℕ) :
    (i1BLtAsym (L.flatMap F) g).coeff n = (L.map fun l => (i1BLtAsym (F l) g).coeff n).sum := by
  induction L with
  | nil => simp [i1BLtAsym]
  | cons a L ih => rw [List.flatMap_cons, i1BLtAsym_append, coeff_add, ih]; simp

theorem i1BLtAsym_succ (hT : i1BLetters 9 T) (n : ℕ) :
    (i1BLtAsym T g).coeff (n + 1) = (i1BLtAsym (i1BStripAll T) g).coeff n / (n + 1) := by
  rw [i1BLtAsym_coeff_succ hT, i1BStripAll, i1BLtAsym_flatMap]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    List.nil_append, add_zero, zero_add]

/-- A table for `s → ∞`, with an error smaller than every power of the logarithm. -/
theorem i1BLtT_expansion_inf (T : List I1TabTerm) {w : ℝ} (hw : 0 < w) :
    I4OuterLogExpansion atTop (fun s => i1BLtT T s w) (i1BLtAsym T (i1BG w)) := by
  have hg := i1BG_pos hw
  have h := i4_outer_log_expansion_sum (l := atTop) T
    (fun c s => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      mword (c.2.2.2.2.map i1WB2GLt) (i1BG w) * mword (c.2.2.2.1.map (i1WB2SLt (i1BG w))) s)
    (fun c => C ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      mword (c.2.2.2.2.map i1WB2GLt) (i1BG w)) * mwordAsym (c.2.2.2.1.map (i1WB2SLt (i1BG w))))
    fun c _ => i4_outer_log_expansion_mul_const (mword_expansion_atTop fun r hr => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr
      exact i1WB2SLt_nonneg hg a) _
  refine i4_outer_log_expansion_congr h (.of_forall fun s => ?_)
  exact congrArg List.sum (List.map_congr_left fun c _ => by ring)

theorem i1BLtD_letters : i1BLetters 9 i1BLtD ∧ i1BLetters 9 i1WB2Lt5 := by decide +kernel

theorem i1BLtD_check : i1BZero 48 (i1BStripAll (i1BStripAll (i1BStripAll i1BLtD))) = true ∧
    i1BZero 48 (i1BStripAll (i1BStripAll i1WB2Lt5)) = true := by decide +kernel

theorem i1BLtAsym_of_zero (hg : 0 < g) (h : i1BZero 48 T = true) : i1BLtAsym T g = 0 :=
  i1BLtAsym_eq_zero hg (by simp [i1BZero_sound h])

/-- The polynomial from its values. -/
theorem i1BLtAsym_eq_of (hT : i1BLetters 9 T) {a b : ℝ} (h0 : i1BLtInf T g = a)
    (h1 : i1BLtInf (i1BStripAll T) g = b) (h2 : i1BLtAsym (i1BStripAll (i1BStripAll T)) g = 0) :
    i1BLtAsym T g = C a + C b * X := by
  ext n
  match n with
  | 0 => simp [i1BLtAsym_coeff_zero, h0]
  | 1 => rw [i1BLtAsym_succ hT, i1BLtAsym_coeff_zero, h1]; simp
  | n + 2 =>
    rw [i1BLtAsym_succ hT, i1BLtAsym_succ hT.stripAll, h2]
    simp

/-- **The limit `s → ∞` from regularized values.** -/
theorem i1BLtLimC_of_inf (hA : I1BLtVanish i1BLtA)
    (d0 : ∀ g, 0 < g → i1BLtInf i1BLtD g = 18 * zeta3)
    (d1 : ∀ g, 0 < g → i1BLtInf (i1BStripAll i1BLtD) g = 12 * (π ^ 2 / 6))
    (d2 : I1BLtInfZero (i1BStripAll (i1BStripAll i1BLtD)))
    (e0 : ∀ g, 0 < g → i1BLtInf i1WB2Lt5 g = 18 * zeta3)
    (e1 : ∀ g, 0 < g → i1BLtInf (i1BStripAll i1WB2Lt5) g = 12 * (π ^ 2 / 6)) : I1BLtLimC := by
  intro w hw
  have hg := i1BG_pos hw
  have hD : i1BLtAsym i1BLtD (i1BG w) = C (18 * zeta3) + C (12 * (π ^ 2 / 6)) * X := by
    refine i1BLtAsym_eq_of i1BLtD_letters.1 (d0 _ hg) (d1 _ hg) ?_
    ext n
    cases n with
    | zero => rw [i1BLtAsym_coeff_zero, d2 _ hg, coeff_zero]
    | succ n =>
      rw [i1BLtAsym_succ i1BLtD_letters.1.stripAll.stripAll,
        i1BLtAsym_of_zero hg i1BLtD_check.1]
      simp
  have h5 : i1BLtAsym i1WB2Lt5 (i1BG w) = C (18 * zeta3) + C (12 * (π ^ 2 / 6)) * X :=
    i1BLtAsym_eq_of i1BLtD_letters.2 (e0 _ hg) (e1 _ hg) (i1BLtAsym_of_zero hg i1BLtD_check.2)
  have h4 : i1BLtAsym i1BLtA (i1BG w) = 0 := i1BLtAsym_eq_zero hg (hA _ hg)
  -- the prefactors
  have key (F : ℝ → ℝ) (a A : ℝ) (h : ∀ s, 0 < s → |F s - a| ≤ A / s) :
      I4OuterLogExpansion atTop F (C a) := by
    have h1 : I4OuterLogExpansion atTop (fun s => F s - a) 0 := by
      refine expansion_top_of_bound (A := A) one_pos ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [rpow_neg_one, ← div_eq_mul_inv]
      exact h s hs
    have := i4_outer_log_expansion_add h1 (i4_outer_log_expansion_const _ a)
    simpa using this
  have a1 := key (fun s => s / (s + w)) 1 w fun s hs => by
    have : s / (s + w) - 1 = -(w / (s + w)) := by field_simp; ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hw.le hs (by linarith)
  have b1 := key (fun s => w / (s + w)) 0 w fun s hs => by
    rw [sub_zero, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hw.le hs (by linarith)
  have b2 := key (fun s => 1 / (1 + s + w)) 0 1 fun s hs => by
    rw [sub_zero, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one hs (by linarith)
  have a2 := key (fun s => s / (1 + s + w)) 1 (1 + w) fun s hs => by
    have : s / (1 + s + w) - 1 = -((1 + w) / (1 + s + w)) := by field_simp; ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by linarith) hs (by linarith)
  have t (T : List I1TabTerm) := i1BLtT_expansion_inf T hw
  have h := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_sub
    (i4_outer_log_expansion_add (i4_outer_log_expansion_add (i4_outer_log_expansion_add
      (i4_outer_log_expansion_mul a1 (t i1BLtD))
      (i4_outer_log_expansion_mul b1 (t i1WB2Lt2)))
      (i4_outer_log_expansion_mul (i4_outer_log_expansion_mul a1 b2) (t i1WB2Lt3)))
      (i4_outer_log_expansion_mul (i4_outer_log_expansion_mul_const
        (i4_outer_log_expansion_mul a1 a2) (1 / w)) (t i1BLtA)))
      (i4_outer_log_expansion_mul (i4_outer_log_expansion_mul_const
        (i4_outer_log_expansion_mul a1 a2) (1 / (1 + w))) (t i1WB2Lt5))) (1 / 12)
  rw [hD, h5, h4] at h
  refine (expansion_lim h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have eD : i1BLtT i1BLtD s w = i1BLtT i1WB2Lt1 s w - i1BLtT i1WB2Lt2 s w := by
    rw [i1BLtT, i1BLtD, i1TabSum_append, i1TabSum_int_mul]
    simp only [i1BLtT]
    push_cast
    ring
  rw [eD, i1BLt]
  simp only [cutPoly_eval, Finset.sum_range_succ, Finset.sum_range_zero, i1BLtC, eval_mul, eval_add,
    eval_sub, eval_C, eval_X, mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one]
  field_simp
  ring

/-- The row pair tends to `0` for `s → ∞`, from the four regularized values. -/
theorem i1BLtA_vanish_of_inf (hA : I1BLtInfZero i1BLtA) (h0 : I1BLtInfZero i1BLtE0)
    (h1 : I1BLtInfZero i1BLtE1) (h00 : I1BLtInfZero i1BLtE00) : I1BLtVanish i1BLtA := by
  have lE {T : List I1TabTerm} (h : i1BLetters 9 T) : i1BLetters 9 (i1BLtE T) :=
    h.strip.append h.strip
  have mem {l : ℕ} (hl : l ∈ Finset.Ico 3 9) : l ∈ Finset.Ico 2 9 := by
    simp only [Finset.mem_Ico] at hl ⊢; omega
  have m2 : 2 ∈ Finset.Ico 2 9 := by simp
  have v00 : I1BLtVanish i1BLtE00 := .of_inf (lE (lE i1BLtA_letters))
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE00_strip.2 l (mem hl)))
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound i1BLtE00_strip.1)
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound (i1BLtE00_strip.2 2 m2)) h00
  have v0 : I1BLtVanish i1BLtE0 := .of_inf (lE i1BLtA_letters)
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE0_strip l (mem hl))) v00
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound (i1BLtE0_strip 2 m2)) h0
  have v1 : I1BLtVanish i1BLtE1 := .of_inf i1BLtA_letters.strip
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE1_strip.2 l (mem hl)))
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound i1BLtE1_strip.1)
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound (i1BLtE1_strip.2 2 m2)) h1
  exact .of_inf i1BLtA_letters (fun l hl _ _ _ _ => i1BZero_sound (i1BLtA_strip l hl)) v0 v1 hA

/-- **The half `p < q` of `H10`** from nine regularized values at `s = ∞` and the two corner
limits. All eleven are hypotheses. -/
theorem i1BH10Lt_of_values (hA : I1BLtInfZero i1BLtA) (h0 : I1BLtInfZero i1BLtE0)
    (h1 : I1BLtInfZero i1BLtE1) (h00 : I1BLtInfZero i1BLtE00)
    (d0 : ∀ g, 0 < g → i1BLtInf i1BLtD g = 18 * zeta3)
    (d1 : ∀ g, 0 < g → i1BLtInf (i1BStripAll i1BLtD) g = 12 * (π ^ 2 / 6))
    (d2 : I1BLtInfZero (i1BStripAll (i1BStripAll i1BLtD)))
    (e0 : ∀ g, 0 < g → i1BLtInf i1WB2Lt5 g = 18 * zeta3)
    (e1 : ∀ g, 0 < g → i1BLtInf (i1BStripAll i1WB2Lt5) g = 12 * (π ^ 2 / 6))
    (hH : I1BLtLimH) (hP : I1BLtLimPhi) : I1BH10Lt :=
  i1BH10Lt_of_inf hA h0 h1 h00 hH hP
    (i1BLtLimC_of_inf (i1BLtA_vanish_of_inf hA h0 h1 h00) d0 d1 d2 e0 e1)

end QED.ThreeLoopE

end
