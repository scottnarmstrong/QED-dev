/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BJoinLt
public import QED.ThreeLoopE.SetEI1BLimPhiGt
public import QED.ThreeLoopE.SetEI1BRayId
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two corner limits of the density in the chart `lt`

With `s = V * w` and `V` fixed, the density `i1BLt` tends to its profile at `w = 0` and at `w = ∞`:
`i1BLt_limH : I1BLtLimH` and `i1BLt_limPhi : I1BLtLimPhi`. The limits of the tables are from
`RayLetters.table`, the identities between the tables and the profiles from `SetEI1BRayId`.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-! ### The origin -/

/-- `1 / (w * g)` as a function of `w`. -/
noncomputable def i1BLtU (y : ℝ) : ℝ := (1 + √(1 + y))⁻¹

theorem i1BLtU_pos (y : ℝ) : 0 < i1BLtU y := by unfold i1BLtU; positivity

theorem i1BLtU_zero : i1BLtU 0 = 1 / 2 := by norm_num [i1BLtU]

theorem i1BLtU_diff : DifferentiableAt ℝ i1BLtU 0 := by
  unfold i1BLtU
  have : DifferentiableAt ℝ (fun y : ℝ => √(1 + y)) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by norm_num)
  exact DifferentiableAt.inv (by fun_prop) (by positivity)

theorem i1BG_eq_inv (y : ℝ) : i1BG y = (y * i1BLtU y)⁻¹ := by
  rw [i1BG, i1BLtU, mul_inv, inv_inv, div_eq_inv_mul]

/-- A letter that vanishes like `w / 2` at `w = 0`. -/
theorem i1BLt_small {i : ℕ} {u : ℝ → ℝ} (h : ∀ a, 0 < a → i1WB2SLt a⁻¹ i = a * u a)
    (hu : DifferentiableAt ℝ u 0) (h0 : u 0 = 1) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |i1WB2SLt (i1BG y) i / y - 1 / 2| ≤ C * y := by
  have hd : DifferentiableAt ℝ (fun y => i1BLtU y * u (y * i1BLtU y)) 0 :=
    i1BLtU_diff.mul (DifferentiableAt.comp (0 : ℝ) (by simpa using hu)
      (differentiableAt_id.mul i1BLtU_diff))
  obtain ⟨C, hC⟩ := h6_diff hd
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with y h1 h2
  have h2 : 0 < y := h2
  rw [zero_mul, h0, mul_one, i1BLtU_zero] at h1
  rw [i1BG_eq_inv, h _ (mul_pos h2 (i1BLtU_pos y)), mul_assoc, mul_div_cancel_left₀ _ h2.ne']
  exact h1

/-- The letters on the ray `s = V * w`, `w → 0`. -/
theorem i1BLt_rayZero : RayLetters (fun i y => i1WB2SLt (i1BG y) i / y) i1BLtBig
    fun i => i1WB2GGt (i1BLtTau i) where
  zero _ := zero_div _
  rho_zero := rfl
  big_zero := rfl
  nonneg i _ hy := div_nonneg (i1WB2SLt_nonneg (i1BG_pos hy) i) hy.le
  small i hi hb := by
    match i with
    | 0 => exact absurd rfl hi
    | 1 =>
      refine ⟨by simp [i1BLtTau, i1WB2GGt], 0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y h2
      have h2 : 0 < y := h2
      have e : i1WB2SLt (i1BG y) 1 = y := i1BG_eq h2
      rw [e, div_self h2.ne']
      simp [i1BLtTau, i1WB2GGt]
    | 3 =>
      refine ⟨by simp [i1BLtTau, i1WB2GGt], i1BLt_small (u := fun a => 1 + a)
        (fun a ha => ?_) (by fun_prop) (by simp)⟩
      simp only [i1WB2SLt]; field_simp
    | 6 =>
      refine ⟨by simp [i1BLtTau, i1WB2GGt], i1BLt_small
        (u := fun a => (1 + a) ^ 2 * (2 + a) / (2 + 2 * a + a ^ 2))
        (fun a ha => ?_) (.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)⟩
      simp only [i1WB2SLt]; field_simp
    | 7 =>
      refine ⟨by simp [i1BLtTau, i1WB2GGt], i1BLt_small
        (u := fun a => (1 + a) ^ 3 / (1 + a + a ^ 2))
        (fun a ha => ?_) (.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)⟩
      simp only [i1WB2SLt]; field_simp
    | 2 | 4 | 5 | _ + 8 => simp [i1BLtBig] at hb
  large i hb := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y h2
    have h2 : 0 < y := h2
    refine div_le_div_of_nonneg_right ?_ h2.le
    have hg := i1BG_pos h2
    generalize i1BG y = g at *
    match i with
    | 0 | 1 | 3 | 6 | 7 => simp [i1BLtBig] at hb
    | 2 | 4 | 5 | _ + 8 =>
      simp only [i1WB2SLt]
      rw [le_div_iff₀ (by positivity), ← sub_nonneg]
      ring_nf
      positivity

theorem i1WB2GLt_swap : (fun i => i1WB2GGt (i1InfSwap i)) = i1WB2GLt := funext i1InfSwap_eq

theorem i1BLt_letters_nonneg (v : List ℕ) : ∀ r ∈ v.map i1WB2GLt, 0 ≤ r := fun r hr => by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
  exact (i1WB2GLt_nonneg b).elim (fun h => h.ge) le_of_lt

/-- A table on the ray `s = V * w`, `w = exp (-Y)`. -/
theorem i1BLtT_ray (T : List I1TabTerm) {V : ℝ} (hV : 0 < V) :
    S2Eq (fun Y => i1BLtT T (V * exp (-Y)) (exp (-Y)))
      fun Y => rayTab i1BLtBig i1BLtTau i1InfSwap 1 (-1) true T V (-Y) := by
  refine (i1BLt_rayZero.table (-1) hV (S := fun Y => i1WB2SLt (i1BG (exp (-Y)))) (G := i1WB2GLt)
    (γ := fun Y => i1BG (exp (-Y))) (L := fun v Y => (mwordAsym (v.map i1WB2GLt)).eval
      (1 * Y + log 2)) (fun Y i => ?_) (fun v => s2Eq_word_top one_pos
        (fun Y => i1BG_pos (exp_pos _)) i1BG_log_zero (i1BLt_letters_nonneg v)) T).congr
          (fun Y _ => ?_) fun Y => ?_
  · rw [neg_one_mul, mul_div_cancel₀ _ (exp_pos _).ne']
  · rw [i1BLtT, neg_one_mul, mul_comm V]
  · simp only [rayTab, rayGLim, i1WB2GLt_swap, ite_true]
    push_cast
    simp only [one_mul, neg_mul, neg_neg]

/-- **The density on the ray `s = V * w`, `w = exp (-Y)`.** -/
theorem i1BLt_ray {V : ℝ} (hV : 0 < V) : S2Eq (fun Y => i1BLt (V * exp (-Y)) (exp (-Y)))
    fun Y => (cutPoly 4 fun k => i1CorrHLt k V).eval (-Y) := by
  have h1 : V + 1 ≠ 0 := by positivity
  have p3 := h6_eq_of_diff (G := fun y => V / ((V + 1) * (1 + (V + 1) * y))) (c := V / (V + 1))
    (.div (by fun_prop) (by fun_prop) (by simpa using h1)) (by simp) fun Y => rfl
  have p4 := h6_eq_of_diff (G := fun y => V ^ 2 / ((V + 1) * (1 + (V + 1) * y)))
    (c := V ^ 2 / (V + 1))
    (.div (by fun_prop) (by fun_prop) (by simpa using h1)) (by simp) fun Y => rfl
  have p5 := h6_eq_of_diff (G := fun y => -(V ^ 2 * y / ((1 + y) * (V + 1) * (1 + (V + 1) * y))))
    (c := 0) (.neg (.div (by fun_prop) (by fun_prop) (by simpa using h1))) (by simp) fun Y => rfl
  refine (((((S2Eq.const (V / (V + 1))).mul (i1BLtT_ray i1WB2Lt1 hV)).add
    ((S2Eq.const ((1 - V) / (V + 1))).mul (i1BLtT_ray i1WB2Lt2 hV))).add
    (p3.mul (i1BLtT_ray i1WB2Lt3 hV))).add (p4.mul (i1BLtT_ray i1BLtA hV))).add
    (p5.mul (i1BLtT_ray i1WB2Lt5 hV)) |>.mul (S2Eq.const (1 / 12)) |>.congr (fun Y _ => ?_)
      fun Y => ?_
  · have hw := exp_pos (-Y)
    rw [i1BLt]
    generalize exp (-Y) = w at *
    have e1 : V * w + w = (V + 1) * w := by ring
    have e2 : 1 + V * w + w = 1 + (V + 1) * w := by ring
    rw [e1, e2]
    have h2 : 1 + (V + 1) * w ≠ 0 := by positivity
    have h3 : 1 + w ≠ 0 := by positivity
    field_simp
    ring
  · have h := i1BLtH_id V (-Y)
    simp only [cutPoly_eval, Finset.sum_range_succ, Finset.sum_range_zero, i1CorrHLt] at h ⊢
    field_simp
    linear_combination 2 * h

/-- **The limit at the origin.** -/
theorem i1BLt_limH : I1BLtLimH := by
  intro V hV
  refine ((i1BLt_ray hV).tendsto.comp (tendsto_neg_atBot_atTop.comp
    tendsto_log_nhdsGT_zero)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw : 0 < w := hw
  simp only [Function.comp_apply, neg_neg, exp_log hw]

/-! ### The point `w = ∞` -/

/-- The letters divided by `w`, as functions of `g`. -/
noncomputable def i1BLtTopD (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (g + 1) ^ 2 / (2 * g + 1)
  | 3 => (g + 1) / (2 * g + 1)
  | 4 => g + 1
  | 5 => (g + 1) ^ 4 / ((2 * g + 1) * (2 * g ^ 2 + 2 * g + 1))
  | 6 => (g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1)
  | 7 => (g + 1) ^ 3 / ((2 * g + 1) * (g ^ 2 + g + 1))
  | _ => (g + 1) ^ 3 / (3 * g ^ 2 + 3 * g + 1)

theorem i1BLtTopD_eq {g : ℝ} (hg : 0 < g) (i : ℕ) :
    i1WB2SLt g i = (2 * g + 1) / g ^ 2 * i1BLtTopD g i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
    simp only [i1WB2SLt, i1BLtTopD]
    try field_simp
    try simp

theorem i1BLtTopD_diff (i : ℕ) : DifferentiableAt ℝ (fun g => i1BLtTopD g i) 0 ∧
    i1BLtTopD 0 i = i1WB2GGt (i1BGtTau i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
    refine ⟨?_, by simp [i1BLtTopD, i1BGtTau, i1WB2GGt]⟩
    simp only [i1BLtTopD]
    first
      | exact differentiableAt_const _
      | exact DifferentiableAt.div (by fun_prop) (by fun_prop) (by norm_num)
      | fun_prop

/-- The letters on the ray `s = V * w`, `w → ∞`. -/
theorem i1BLt_rayTop : RayLetters (fun i y => i1BLtTopD (i1BGtPhiG y) i) (fun _ => false)
    fun i => i1WB2GGt (i1BGtTau i) where
  zero _ := rfl
  rho_zero := rfl
  big_zero := rfl
  nonneg i _ hy := by
    have := i1BGtG_pos hy
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [i1BLtTopD]; positivity
  small i hi _ := by
    obtain ⟨h1, h2⟩ := i1BLtTopD_diff i
    refine ⟨?_, ?_⟩
    · match i with
      | 0 => exact absurd rfl hi
      | _ + 1 => simp [i1BGtTau, i1WB2GGt]
    · have := h6_diff (G := fun y => i1BLtTopD (i1BGtPhiG y) i)
        (DifferentiableAt.comp (g := fun g => i1BLtTopD g i) (0 : ℝ) (by rwa [i1BGtG_zero])
          i1BGtG_diff)
      simpa only [i1BGtG_zero, h2] using this
  large _ h := absurd h (by simp)

/-- A table on the ray `s = V * w`, `w = exp (2 * Y)`. -/
theorem i1BLtT_top_ray (T : List I1TabTerm) {V : ℝ} (hV : 0 < V) :
    S2Eq (fun Y => i1BLtT T (V * exp (2 * Y)) (exp (2 * Y)))
      fun Y => rayTab (fun _ => false) i1BGtTau i1InfSwap 1 (-1 / 2) false T V (2 * Y) := by
  refine (i1BLt_rayTop.table 2 hV (S := fun Y => i1WB2SLt (i1BGtPhiG (exp (-Y)))) (G := i1WB2GLt)
    (γ := fun Y => i1BGtPhiG (exp (-Y))) (L := fun v Y => h6Pow (-1 * Y + 0) (v.map i1WB2GLt))
      (fun Y i => ?_) (fun v => s2Eq_word_bot (by norm_num)
        (fun Y => i1BGtG_pos (exp_pos _)) i1BGtG_log (i1BLt_letters_nonneg v)) T).congr
          (fun Y _ => ?_) fun Y => ?_
  · rw [i1BLtTopD_eq (i1BGtG_pos (exp_pos _)), ← i1BG_exp_two, i1BG_eq (exp_pos _)]
  · rw [i1BLtT, i1BG_exp_two, mul_comm V]
  · simp only [rayTab, rayGLim, i1WB2GLt_swap, Bool.false_eq_true, ite_false]
    push_cast
    rw [show -1 * Y + 0 = -1 / 2 * (2 * Y) by ring]
    simp only [one_mul]

/-- **The density on the ray `s = V * w`, `w = exp (2 * Y)`.** -/
theorem i1BLt_top_ray {V : ℝ} (hV : 0 < V) : S2Eq (fun Y => i1BLt (V * exp (2 * Y)) (exp (2 * Y)))
    fun Y => (cutPoly 4 fun k => i1CorrPhiLt k V).eval (2 * Y) := by
  have h1 : V + 1 ≠ 0 := by positivity
  have p3 := h6_eq_of_diff (G := fun y => V * y ^ 2 / ((V + 1) * (y ^ 2 + (V + 1)))) (c := 0)
    (.div (by fun_prop) (by fun_prop) (by simpa using h1)) (by simp) fun Y => rfl
  have p4 := h6_eq_of_diff (G := fun y => V ^ 2 * y ^ 2 / ((V + 1) * (y ^ 2 + (V + 1)))) (c := 0)
    (.div (by fun_prop) (by fun_prop) (by simpa using h1)) (by simp) fun Y => rfl
  have p5 := h6_eq_of_diff
    (G := fun y => -(V ^ 2 * y ^ 2 / ((y ^ 2 + 1) * (V + 1) * (y ^ 2 + (V + 1)))))
    (c := 0) (.neg (.div (by fun_prop) (by fun_prop) (by simpa using h1))) (by simp) fun Y => rfl
  refine (((((S2Eq.const (V / (V + 1))).mul (i1BLtT_top_ray i1WB2Lt1 hV)).add
    ((S2Eq.const ((1 - V) / (V + 1))).mul (i1BLtT_top_ray i1WB2Lt2 hV))).add
    (p3.mul (i1BLtT_top_ray i1WB2Lt3 hV))).add (p4.mul (i1BLtT_top_ray i1BLtA hV))).add
    (p5.mul (i1BLtT_top_ray i1WB2Lt5 hV)) |>.mul (S2Eq.const (1 / 12)) |>.congr (fun Y _ => ?_)
      fun Y => ?_
  · have hy := exp_pos (-Y)
    have e : exp (2 * Y) = (exp (-Y) ^ 2)⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
    rw [i1BLt, e]
    generalize exp (-Y) = y at *
    have e1 : V * (y ^ 2)⁻¹ + (y ^ 2)⁻¹ = (V + 1) / y ^ 2 := by field_simp
    have e2 : 1 + V * (y ^ 2)⁻¹ + (y ^ 2)⁻¹ = (y ^ 2 + (V + 1)) / y ^ 2 := by field_simp; ring
    have e3 : 1 + (y ^ 2)⁻¹ = (y ^ 2 + 1) / y ^ 2 := by field_simp
    rw [e1, e2, e3]
    have h2 : y ^ 2 + (V + 1) ≠ 0 := by positivity
    have h3 : y ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  · have h := i1BLtPhi_id V (2 * Y)
    simp only [cutPoly_eval, Finset.sum_range_succ, Finset.sum_range_zero, i1CorrPhiLt] at h ⊢
    generalize rayTab _ _ _ _ _ _ i1WB2Lt1 _ _ = a at h ⊢
    generalize rayTab _ _ _ _ _ _ i1WB2Lt2 _ _ = b at h ⊢
    field_simp
    linear_combination 6 * h

/-- **The limit at `w = ∞`.** -/
theorem i1BLt_limPhi : I1BLtLimPhi := by
  intro V hV
  refine ((i1BLt_top_ray hV).tendsto.comp (tendsto_log_atTop.atTop_div_const two_pos)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  simp only [Function.comp_apply, show 2 * (log w / 2) = log w by ring, exp_log hw]

end QED.ThreeLoopE

end
