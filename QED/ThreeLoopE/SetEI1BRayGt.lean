/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRay
public import QED.ThreeLoopE.SetEI1BDensGt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Side B, chart `gt`: the density on a ray at the origin

`i1BGt_ray`: for `s = v w`, `w = exp (-Y) → 0`, the density `i1BGt` is the sum of the limits of the
five tables, `i1BGtRay`, up to terms smaller than every power of `1 / Y`.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

namespace I1BGtOrigin

/-- `i1BG y * y`, a smooth function at `y = 0`. -/
noncomputable def u (y : ℝ) : ℝ := 1 + √(1 + y)

theorem u_pos (y : ℝ) : 0 < u y := by unfold u; positivity

theorem u_zero : u 0 = 2 := by norm_num [u]

theorem u_diff : DifferentiableAt ℝ u 0 := by
  have h : DifferentiableAt ℝ (fun y : ℝ => 1 + y) 0 := by fun_prop
  exact (h.sqrt (by norm_num)).const_add 1

theorem u_sq {y : ℝ} (hy : 0 < y) : y = u y * (u y - 2) := by
  have := Real.sq_sqrt (show 0 ≤ 1 + y by linarith)
  unfold u
  nlinarith

theorem g_eq (y : ℝ) : i1BG y = u y / y := rfl

/-- The letters that are large on the ray. -/
def big (i : ℕ) : Bool := i = 1 || i = 3 || i = 5 || 8 ≤ i

/-- The limits of the other letters, divided by `w`. -/
noncomputable def rho : ℕ → ℝ
  | 0 => 0
  | 2 => 1
  | _ => 1 / 2

/-- The letters divided by `w`. -/
noncomputable def d (i : ℕ) (y : ℝ) : ℝ := i1WB2SGt (i1BG y) i / y

theorem letters : RayLetters d big rho where
  zero y := by simp [d, i1WB2SGt]
  rho_zero := rfl
  big_zero := by decide
  nonneg i y hy := by
    have := i1BG_pos hy
    unfold d
    match i with
    | 0 => simp [i1WB2SGt]
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [i1WB2SGt]; positivity
  small i h0 hi := by
    have h2 := u_diff
    have key {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F 0) (h : F 0 = rho i)
        (e : ∀ y, 0 < y → d i y = F y) :
        ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |d i y - rho i| ≤ C * y := by
      obtain ⟨C, hC⟩ := h6_diff hF
      refine ⟨C, ?_⟩
      filter_upwards [hC, self_mem_nhdsWithin] with y h1 hy
      rwa [e y hy, ← h]
    match i with
    | 0 => exact absurd rfl h0
    | 1 | 3 | 5 => simp [big] at hi
    | n + 8 => simp [big] at hi
    | 2 =>
      refine ⟨by norm_num [rho], key (F := fun y => u y ^ 2 / (u y + y) ^ 2) ?_ ?_ fun y hy => ?_⟩
      · exact .div (by fun_prop) (by fun_prop) (by norm_num [u_zero])
      · norm_num [u_zero, rho]
      · have h := u_pos y
        simp only [d, i1WB2SGt, g_eq]
        have e := u_sq hy
        generalize u y = t at *
        have : 0 < t - 2 := by nlinarith
        subst e
        field_simp
        ring
    | 4 =>
      refine ⟨by norm_num [rho], key (F := fun y => u y ^ 2 / ((u y + y) * (2 * u y + y)))
        ?_ ?_ fun y hy => ?_⟩
      · exact .div (by fun_prop) (by fun_prop) (by norm_num [u_zero])
      · norm_num [u_zero, rho]
      · have h := u_pos y
        simp only [d, i1WB2SGt, g_eq]
        have e := u_sq hy
        generalize u y = t at *
        have : 0 < t - 2 := by nlinarith
        subst e
        field_simp
        ring
    | 6 =>
      refine ⟨by norm_num [rho], key (F := fun y => u y ^ 2 / (2 * u y ^ 2 + 2 * u y * y + y ^ 2))
        ?_ ?_ fun y hy => ?_⟩
      · exact .div (by fun_prop) (by fun_prop) (by norm_num [u_zero])
      · norm_num [u_zero, rho]
      · have h := u_pos y
        simp only [d, i1WB2SGt, g_eq]
        have e := u_sq hy
        generalize u y = t at *
        have : 0 < t - 2 := by nlinarith
        subst e
        field_simp
        ring
    | 7 =>
      refine ⟨by norm_num [rho], key (F := fun y => (u y + y) * u y ^ 2 /
        ((u y ^ 2 + u y * y + y ^ 2) * (2 * u y + y))) ?_ ?_ fun y hy => ?_⟩
      · exact .div (by fun_prop) (by fun_prop) (by norm_num [u_zero])
      · norm_num [u_zero, rho]
      · have h := u_pos y
        simp only [d, i1WB2SGt, g_eq]
        have e := u_sq hy
        generalize u y = t at *
        have : 0 < t - 2 := by nlinarith
        subst e
        field_simp
        ring
  large i hi := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : 0 < y := hy
    have hg := i1BG_pos hy
    refine div_le_div_of_nonneg_right ?_ hy.le
    generalize i1BG y = g at *
    match i with
    | 0 | 2 | 4 | 6 | 7 => simp [big] at hi
    | 1 => norm_num [i1WB2SGt]
    | 3 | 5 | n + 8 =>
      simp only [i1WB2SGt]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg g]

/-- The limit of a table on the ray, at `log w = -Y`. -/
noncomputable def table (T : List I1TabTerm) (v Y : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
    RayLetters.lim big rho v (-1 * Y) c.2.2.2.1 *
      (mwordAsym (c.2.2.2.2.map i1WB2GGt)).eval (1 * Y + log 2)).sum

theorem table_ray {v : ℝ} (hv : 0 < v) (T : List I1TabTerm) :
    S2Eq (fun Y => i1BGtRow T (exp (-1 * Y) * v) (exp (-Y))) (table T v) := by
  refine letters.table (-1) hv (S := fun Y => i1WB2SGt (i1BG (exp (-Y)))) (fun Y i => ?_)
    (fun w => s2Eq_word_top one_pos (fun Y => i1BG_pos (exp_pos _)) i1BG_log_zero
      (List.forall_mem_map.2 fun i _ => (i1WB2GGt_nonneg i).elim (fun h => h.ge) le_of_lt)) T
  rw [d, neg_one_mul]
  field_simp

end I1BGtOrigin

open I1BGtOrigin in
/-- The limit of the density on the ray `s = v w` at the origin, at `log w = -Y`. -/
noncomputable def i1BGtRay (v Y : ℝ) : ℝ :=
  (table i1WB2Gt1 v Y + v / (v + 1) * table i1WB2Gt2 v Y + v / (v + 1) * table i1WB2Gt3 v Y +
    v ^ 2 / (v + 1) * table i1BA v Y + 12 * (8 * v - 1) / (v + 1) * table i1WB2Gt6 v Y) / 4

open I1BGtOrigin in
/-- **The density on a ray at the origin.** -/
theorem i1BGt_ray {v : ℝ} (hv : 0 < v) :
    S2Eq (fun Y => i1BGt (exp (-1 * Y) * v) (exp (-Y))) (i1BGtRay v) := by
  have hu := u_diff
  have h0 : v + 1 ≠ 0 := by positivity
  have p1 : S2Eq (fun Y => u (exp (-Y)) ^ 2 / (u (exp (-Y)) + exp (-Y)) ^ 2) fun _ => 1 :=
    h6_eq_of_diff (G := fun y => u y ^ 2 / (u y + y) ^ 2)
      (.div (by fun_prop) (by fun_prop) (by norm_num [u_zero])) (by norm_num [u_zero]) fun _ => rfl
  have p2 : S2Eq (fun Y => v / (v + 1 + v * exp (-Y))) fun _ => v / (v + 1) :=
    h6_eq_of_diff (G := fun y => v / (v + 1 + v * y))
      (.div (by fun_prop) (by fun_prop) (by simpa using h0)) (by simp) fun _ => rfl
  have p3 : S2Eq (fun Y => (1 + v * exp (-Y))⁻¹) fun _ => 1 :=
    h6_eq_of_diff (G := fun y => (1 + v * y)⁻¹) (.inv (by fun_prop) (by simp)) (by simp)
      fun _ => rfl
  have p6 : S2Eq (fun Y => (96 * u (exp (-Y)) ^ 4 * v - 13 * u (exp (-Y)) ^ 4 * v ^ 2 * exp (-Y) -
      (24 * u (exp (-Y)) ^ 3 + 8 * u (exp (-Y)) ^ 2 * exp (-Y) - 4 * u (exp (-Y)) * exp (-Y) ^ 2 -
        exp (-Y) ^ 3) * (1 + v * exp (-Y)) ^ 2) /
          (u (exp (-Y)) ^ 2 * (u (exp (-Y)) + exp (-Y)) ^ 2 * (1 + v * exp (-Y)) *
            (v + 1 + v * exp (-Y)))) fun _ => 12 * (8 * v - 1) / (v + 1) := by
    refine h6_eq_of_diff (G := fun y => (96 * u y ^ 4 * v - 13 * u y ^ 4 * v ^ 2 * y -
      (24 * u y ^ 3 + 8 * u y ^ 2 * y - 4 * u y * y ^ 2 - y ^ 3) * (1 + v * y) ^ 2) /
        (u y ^ 2 * (u y + y) ^ 2 * (1 + v * y) * (v + 1 + v * y))) ?_ ?_ fun _ => rfl
    · exact .div (by fun_prop) (by fun_prop) (by simpa [u_zero] using h0)
    · simp only [u_zero, mul_zero, add_zero, sub_zero]
      field_simp
      ring
  have t := table_ray hv
  refine ((((((p1.mul (t i1WB2Gt1)).add (p2.mul (t i1WB2Gt2))).add (((p1.mul p3).mul p2).mul
    (t i1WB2Gt3))).add ((((S2Eq.const v).mul p3).mul p2).mul (t i1BA))).add (p6.mul
      (t i1WB2Gt6))).mul (S2Eq.const (1 / 4))).congr (fun Y _ => ?_) fun Y => ?_
  · have hy := exp_pos (-Y)
    have h := u_pos (exp (-Y))
    simp only [i1BGt, i1BGtN, g_eq, neg_one_mul]
    generalize i1BGtRow i1WB2Gt1 _ _ = c1
    generalize i1BGtRow i1WB2Gt2 _ _ = c2
    generalize i1BGtRow i1WB2Gt3 _ _ = c3
    generalize i1BGtRow i1BA _ _ = c4
    generalize i1BGtRow i1WB2Gt6 _ _ = c6
    generalize u (exp (-Y)) = t at *
    generalize exp (-Y) = y at *
    have a1 : y * v + (1 + y * v) * y = y * (v + 1 + v * y) := by ring
    rw [a1]
    have a2 : 0 < v + 1 + v * y := by positivity
    have q1 : (t / y) ^ 2 / (t / y + 1) ^ 2 = t ^ 2 / (t + y) ^ 2 := by field_simp
    have q2 : y * v / (y * (v + 1 + v * y)) = v / (v + 1 + v * y) := by field_simp
    have q3 : (t / y) ^ 2 * (y * v) / ((t / y + 1) ^ 2 * (y * v + 1) * (y * (v + 1 + v * y))) =
        t ^ 2 / (t + y) ^ 2 * (1 + v * y)⁻¹ * (v / (v + 1 + v * y)) := by
      rw [show y * v + 1 = 1 + v * y by ring]; field_simp
    have q4 : y * v / (y * (1 + y * v)) = v * (1 + v * y)⁻¹ := by
      rw [show 1 + y * v = 1 + v * y by ring]; field_simp
    have q6 : (96 * (t / y) ^ 4 * (y * v) - 13 * (t / y) ^ 4 * (y * v) ^ 2 -
        (24 * (t / y) ^ 3 + 8 * (t / y) ^ 2 - 4 * (t / y) - 1) * (y * v + 1) ^ 2) /
        ((t / y) ^ 2 * (t / y + 1) ^ 2 * (y * v + 1) * (y * (v + 1 + v * y))) =
        (96 * t ^ 4 * v - 13 * t ^ 4 * v ^ 2 * y -
          (24 * t ^ 3 + 8 * t ^ 2 * y - 4 * t * y ^ 2 - y ^ 3) * (1 + v * y) ^ 2) /
            (t ^ 2 * (t + y) ^ 2 * (1 + v * y) * (v + 1 + v * y)) := by
      rw [show y * v + 1 = 1 + v * y by ring]
      have a3 : 0 < 1 + v * y := by positivity
      generalize hA : 1 + v * y = A at *
      generalize v + 1 + v * y = B at *
      field_simp
    rw [q1, q2, q3, q4, q6]
    ring
  · rw [i1BGtRay]
    ring

/-- `I1BGtLimH` is the identity between the limit on the ray and the profiles. -/
theorem i1BGtLimH_of_eq (h : ∀ v, 0 < v → ∀ Y, i1BGtRay v Y =
    (cutPoly 2 fun k => i1CorrHGt k v).eval (-Y)) : I1BGtLimH := by
  intro v hv
  have h1 : Tendsto (fun w : ℝ => -log w) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  refine ((i1BGt_ray hv).tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw : 0 < w := hw
  simp only [Function.comp_apply, h v hv, neg_neg, neg_one_mul, exp_log hw, mul_comm w v]

end QED.ThreeLoopE

end
