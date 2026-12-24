/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BDensGt
public import QED.ThreeLoopE.SetEI1BRay
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Side B, chart `gt`: the limit `w → ∞` at fixed `s`

With `w = exp (2 Y)` the chart parameter `g` is `i1BGtPhiG (exp (-Y))`, and `i1BGtPhiG` is smooth at `0`.
Every nonzero letter tends to `1`, and of the prefactors only the one of row 6 has a nonzero limit.

* `i1BGt_top`: the expansion of the density in `Y`, by the table of row 6 with the limit letters.
* `I1BGtPhiId`: the identity between this table and the profile `i1CorrPhiGt`, as a proposition.
* `i1BGt_limPhi_of`: `I1BGtLimPhi` **under the hypothesis** `I1BGtPhiId`, which is not proved here.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-! ### The chart parameter -/

/-- The chart parameter `g` as a function of `y = w ^ (-1/2)`. -/
noncomputable def i1BGtPhiG (y : ℝ) : ℝ := y * (y + √(1 + y ^ 2))

theorem i1BGtG_zero : i1BGtPhiG 0 = 0 := by simp [i1BGtPhiG]

theorem i1BGtG_pos {y : ℝ} (hy : 0 < y) : 0 < i1BGtPhiG y := by unfold i1BGtPhiG; positivity

theorem i1BGtG_diff : DifferentiableAt ℝ i1BGtPhiG 0 := by
  unfold i1BGtPhiG
  have : DifferentiableAt ℝ (fun y : ℝ => √(1 + y ^ 2)) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by norm_num)
  fun_prop

theorem i1BG_exp_two (Y : ℝ) : i1BG (exp (2 * Y)) = i1BGtPhiG (exp (-Y)) := by
  rw [i1BG_exp, i1BGtPhiG, show 1 / 2 * (2 * Y) = Y by ring]

/-- `log g = -Y`, up to an exponentially small error. -/
theorem i1BGtG_log : ReparNear (fun Y => log (i1BGtPhiG (exp (-Y)))) (.C (-1) * .X + .C 0) := by
  obtain ⟨ε, C, hε, hC, h⟩ := i1BG_log_top
  refine ⟨2 * ε, C, by positivity, hC, fun Y hY => ?_⟩
  have := h (2 * Y) (by linarith)
  simp only [i1BG_exp_two, eval_add, eval_mul, eval_C, eval_X] at this ⊢
  rwa [show -1 * Y + 0 = -(1 / 2) * (2 * Y) + 0 by ring,
    show 2 * ε * Y = ε * (2 * Y) by ring]

/-- A function of `g` that is differentiable at `0`. -/
theorem i1BGt_top_fun {φ : ℝ → ℝ} {c : ℝ} (h : DifferentiableAt ℝ φ 0) (hc : φ 0 = c) :
    S2Eq (fun Y => φ (i1BG (exp (2 * Y)))) fun _ => c :=
  h6_eq_of_diff (G := fun y => φ (i1BGtPhiG y))
    (DifferentiableAt.comp (0 : ℝ) (by rwa [i1BGtG_zero]) i1BGtG_diff)
    (by simp only [i1BGtG_zero, hc]) fun Y => by rw [i1BG_exp_two]

/-! ### The letters -/

/-- The limits of the letters: `0` for the letter `0`, else `1`. -/
def i1BGtRho (i : ℕ) : ℝ := if i = 0 then 0 else 1

theorem i1WB2SGt_diff (i : ℕ) : DifferentiableAt ℝ (fun g => i1WB2SGt g i) 0 ∧
    i1WB2SGt 0 i = i1BGtRho i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
    refine ⟨?_, by simp [i1WB2SGt, i1BGtRho]⟩
    simp only [i1WB2SGt]
    first
      | exact differentiableAt_const _
      | exact DifferentiableAt.div (by fun_prop) (by fun_prop) (by norm_num)

theorem i1BGt_rayLetters :
    RayLetters (fun i y => i1WB2SGt (i1BGtPhiG y) i) (fun _ => false) i1BGtRho where
  zero _ := rfl
  rho_zero := rfl
  big_zero := rfl
  nonneg i _ hy := i1WB2SGt_nonneg (i1BGtG_pos hy) i
  small i hi _ := by
    obtain ⟨h1, h2⟩ := i1WB2SGt_diff i
    refine ⟨by simp [i1BGtRho, hi], ?_⟩
    have := h6_diff (G := fun y => i1WB2SGt (i1BGtPhiG y) i)
      (DifferentiableAt.comp (g := fun g => i1WB2SGt g i) (0 : ℝ) (by rwa [i1BGtG_zero])
        i1BGtG_diff)
    simpa only [i1BGtG_zero, h2] using this
  large _ h := absurd h (by simp)

/-! ### The tables -/

/-- The limit form of a table for `w = exp (2 Y)`. -/
noncomputable def i1BGtTop (T : List I1TabTerm) (s Y : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
    RayLetters.lim (fun _ => false) i1BGtRho s (0 * Y) c.2.2.2.1 *
      h6Pow (-1 * Y + 0) (c.2.2.2.2.map i1WB2GGt)).sum

theorem i1BGtT_top (T : List I1TabTerm) {s : ℝ} (hs : 0 < s) :
    S2Eq (fun Y => i1BGtRow T s (exp (2 * Y))) (i1BGtTop T s) := by
  have hG : ∀ v : List ℕ, ∀ r ∈ v.map i1WB2GGt, 0 ≤ r := fun v r hr => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
    exact (i1WB2GGt_nonneg b).elim (fun h => h.ge) le_of_lt
  have h := i1BGt_rayLetters.table 0 hs (S := fun Y i => i1WB2SGt (i1BGtPhiG (exp (-Y))) i)
    (G := i1WB2GGt) (γ := fun Y => i1BGtPhiG (exp (-Y)))
    (L := fun v Y => h6Pow (-1 * Y + 0) (v.map i1WB2GGt)) (fun Y i => by simp)
    (fun v => s2Eq_word_bot (by norm_num) (fun Y => i1BGtG_pos (exp_pos _)) i1BGtG_log (hG v)) T
  refine h.congr (fun Y _ => ?_) fun Y => rfl
  rw [i1BGtRow, i1BG_exp_two, zero_mul, exp_zero, one_mul]

/-- **The density for `w = exp (2 Y)`**, up to an exponentially small error. -/
theorem i1BGt_top {s : ℝ} (hs : 0 < s) :
    S2Eq (fun Y => i1BGt s (exp (2 * Y))) fun Y => i1BGtTop i1WB2Gt6 s Y / 4 := by
  have hq : s * (0 : ℝ) ^ 2 + (1 + s) * (2 * 0 + 1) ≠ 0 := by norm_num; positivity
  have hs1 : s + 1 ≠ 0 := by positivity
  have hs2 : 1 + s ≠ 0 := by positivity
  have p1 := i1BGt_top_fun (φ := fun g => g ^ 2 / (g + 1) ^ 2) (c := 0)
    (.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
  have p2 := i1BGt_top_fun (φ := fun g => s * g ^ 2 / (s * g ^ 2 + (1 + s) * (2 * g + 1))) (c := 0)
    (.div (by fun_prop) (by fun_prop) hq) (by simp)
  have p3 := i1BGt_top_fun (φ := fun g => g ^ 2 * s * g ^ 2 /
    ((g + 1) ^ 2 * (s + 1) * (s * g ^ 2 + (1 + s) * (2 * g + 1)))) (c := 0)
    (.div (by fun_prop) (by fun_prop) (mul_ne_zero (by simpa using hs1) hq)) (by simp)
  have p4 := i1BGt_top_fun (φ := fun g => s * g ^ 2 * (s * g ^ 2) /
    ((2 * g + 1) * (1 + s) * (s * g ^ 2 + (1 + s) * (2 * g + 1)))) (c := 0)
    (.div (by fun_prop) (by fun_prop) (mul_ne_zero (by simpa using hs2) hq)) (by simp)
  have p6 := i1BGt_top_fun (φ := fun g => i1BGtN s g /
    ((g + 1) ^ 2 * (s + 1) * (s * g ^ 2 + (1 + s) * (2 * g + 1)))) (c := 1)
    (.div (by unfold i1BGtN; fun_prop) (by fun_prop) (mul_ne_zero (by simpa using hs1) hq))
    (by simp only [i1BGtN]; field_simp; ring)
  refine (((((p1.mul (i1BGtT_top i1WB2Gt1 hs)).add (p2.mul (i1BGtT_top i1WB2Gt2 hs))).add
    (p3.mul (i1BGtT_top i1WB2Gt3 hs))).add (p4.mul (i1BGtT_top i1BA hs))).add
    (p6.mul (i1BGtT_top i1WB2Gt6 hs))).mul (S2Eq.const (1 / 4)) |>.congr (fun Y _ => ?_)
      fun Y => by ring
  have hw := exp_pos (2 * Y)
  have hg := i1BG_pos hw
  have e := i1BG_eq hw
  rw [i1BGt]
  generalize i1BGtRow i1WB2Gt1 _ _ = c1
  generalize i1BGtRow i1WB2Gt2 _ _ = c2
  generalize i1BGtRow i1WB2Gt3 _ _ = c3
  generalize i1BGtRow i1BA _ _ = c4
  generalize i1BGtRow i1WB2Gt6 _ _ = c6
  generalize i1BG (exp (2 * Y)) = g at *
  generalize i1BGtN s g = N
  rw [← e]
  have h1 : s + (1 + s) * ((2 * g + 1) / g ^ 2) =
      (s * g ^ 2 + (1 + s) * (2 * g + 1)) / g ^ 2 := by field_simp
  have h2 : 0 < s * g ^ 2 + (1 + s) * (2 * g + 1) := by positivity
  rw [h1]
  generalize s * g ^ 2 + (1 + s) * (2 * g + 1) = P at *
  field_simp

/-! ### The limit -/

/-- The identity between the limit form of row 6 and the profile at `w = ∞`. -/
def I1BGtPhiId : Prop := ∀ s, 0 < s → ∀ Y,
  i1BGtTop i1WB2Gt6 s Y / 4 = (cutPoly 2 fun k => i1CorrPhiGt k s).eval (2 * Y)

/-- **The limit `w → ∞`** of the density in the chart `gt`, from the identity of the tables. -/
theorem i1BGt_limPhi_of (h : I1BGtPhiId) : I1BGtLimPhi := by
  intro s hs
  have h1 := (i1BGt_top hs).tendsto.comp (tendsto_log_atTop.atTop_div_const two_pos)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  rw [Function.comp_apply, h s hs, show 2 * (log w / 2) = log w by ring, exp_log hw]

end QED.ThreeLoopE

end
