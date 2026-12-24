/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BChartLt
public import QED.ThreeLoopE.SetEI1BRho

/-!
# Side B, chart `lt`: the row pair with a pole at `w = 0`

`i1BLtA` is row 4 plus row 5. `s / (w (1 + s))` times this table is in the class: the recursion is
the one of the chart `gt` with the outermost letters `0`, `w` and `1 + w`.

* `i1BLtA_mem`: the result, **under the hypothesis** that the four tables `i1BLtA`, `i1BLtE0`,
  `i1BLtE1`, `i1BLtE00` tend to `0` for `s → ∞` (`I1BLtVanish`), which is not proved in this file.
* `i1BLt_mem`: under the same hypothesis the density is in the class.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- The table tends to `0` for `s → ∞`, for every `g > 0`. -/
def I1BLtVanish (T : List I1TabTerm) : Prop := ∀ g, 0 < g →
  Tendsto (fun s => i1TabSum (i1WB2SLt g) i1WB2GLt T s g) atTop (𝓝 0)

/-- `s / (w (1 + s))` times a table, in the variables of the class. -/
noncomputable def i1BLtRho (T : List I1TabTerm) (X Y : ℝ) : ℝ :=
  exp Y * (exp X * (exp X + 1)⁻¹) * i1BLtT T (exp X) (exp (-Y))

/-- The terms with outermost letter `0` or `w`, this letter removed. -/
def i1BLtE (T : List I1TabTerm) : List I1TabTerm := i1BStrip 0 T ++ i1BStrip 1 T

theorem i1BLtRho_zero {T : List I1TabTerm}
    (h : ∀ S G s g, i1TabSum S G T s g = 0) : WexpMem {0, 1} (i1BLtRho T) :=
  (WexpMem.const (by simp) 0).congr fun X Y _ => by simp [i1BLtRho, i1BLtT, h]

theorem i1BLt_letter_one (Y : ℝ) : i1WB2SLt (i1BG (exp (-Y))) 1 = exp (-Y) :=
  i1BG_eq (exp_pos (-Y))

theorem i1BLt_letter_two (Y : ℝ) : i1WB2SLt (i1BG (exp (-Y))) 2 = 1 + exp (-Y) := by
  have h := i1BG_pos (exp_pos (-Y))
  have e := i1BG_eq (exp_pos (-Y))
  rw [div_eq_iff (by positivity)] at e
  rw [i1WB2SLt, div_eq_iff (by positivity)]
  linear_combination e

/-- `s / (s + w)`. -/
theorem i1BLt_kernel_one : WexpMem {0, 1} fun X Y => exp X * (exp X + exp (-Y))⁻¹ := by
  rcases i1BLt_letters_zero 1 with h | ⟨m, hm, h⟩
  · exact absurd (h 0 le_rfl) (by rw [i1BLt_letter_one]; positivity)
  · simpa only [i1BLt_letter_one] using h.kernel hm

/-- `s / (s + 1 + w)`. -/
theorem i1BLt_kernel_two : WexpMem {0, 1} fun X Y => exp X * (exp X + (1 + exp (-Y)))⁻¹ := by
  rcases i1BLt_letters_zero 2 with h | ⟨m, hm, h⟩
  · exact absurd (h 0 le_rfl) (by rw [i1BLt_letter_two]; positivity)
  · simpa only [i1BLt_letter_two] using h.kernel hm

/-- **The recursion step.** The outermost letters are `0`, `w` and `1 + w`. -/
theorem i1BLtRho_mem {T : List I1TabTerm} (hT : i1BLetters 9 T)
    (h3 : ∀ l ∈ Finset.Ico 3 9, ∀ S G s g, i1TabSum S G (i1BStrip l T) s g = 0)
    (h0 : WexpMem {0, 1} (i1BLtRho (i1BLtE T))) (h1 : WexpMem {0, 1} (i1BLtRho (i1BStrip 2 T)))
    (hv : I1BLtVanish T) : WexpMem {0, 1} (i1BLtRho T) := by
  have z : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have k1 := wexpLetter_one.kernel z
  refine WexpMem.of_decay z (F := fun X Y => i1BLtRho (i1BLtE T) X Y +
    exp X * (exp X + (1 + exp (-Y)))⁻¹ * i1BLtRho (i1BStrip 2 T) X Y -
    (exp X * (exp X + exp (-Y))⁻¹) * ((1 - exp X * (exp X + 1)⁻¹) *
      i1BLtT (i1BStrip 1 T) (exp X) (exp (-Y))))
    ((h0.add (i1BLt_kernel_two.mul h1)).sub (i1BLt_kernel_one.mul
      (((WexpMem.const z 1).sub k1).mul (i1BLtT_zero hT.strip)))) (fun Y hY X => ?_) fun Y hY => ?_
  · have hg := i1BG_pos (exp_pos (-Y))
    refine ((i1TabSum_hasDerivAt (fun a _ => i1WB2SLt_nonneg hg a) hT (exp_pos X)).comp X
      (hasDerivAt_exp X)).congr_deriv ?_
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 3 by norm_num)
      (show 3 ≤ 9 by norm_num), Finset.sum_eq_zero (s := Finset.Ico 3 9) fun l hl => by
        rw [h3 l hl, mul_zero]]
    have h00 : i1WB2SLt (i1BG (exp (-Y))) 0 = 0 := rfl
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, i1BLtE,
      i1BLtRho, i1BLtT, i1TabSum_append, i1BLt_letter_one, i1BLt_letter_two, h00, Nat.sub_zero,
      zero_add, add_zero]
    generalize i1TabSum (i1WB2SLt (i1BG (exp (-Y)))) i1WB2GLt (i1BStrip 0 T) (exp X) _ = a
    generalize i1TabSum (i1WB2SLt (i1BG (exp (-Y)))) i1WB2GLt (i1BStrip 1 T) (exp X) _ = b
    generalize i1TabSum (i1WB2SLt (i1BG (exp (-Y)))) i1WB2GLt (i1BStrip 2 T) (exp X) _ = c
    rw [exp_neg, exp_neg]
    have hX := exp_pos X
    have hY := exp_pos Y
    generalize exp X = x at *
    generalize exp Y = y at *
    field_simp
    ring
  · exact (hv _ (i1BG_pos (exp_pos _))).comp tendsto_exp_atTop

/-! ### The row pair -/

/-- The tables derived from `i1BLtA`. -/
def i1BLtE0 : List I1TabTerm := i1BLtE i1BLtA
@[inherit_doc i1BLtE0] def i1BLtE1 : List I1TabTerm := i1BStrip 2 i1BLtA
@[inherit_doc i1BLtE0] def i1BLtE00 : List I1TabTerm := i1BLtE i1BLtE0

theorem i1BLtA_letters : i1BLetters 9 i1BLtA := by decide +kernel

theorem i1BLtA_strip : ∀ l ∈ Finset.Ico 3 9, i1BZero 48 (i1BStrip l i1BLtA) = true := by
  decide +kernel

theorem i1BLtE0_strip : ∀ l ∈ Finset.Ico 2 9, i1BZero 48 (i1BStrip l i1BLtE0) = true := by
  decide +kernel

theorem i1BLtE1_strip : i1BZero 48 (i1BLtE i1BLtE1) = true ∧
    ∀ l ∈ Finset.Ico 2 9, i1BZero 48 (i1BStrip l i1BLtE1) = true := by
  decide +kernel

theorem i1BLtE00_strip : i1BZero 48 (i1BLtE i1BLtE00) = true ∧
    ∀ l ∈ Finset.Ico 2 9, i1BZero 48 (i1BStrip l i1BLtE00) = true := by
  decide +kernel

/-- **`s / (w (1 + s))` times the row pair is in the class**, if the four tables tend to `0` for
`s → ∞`. -/
theorem i1BLtA_mem (hA : I1BLtVanish i1BLtA) (h0 : I1BLtVanish i1BLtE0)
    (h1 : I1BLtVanish i1BLtE1) (h00 : I1BLtVanish i1BLtE00) :
    WexpMem {0, 1} (i1BLtRho i1BLtA) := by
  have lE {T : List I1TabTerm} (h : i1BLetters 9 T) : i1BLetters 9 (i1BLtE T) :=
    h.strip.append h.strip
  have mem {l : ℕ} (hl : l ∈ Finset.Ico 3 9) : l ∈ Finset.Ico 2 9 := by
    simp only [Finset.mem_Ico] at hl ⊢; omega
  have m2 : 2 ∈ Finset.Ico 2 9 := by simp
  have r00 : WexpMem {0, 1} (i1BLtRho i1BLtE00) := i1BLtRho_mem (lE (lE i1BLtA_letters))
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE00_strip.2 l (mem hl)))
    (i1BLtRho_zero fun _ _ _ _ => i1BZero_sound i1BLtE00_strip.1)
    (i1BLtRho_zero fun _ _ _ _ => i1BZero_sound (i1BLtE00_strip.2 2 m2)) h00
  have r0 : WexpMem {0, 1} (i1BLtRho i1BLtE0) := i1BLtRho_mem (lE i1BLtA_letters)
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE0_strip l (mem hl))) r00
    (i1BLtRho_zero fun _ _ _ _ => i1BZero_sound (i1BLtE0_strip 2 m2)) h0
  have r1 : WexpMem {0, 1} (i1BLtRho i1BLtE1) := i1BLtRho_mem i1BLtA_letters.strip
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE1_strip.2 l (mem hl)))
    (i1BLtRho_zero fun _ _ _ _ => i1BZero_sound i1BLtE1_strip.1)
    (i1BLtRho_zero fun _ _ _ _ => i1BZero_sound (i1BLtE1_strip.2 2 m2)) h1
  exact i1BLtRho_mem i1BLtA_letters (fun l hl _ _ _ _ => i1BZero_sound (i1BLtA_strip l hl)) r0 r1 hA

/-- The density for `w = exp (-Y)` is in the class, if the row pair is. -/
theorem i1BLt_mem (hA : WexpMem {0, 1} (i1BLtRho i1BLtA)) :
    WexpMem {0, 1} fun X Y => i1BLt (exp X) (exp (-Y)) := by
  have z : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have k1 := i1BLt_kernel_one
  have k2 := i1BLt_kernel_two
  have one := WexpMem.const z 1
  have kw : WexpMem {0, 1} fun _ Y => exp Y * (exp Y + 1)⁻¹ := by
    simpa using WexpMem.right_var z (wexpE_kernel one_pos) (.inl rfl)
  have l1 : i1BLetters 9 i1WB2Lt1 := by decide +kernel
  have l2 : i1BLetters 9 i1WB2Lt2 := by decide +kernel
  have l3 : i1BLetters 9 i1WB2Lt3 := by decide +kernel
  have l5 : i1BLetters 9 i1WB2Lt5 := by decide +kernel
  have kk := kw.mul (one.sub k2)
  refine (((((k1.mul (i1BLtT_zero l1)).add ((one.sub (k1.mul_const 2)).mul (i1BLtT_zero l2))).add
    ((k1.mul kk).mul (i1BLtT_zero l3))).add ((k1.mul (k2.add kk)).mul hA)).sub
    ((kw.mul (k1.mul k2)).mul (i1BLtT_zero l5))).mul_const (1 / 12) |>.congr fun X Y _ => ?_
  rw [i1BLt, i1BLtRho, exp_neg]
  have hX := exp_pos X
  have hY := exp_pos Y
  generalize i1BLtT i1WB2Lt1 _ _ = c1
  generalize i1BLtT i1WB2Lt2 _ _ = c2
  generalize i1BLtT i1WB2Lt3 _ _ = c3
  generalize i1BLtT i1BLtA _ _ = c4
  generalize i1BLtT i1WB2Lt5 _ _ = c5
  generalize exp X = x at *
  generalize exp Y = y at *
  field_simp
  ring

end QED.ThreeLoopE

end
