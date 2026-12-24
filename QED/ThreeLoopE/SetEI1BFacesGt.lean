/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BDensGt
public import QED.ThreeLoopE.SetEI1BInfVal
import Mathlib.Tactic.FieldSimp

/-!
# Side B, chart `gt`: the density is in the class at both ends of `w`

`i1BGt_w_zero` and `i1BGt_w_top` are the first two fields of `CutGt` for the density `i1BGt`,
without hypotheses. Since `1 + w = (1 + g) ^ 2 / g ^ 2`, all prefactors are polynomials in
`1 / (1 + w)`, `s / (s + 1)`, `s / (s + w / (1 + w))` (`i1BGt_normal`), except the one of the row
pair `i1BA`, which `i1BA_mem_class` treats for `w → 0`.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- The prefactors of the density in the kernels `κ = 1 / (1 + w)`, `σ = s / (s + 1)` and
`β = s / (s + w / (1 + w))`. -/
theorem i1BGt_normal {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    i1BGt s w = ((1 + w)⁻¹ * i1BGtRow i1WB2Gt1 s w +
      (1 + w)⁻¹ * (s * (s + i1WB2SGt (i1BG w) 2)⁻¹) * i1BGtRow i1WB2Gt2 s w +
      (1 + w)⁻¹ * (1 + w)⁻¹ * (s * (s + i1WB2SGt (i1BG w) 2)⁻¹) * (1 - s * (s + 1)⁻¹) *
        i1BGtRow i1WB2Gt3 s w +
      (1 + w)⁻¹ * (s * (s + i1WB2SGt (i1BG w) 2)⁻¹) *
        (w⁻¹ * (s * (s + 1)⁻¹) * i1BGtRow i1BA s w) +
      ((1 + w)⁻¹ * (1 + w)⁻¹ * (s * (s + i1WB2SGt (i1BG w) 2)⁻¹) *
          (96 - s * (s + 1)⁻¹ * 109) -
        ((1 + w)⁻¹ * 13 - 1) * (1 - (1 + w)⁻¹ * (s * (s + i1WB2SGt (i1BG w) 2)⁻¹))) *
        i1BGtRow i1WB2Gt6 s w) * (1 / 4) := by
  have hg := i1BG_pos hw
  have e := i1BG_eq hw
  rw [i1BGt, i1BGtN]
  generalize i1BGtRow i1WB2Gt1 s w = c1
  generalize i1BGtRow i1WB2Gt2 s w = c2
  generalize i1BGtRow i1WB2Gt3 s w = c3
  generalize i1BGtRow i1BA s w = c4
  generalize i1BGtRow i1WB2Gt6 s w = c6
  generalize i1BG w = g at *
  have h1 : i1WB2SGt g 2 = w / (1 + w) := by
    subst e; simp only [i1WB2SGt]; field_simp; ring
  have h2 : g ^ 2 / (g + 1) ^ 2 = 1 / (1 + w) := by subst e; field_simp; ring
  have h3 : g ^ 2 * s / ((g + 1) ^ 2 * (s + 1) * (s + (1 + s) * w)) =
      g ^ 2 / (g + 1) ^ 2 * (s / ((s + 1) * (s + (1 + s) * w))) := by field_simp
  have h4 : (96 * g ^ 4 * s - 13 * g ^ 4 * s ^ 2 -
      (24 * g ^ 3 + 8 * g ^ 2 - 4 * g - 1) * (s + 1) ^ 2) /
      (g ^ 2 * (g + 1) ^ 2 * (s + 1) * (s + (1 + s) * w)) =
      (g ^ 2 / (g + 1) ^ 2 * (96 * s - 13 * s ^ 2) -
        (24 * g ^ 3 + 8 * g ^ 2 - 4 * g - 1) / (g ^ 2 * (g + 1) ^ 2) * (s + 1) ^ 2) /
      ((s + 1) * (s + (1 + s) * w)) := by
    have : 0 < s + (1 + s) * w := by positivity
    field_simp
  have h5 : (24 * g ^ 3 + 8 * g ^ 2 - 4 * g - 1) / (g ^ 2 * (g + 1) ^ 2) =
      w * (13 / (1 + w) - 1) := by subst e; field_simp; ring
  rw [h3, h4, h5, h1, h2]
  have h6 : s + w / (1 + w) = (s + (1 + s) * w) / (1 + w) := by field_simp; ring
  rw [h6]
  have h7 : 0 < s + (1 + s) * w := by positivity
  field_simp
  ring

/-- `CutGt.w_zero` for the chart `gt`. -/
theorem i1BGt_w_zero : WexpMem {0, 1} fun X Y => i1BGt (exp X) (exp (-Y)) := by
  have z : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have k1 := wexpLetter_one.kernel z
  have k2 : WexpMem {0, 1} fun X Y =>
      exp X * (exp X + i1WB2SGt (i1BG (exp (-Y))) 2)⁻¹ := by
    rcases i1B_letters_zero 2 with h | ⟨m, hm, h⟩
    · exact absurd (h 0 le_rfl) (by
        have := i1BG_pos (exp_pos (-0)); simp only [i1WB2SGt]; positivity)
    · exact h.kernel hm
  have one := WexpMem.const z 1
  have kw : WexpMem {0, 1} fun _ Y => exp Y * (exp Y + 1)⁻¹ := by
    simpa using WexpMem.right_var z (wexpE_kernel one_pos) (.inl rfl)
  have l1 : i1BLetters 9 i1WB2Gt1 := by decide +kernel
  have l2 : i1BLetters 9 i1WB2Gt2 := by decide +kernel
  have l3 : i1BLetters 9 i1WB2Gt3 := by decide +kernel
  have l6 : i1BLetters 9 i1WB2Gt6 := by decide +kernel
  refine ((((((kw.mul (i1BTab_zero l1)).add ((kw.mul k2).mul (i1BTab_zero l2))).add
    ((((kw.mul kw).mul k2).mul (one.sub k1)).mul (i1BTab_zero l3))).add
    ((kw.mul k2).mul i1BA_mem_class)).add
    ((((kw.mul kw).mul k2).mul ((WexpMem.const z 96).sub (k1.mul_const 109))).sub
      (((kw.mul_const 13).sub one).mul (one.sub (kw.mul k2))) |>.mul
      (i1BTab_zero l6))).mul_const (1 / 4)).congr fun X Y _ => ?_
  rw [i1BGt_normal (exp_pos X) (exp_pos (-Y))]
  have e : (1 + exp (-Y))⁻¹ = exp Y * (exp Y + 1)⁻¹ := by
    rw [exp_neg]; field_simp
  rw [e, ← exp_neg (-Y), neg_neg]
  simp only [i1BRho, i1BGtRow]
  ring

/-- `CutGt.w_top` for the chart `gt`. -/
theorem i1BGt_w_top : WexpMem {0} fun X Y => i1BGt (exp X) (exp Y) := by
  have z : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
  have k1 := wexpLetter_one.kernel z
  have k2 : WexpMem {0} fun X Y => exp X * (exp X + i1WB2SGt (i1BG (exp Y)) 2)⁻¹ := by
    rcases i1B_letters_top 2 with h | ⟨m, hm, h⟩
    · exact absurd (h 0 le_rfl) (by
        have := i1BG_pos (exp_pos 0); simp only [i1WB2SGt]; positivity)
    · exact h.kernel hm
  have one := WexpMem.const z 1
  have ky : WexpMem {0} fun _ Y => exp Y * (exp Y + 1)⁻¹ := by
    simpa using WexpMem.right_var z (wexpE_kernel one_pos) (.inl rfl)
  have kw := one.sub ky
  have ke : WexpMem {0} fun _ Y => exp (-Y) := by
    refine .small (a := -1) (by norm_num) (.of_poly ?_)
    simpa using WexpPoly.mono (a := -1) 0 (fun Y => exp (-Y)) (by fun_prop) 1 fun Y _ => by simp
  have l1 : i1BLetters 9 i1WB2Gt1 := by decide +kernel
  have l2 : i1BLetters 9 i1WB2Gt2 := by decide +kernel
  have l3 : i1BLetters 9 i1WB2Gt3 := by decide +kernel
  have l6 : i1BLetters 9 i1WB2Gt6 := by decide +kernel
  refine ((((((kw.mul (i1BTab_top l1)).add ((kw.mul k2).mul (i1BTab_top l2))).add
    ((((kw.mul kw).mul k2).mul (one.sub k1)).mul (i1BTab_top l3))).add
    ((kw.mul k2).mul ((ke.mul k1).mul (i1BTab_top i1BA_letters)))).add
    ((((kw.mul kw).mul k2).mul ((WexpMem.const z 96).sub (k1.mul_const 109))).sub
      (((kw.mul_const 13).sub one).mul (one.sub (kw.mul k2))) |>.mul
      (i1BTab_top l6))).mul_const (1 / 4)).congr fun X Y _ => ?_
  rw [i1BGt_normal (exp_pos X) (exp_pos Y)]
  have e : (1 + exp Y)⁻¹ = 1 - exp Y * (exp Y + 1)⁻¹ := by
    have := exp_pos Y
    field_simp
    ring
  rw [e, ← exp_neg]
  simp only [i1BGtRow]
  ring

end QED.ThreeLoopE

end
