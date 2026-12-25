/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals

/-!
# The constant of the light-by-light term: the last primitive

`lastPrim` is a primitive of `lastInt` on `(0, 1)`. The special functions are treated as atoms:
one lemma for each of them, one lemma for each rational coefficient, and a linear comparison.
-/

public section

open QED.Polylog Set

namespace QED.TotalProof.Lbl

/-! ### The special functions -/

section Atoms
variable {q : ℝ}

/-- The nonvanishing facts used by `field_simp`. -/
theorem last_ne (h0 : 0 < q) (h1 : q < 1) :
    q ≠ 0 ∧ q - 1 ≠ 0 ∧ q + 1 ≠ 0 ∧ 1 - q ≠ 0 ∧ 1 + q ≠ 0 ∧ 1 - q ^ 2 ≠ 0 ∧ q ^ 2 - 1 ≠ 0 := by
  have : 0 < (1 - q) * (1 + q) := mul_pos (by linarith) (by linarith)
  exact ⟨h0.ne', by linarith, by linarith, by linarith, by linarith, by nlinarith, by nlinarith⟩

theorem hasDerivAt_oddOne (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt oddOne (1 / (1 - q ^ 2)) q := by
  obtain ⟨-, -, -, hm, hp, hs, -⟩ := last_ne h0 h1
  have a := ((hasDerivAt_id' q).const_add 1).log hp
  have b := ((hasDerivAt_id' q).const_sub 1).log hm
  refine ((a.sub b).div_const 2).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_oddTwo (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt oddTwo (oddOne q / q) q := by
  refine (((hasDerivAt_Li₂' ⟨h0, h1⟩).sub (hasDerivAt_Li₂_neg ⟨h0, h1⟩)).div_const 2).congr_deriv ?_
  unfold oddOne
  have := h0.ne'
  field_simp
  ring

theorem sq_mem_Ioo (h0 : 0 < q) (h1 : q < 1) : q ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, by nlinarith⟩

theorem hasDerivAt_Li₂_sq (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (fun q => Li₂ (q ^ 2)) (-2 * Real.log (1 - q ^ 2) / q) q := by
  refine (HasDerivAt.comp (h₂ := Li₂) (h := fun q : ℝ => q ^ 2) q
    (hasDerivAt_Li₂' (sq_mem_Ioo h0 h1)) (hasDerivAt_pow 2 q)).congr_deriv ?_
  have := h0.ne'
  field_simp
  norm_num
  ring

theorem hasDerivAt_Li₃_sq (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (fun q => Li₃ (q ^ 2)) (2 * Li₂ (q ^ 2) / q) q := by
  refine (HasDerivAt.comp (h₂ := Li₃) (h := fun q : ℝ => q ^ 2) q
    (hasDerivAt_Li₃' (sq_mem_Ioo h0 h1)) (hasDerivAt_pow 2 q)).congr_deriv ?_
  have := h0.ne'
  field_simp
  norm_num
  ring

theorem hasDerivAt_log_one_sub_sq (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (fun q => Real.log (1 - q ^ 2)) (-2 * q / (1 - q ^ 2)) q := by
  obtain ⟨-, -, -, -, -, hs, -⟩ := last_ne h0 h1
  refine (((hasDerivAt_pow 2 q).const_sub 1).log hs).congr_deriv ?_
  norm_num

/-! ### The rational coefficients -/

theorem hasDerivAt_even (a b c d e q : ℝ) :
    HasDerivAt (fun q : ℝ => a * q ^ 8 + b * q ^ 6 + c * q ^ 4 + d * q ^ 2 + e)
      (8 * a * q ^ 7 + 6 * b * q ^ 5 + 4 * c * q ^ 3 + 2 * d * q) q := by
  refine ((((((hasDerivAt_pow 8 q).const_mul a).add ((hasDerivAt_pow 6 q).const_mul b)).add
    ((hasDerivAt_pow 4 q).const_mul c)).add ((hasDerivAt_pow 2 q).const_mul d)).add_const
    e).congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_primOddTwo (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primOddTwo (q ^ 3 * angOddTwo q / 144) q := by
  obtain ⟨h, hm, hp, -, -, -, -⟩ := last_ne h0 h1
  have hd : HasDerivAt (fun q : ℝ => 36 * (q ^ 3 - q)) (36 * (3 * q ^ 2 - 1)) q := by
    simpa using ((hasDerivAt_pow 3 q).sub (hasDerivAt_id' q)).const_mul 36
  have e : primOddTwo = fun q : ℝ =>
      (0 * q ^ 8 + 0 * q ^ 6 + (-83) * q ^ 4 + 266 * q ^ 2 + (-83)) / (36 * (q ^ 3 - q)) := by
    funext q; unfold primOddTwo; congr 1 <;> ring
  have h3 : 36 * (q ^ 3 - q) ≠ 0 := by
    rw [show 36 * (q ^ 3 - q) = 36 * (q * (q - 1) * (q + 1)) by ring]; positivity
  rw [e]
  refine ((hasDerivAt_even _ _ _ _ _ q).div hd h3).congr_deriv ?_
  rw [show q ^ 3 - q = q * (q - 1) * (q + 1) by ring]
  unfold angOddTwo
  field_simp
  ring

theorem primLogOddOne_eq (q : ℝ) : primLogOddOne q = -primOddTwo q := by
  unfold primLogOddOne primOddTwo; ring

theorem hasDerivAt_primLogOddOne (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primLogOddOne (q ^ 3 * angLogOddOne q / 144) q := by
  have e : primLogOddOne = fun q => -primOddTwo q := funext primLogOddOne_eq
  rw [e]
  refine (hasDerivAt_primOddTwo h0 h1).neg.congr_deriv ?_
  unfold angLogOddOne angOddTwo
  ring

theorem hasDerivAt_primLi (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primLi (q ^ 3 * angLi q / 144 - 2 / q) q := by
  obtain ⟨h, hm, hp, -, -, -, -⟩ := last_ne h0 h1
  have e : primLi = fun q : ℝ =>
      (0 * q ^ 8 + 8 * q ^ 6 + (-33) * q ^ 4 + (-33) * q ^ 2 + 8) /
        (0 * q ^ 8 + 0 * q ^ 6 + 24 * q ^ 4 + (-24) * q ^ 2 + 0) := by
    funext q; unfold primLi; congr 1 <;> ring
  have h3 : 0 * q ^ 8 + 0 * q ^ 6 + 24 * q ^ 4 + (-24) * q ^ 2 + 0 =
    24 * (q ^ 2 * (q - 1) * (q + 1)) := by ring
  rw [e]
  refine ((hasDerivAt_even _ _ _ _ _ q).div (hasDerivAt_even _ _ _ _ _ q)
    (by rw [h3]; positivity)).congr_deriv ?_
  rw [h3]
  unfold angLi
  field_simp
  ring

theorem hasDerivAt_primLogLog (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primLogLog (q ^ 3 * angLogLog q / 144 - 2 / q) q := by
  obtain ⟨h, hm, hp, -, -, -, -⟩ := last_ne h0 h1
  have e : primLogLog = fun q : ℝ =>
      (0 * q ^ 8 + 12 * q ^ 6 + (-37) * q ^ 4 + (-37) * q ^ 2 + 12) /
        (0 * q ^ 8 + 0 * q ^ 6 + 36 * q ^ 4 + (-36) * q ^ 2 + 0) := by
    funext q; unfold primLogLog; congr 1 <;> ring
  have h3 : 0 * q ^ 8 + 0 * q ^ 6 + 36 * q ^ 4 + (-36) * q ^ 2 + 0 =
    36 * (q ^ 2 * (q - 1) * (q + 1)) := by ring
  rw [e]
  refine ((hasDerivAt_even _ _ _ _ _ q).div (hasDerivAt_even _ _ _ _ _ q)
    (by rw [h3]; positivity)).congr_deriv ?_
  rw [h3]
  unfold angLogLog
  field_simp
  ring

theorem hasDerivAt_primLog (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primLog (q ^ 3 * angLog q / 144 + 2 * primLi q / q - primLogLog q / q) q := by
  obtain ⟨h, hm, hp, -, -, -, -⟩ := last_ne h0 h1
  have e : primLog = fun q : ℝ =>
      (9 * q ^ 8 + 82 * q ^ 6 + (-782) * q ^ 4 + 82 * q ^ 2 + 9) / (432 * q ^ 4) := by
    funext q; unfold primLog; congr 1; ring
  rw [e]
  refine ((hasDerivAt_even _ _ _ _ _ q).div ((hasDerivAt_pow 4 q).const_mul 432)
    (by positivity)).congr_deriv ?_
  unfold angLog primLi primLogLog
  norm_num
  field_simp
  ring

theorem hasDerivAt_primLogOne (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primLogOne (q ^ 3 * angLogOne q / 144 - primLogOddOne q / (1 - q ^ 2) +
      2 * q * primLogLog q / (1 - q ^ 2)) q := by
  obtain ⟨h, hm, hp, -, -, -, -⟩ := last_ne h0 h1
  have e : primLogOne = fun q : ℝ =>
      (0 * q ^ 8 + (-9) * q ^ 6 + (-273) * q ^ 4 + 1136 * q ^ 2 + (-426)) /
        (0 * q ^ 8 + 0 * q ^ 6 + 0 * q ^ 4 + 216 * q ^ 2 + (-216)) := by
    funext q; unfold primLogOne; congr 1 <;> ring
  have h3 : 0 * q ^ 8 + 0 * q ^ 6 + 0 * q ^ 4 + 216 * q ^ 2 + (-216) =
    216 * ((q - 1) * (q + 1)) := by ring
  rw [e]
  refine ((hasDerivAt_even _ _ _ _ _ q).div (hasDerivAt_even _ _ _ _ _ q)
    (by rw [h3]; positivity)).congr_deriv ?_
  rw [h3, show 1 - q ^ 2 = -((q - 1) * (q + 1)) by ring]
  unfold angLogOne primLogOddOne primLogLog
  field_simp
  ring

theorem hasDerivAt_primOne (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt primOne (q ^ 3 * angOne q / 144 + 2 * q * primLog q / (1 - q ^ 2) -
      primLogOne q / q) q := by
  obtain ⟨h, hm, hp, -, -, -, -⟩ := last_ne h0 h1
  have e : primOne = fun q : ℝ =>
      (0 * q ^ 8 + (-55) * q ^ 6 + 2548 * q ^ 4 + (-4593) * q ^ 2 + 54) / (2592 * q ^ 2) := by
    funext q; unfold primOne; congr 1; ring
  rw [e]
  refine ((hasDerivAt_even _ _ _ _ _ q).div ((hasDerivAt_pow 2 q).const_mul 2592)
    (by positivity)).congr_deriv ?_
  rw [show 1 - q ^ 2 = -((q - 1) * (q + 1)) by ring]
  unfold angOne primLog primLogOne
  norm_num
  field_simp
  ring

/-! ### The comparison -/

/-- `lastInt` without `π`. -/
theorem lastInt_eq (q : ℝ) : lastInt q = q ^ 3 * (angOddTwo q * oddTwo q + angLi q * Li₂ (q ^ 2) +
    angLog q * Real.log (1 - q ^ 2) + angOne q +
    Real.log q * (angLogOddOne q * oddOne q + angLogLog q * Real.log (1 - q ^ 2) +
      angLogOne q)) / 144 := by
  unfold lastInt angVal
  have := Real.pi_ne_zero
  field_simp

/-- `lastPrim` is a primitive of `lastInt` on `(0, 1)`. -/
theorem hasDerivAt_lastPrim (h0 : 0 < q) (h1 : q < 1) : HasDerivAt lastPrim (lastInt q) q := by
  have h := h0.ne'
  have hL := hasDerivAt_log_one_sub_sq h0 h1
  have hD := hasDerivAt_Li₂_sq h0 h1
  have key := (((((hasDerivAt_Li₃_sq h0 h1).const_mul (3 / 2)).add
    ((hasDerivAt_primOddTwo h0 h1).mul (hasDerivAt_oddTwo h0 h1))).add
    ((hasDerivAt_primLi h0 h1).mul hD)).add ((hasDerivAt_primLog h0 h1).mul hL)).add
    (hasDerivAt_primOne h0 h1) |>.add ((Real.hasDerivAt_log h).mul
      (((((hasDerivAt_primLogOddOne h0 h1).mul (hasDerivAt_oddOne h0 h1)).sub hD).add
        ((hasDerivAt_primLogLog h0 h1).mul hL)).add (hasDerivAt_primLogOne h0 h1)))
  refine HasDerivAt.congr_deriv (f := lastPrim) key ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [lastInt_eq, primLogOddOne_eq]
  ring

end Atoms

end QED.TotalProof.Lbl

end
