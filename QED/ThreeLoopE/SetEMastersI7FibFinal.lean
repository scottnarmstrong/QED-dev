/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibAssembly
public import QED.ThreeLoopE.SetEMastersI7FibCheckB
import QED.Polylog.MovingWordConst

/-!
# The derivative of the dotted I7

The last fibration writes the fiber in harmonic polylogarithms of `s` with constants in `π ^ 2`
and `ζ(3)`. It agrees with the explicit fiber on both sides of `b = 1 / 2`.
-/

public section

open MeasureTheory Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter
  QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

private theorem i7Fib_inf_shuffle (u v : List ℝ) (hu : ∀ r ∈ u, 0 ≤ r) (hv : ∀ r ∈ v, 0 ≤ r)
    (h : mwordInf u = 0) : ((shuffle u v).map mwordInf).sum = 0 := by
  rw [← mwordInf_mul u v hu hv, h, zero_mul]

private theorem i7Fib_c100 : mwordInf [1, 0, 0] = 0 := by
  have h1 := i7Fib_inf_shuffle [1] [0, 0] (by simp) (by simp) mwordInf_c1
  simp only [shuffle, shuffleAux, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil,
    mwordInf_c010, mwordInf_c001] at h1
  linarith

private theorem i7Fib_c101 : mwordInf [1, 0, 1] = -2 * zeta3 := by
  have h1 := i7Fib_inf_shuffle [1] [0, 1] (by simp) (by simp) mwordInf_c1
  simp only [shuffle, shuffleAux, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil,
    mwordInf_c011] at h1
  linarith

private theorem i7Fib_c110 : mwordInf [1, 1, 0] = zeta3 := by
  have h1 := i7Fib_inf_shuffle [1] [1, 0] (by simp) (by simp) mwordInf_c1
  simp only [shuffle, shuffleAux, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil,
    i7Fib_c101] at h1
  linarith

private theorem i7Fib_c111 : mwordInf [1, 1, 1] = 0 := by
  have h1 := i7Fib_inf_shuffle [1] [1, 1] (by simp) (by simp) mwordInf_c1
  simp only [shuffle, shuffleAux, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at h1
  linarith

/-! ### Harmonic polylogarithms -/

/-- The harmonic letter of a kernel of the last fibration. -/
private def i7FibLetter : ℕ → Letter
  | 0 => zero
  | 1 => negOne
  | 2 => one
  | _ => negOne

private theorem i7Fib_word_hpl {w : List ℕ} (hw : (w.all fun k => Nat.ble k 2) = true) (x : ℝ) :
    mwordK i7FibKerB 0 w x = hpl (w.map i7FibLetter) x := by
  rw [hpl_eq_mwordK i7FibLetter (fun k => by
    match k with
    | 0 | 1 | 2 | _ + 3 => simp [i7FibLetter])]
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    have ha : ∀ t, i7FibKerB a t = (i7FibLetter a).kernel t := by
      have h2 := Nat.le_of_ble_eq_true hw.1
      intro t
      interval_cases a <;> rfl
    by_cases hz : MwordZeros 0 (a :: w)
    · rw [mwordK_of_zeros hz, mwordK_of_zeros hz]
    · rw [mwordK_cons hz, mwordK_cons hz]
      simp only [ih hw.2, ha]

private theorem i7Fib_value_hpl {G : MwordSum}
    (hG : (G.all fun p => (p.1.headD []).all fun k => Nat.ble k 2) = true) (s x : ℝ)
    (Λ : ℕ → ℝ) : (G.value s Λ fun w => mwordK i7FibKerB 0 w x) =
      G.value s Λ fun w => hpl (w.map i7FibLetter) x := by
  unfold MwordSum.value
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [MwordSum.keyValue, MwordSum.keyValue, i7Fib_word_hpl (List.all_eq_true.1 hG p hp)]

/-- The last sum for `b < 1 / 2` in harmonic polylogarithms. -/
private theorem i7Fib_low_value (s : ℝ) :
    (i7FibOutLow.value s i7FibLimLow fun w => hpl (w.map i7FibLetter) s) =
      hplSum i7d1LowA s + s * hplSum i7d1LowB s := by
  simp only [i7FibOutLow, i7d1LowA, i7d1LowB, hplSum, MwordSum.value_cons, MwordSum.value_nil,
    MwordSum.keyValue, MwordSum.poly_cons, MwordSum.poly_nil, List.headD_cons, List.tail_cons,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    i7FibLimLow, i7FibLetter, mwordInf_c11, mwordInf_c10, mwordInf_c01, mwordInf_c011,
    mwordInf_c010, mwordInf_c001, mwordInf_c0111, mwordInf_c0110, mwordInf_c0100,
    mwordInf_c0011, mwordInf_c0010, mwordInf_c0001, i7Fib_c100, i7Fib_c101, i7Fib_c110,
    i7Fib_c111, hpl_nil]
  push_cast
  ring

/-- The last sum for `b > 1 / 2` in harmonic polylogarithms. -/
private theorem i7Fib_high_value (s : ℝ) :
    (i7FibOutHigh.value s i7FibLimHigh fun w => hpl (w.map i7FibLetter) s) =
      hplSum i7d1HighA s + s * hplSum i7d1HighB s := by
  simp only [i7FibOutHigh, i7d1HighA, i7d1HighB, hplSum, MwordSum.value_cons, MwordSum.value_nil,
    MwordSum.keyValue, MwordSum.poly_cons, MwordSum.poly_nil, List.headD_cons, List.tail_cons,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    i7FibLimHigh, i7FibLetter, mwordInf_c11, mwordInf_c10, mwordInf_c01, mwordInf_c011,
    mwordInf_c010, mwordInf_c001, mwordInf_c0111, mwordInf_c0110, mwordInf_c0101, mwordInf_c0100,
    mwordInf_c0011, mwordInf_c0010, mwordInf_c0001, i7Fib_c101, i7Fib_c110,
    i7Fib_c111, hpl_nil]
  push_cast
  ring

/-- The value of the third integral for `b < 1 / 2`. -/
private theorem i7Fib_low {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    i7FibW₄ s = i7d1Odds i7d1LowA i7d1LowB s := by
  have hs0 := hs.1.ne'
  have e := (i7Fib_familyLow s).expand_eq one_pos i7Fib_tabLow_ok i7Fib_checkLow hs
  rw [i7Fib_inLow_value, i7Fib_value_hpl (by decide +kernel), i7Fib_low_value] at e
  rw [i7FibW₄, e, i7d1Odds]
  field_simp
  ring

/-- The value of the third integral for `b > 1 / 2`. -/
private theorem i7Fib_high {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    i7FibW₄ s⁻¹ = i7d1Odds i7d1HighA i7d1HighB s := by
  have hs0 := hs.1.ne'
  have e := (i7Fib_familyHigh s).expand_eq one_pos i7Fib_tabHigh_ok i7Fib_checkHigh hs
  rw [i7Fib_inHigh_value _ hs.1, i7Fib_value_hpl (by decide +kernel), i7Fib_high_value] at e
  have e1 : i7FibW₄ s⁻¹ = (1 + s) / s * (s * i7FibValueA s⁻¹) := by
    rw [i7FibW₄]
    field_simp
  rw [e1, e, i7d1Odds]
  field_simp

/-- **The linear coefficient of the dotted master I7.** -/
theorem deriv_setEI7F_zero : deriv setEI7F 0 = setEI7F1 :=
  i7Fib_deriv_of_steps (fun _ _ _ hs ha hz hi => i7Fib_integral_sigma hs ha hz hi)
    (fun _ _ hs ha hi => i7Fib_integral_V hs ha hi) (fun _ hs hi => i7Fib_integral_A hs hi)
    (fun _ hs => i7Fib_low hs) (fun _ hs => i7Fib_high hs)

end QED.ThreeLoopE
