/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The constant of the light-by-light term: rational identities of the angular antiderivative

The derivatives of the coefficients `angU, angV, angZ, angY` in the cosine, and the four rational
identities which say that `angW` is an antiderivative up to `angRest`.
-/

public section

namespace QED.TotalProof.Lbl

/-- The derivative of a polynomial of degree at most six. -/
private theorem hasDerivAt_six (a b d e f g h c : ℝ) :
    HasDerivAt (fun x : ℝ => a + b * x + d * x ^ 2 + e * x ^ 3 + f * x ^ 4 + g * x ^ 5 + h * x ^ 6)
      (b + 2 * d * c + 3 * e * c ^ 2 + 4 * f * c ^ 3 + 5 * g * c ^ 4 + 6 * h * c ^ 5) c := by
  have h1 := (((((((hasDerivAt_id c).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 c).const_mul d)).add ((hasDerivAt_pow 3 c).const_mul e)).add
    ((hasDerivAt_pow 4 c).const_mul f)).add ((hasDerivAt_pow 5 c).const_mul g)).add
    ((hasDerivAt_pow 6 c).const_mul h)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · push_cast; ring
  · simp

/-- The derivative of `angU` in the cosine. -/
noncomputable def angU' (q c : ℝ) : ℝ :=
  (-4) * (128 * c ^ 7 * q ^ 3 - 96 * c ^ 5 * q ^ 5 - 448 * c ^ 5 * q ^ 3 - 96 * c ^ 5 * q + 16
    * c ^ 4 * q ^ 6 + 212 * c ^ 4 * q ^ 4 + 212 * c ^ 4 * q ^ 2 + 16 * c ^ 4 + 124 * c ^ 3 * q ^
    5 + 240 * c ^ 3 * q ^ 3 + 124 * c ^ 3 * q - 15 * c ^ 2 * q ^ 6 - 33 * c ^ 2 * q ^ 4 - 33 * c
    ^ 2 * q ^ 2 - 15 * c ^ 2 - 198 * c * q ^ 5 - 396 * c * q ^ 3 - 198 * c * q + 33 * q ^ 6 +
    195 * q ^ 4 + 195 * q ^ 2 + 33) / ((c - 1) ^ 2 * (c + 1) ^ 2 * q ^ 5 * (-2 * c * q + q ^ 2 +
    1) ^ 2)

theorem hasDerivAt_angU {q c : ℝ} (hq : q ≠ 0) (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0)
    (hs : -2 * c * q + q ^ 2 + 1 ≠ 0) : HasDerivAt (angU q) (angU' q c) c := by
  have hN := hasDerivAt_six (32 * q ^ 6 + 284 * q ^ 4 + 284 * q ^ 2 + 32) (68 * q ^ 5 + 144 * q ^ 3
      + 68 * q) (-32 * q ^
    6 - 680 * q ^ 4 - 680 * q ^ 2 - 32) (0) (192 * q ^ 4 + 192 * q ^ 2) (128 * q ^ 3) (0) c
  have hD := hasDerivAt_six (-q ^ 8 - q ^ 6) (2 * q ^ 7) (q ^ 8 + q ^ 6) (-2 * q ^ 7) (0) (0) (0) c
  have e1 : (c - 1) * (c + 1) * q ^ 6 * (-2 * c * q + q ^ 2 + 1) ≠ 0 := by
    positivity
  have e2 : (c - 1) ^ 2 * (c + 1) ^ 2 * q ^ 5 * (-2 * c * q + q ^ 2 + 1) ^ 2 ≠ 0 := by
    positivity
  have e3 := e1
  rw [show (c - 1) * (c + 1) * q ^ 6 * (-2 * c * q + q ^ 2 + 1) = (-q ^ 8 - q ^ 6) + (2 * q ^ 7) * c
      + (q ^ 8 + q ^ 6) * c ^ 2 + (-2 * q ^ 7) * c ^ 3 + (0) *
    c ^ 4 + (0) * c ^ 5 + (0) * c ^ 6 by ring] at e3
  refine ((hN.div hD e3).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · unfold angU'
    rw [div_eq_div_iff (pow_ne_zero 2 e3) e2]
    ring
  · unfold angU
    simp only [Pi.div_apply]
    congr 1 <;> ring

/-- The derivative of `angV` in the cosine. -/
noncomputable def angV' (q c : ℝ) : ℝ :=
  2 * (128 * c ^ 7 * q ^ 5 + 128 * c ^ 7 * q ^ 3 - 8 * c ^ 6 * q ^ 6 - 736 * c ^ 6 * q ^ 4 - 8
    * c ^ 6 * q ^ 2 - 88 * c ^ 5 * q ^ 7 + 200 * c ^ 5 * q ^ 5 + 200 * c ^ 5 * q ^ 3 - 88 * c ^
    5 * q + 54 * c ^ 4 * q ^ 8 - 20 * c ^ 4 * q ^ 6 + 1232 * c ^ 4 * q ^ 4 - 20 * c ^ 4 * q ^ 2
    + 54 * c ^ 4 + 176 * c ^ 3 * q ^ 7 - 2620 * c ^ 3 * q ^ 5 - 2620 * c ^ 3 * q ^ 3 + 176 * c ^
    3 * q - 108 * c ^ 2 * q ^ 8 + 1441 * c ^ 2 * q ^ 6 + 4334 * c ^ 2 * q ^ 4 + 1441 * c ^ 2 * q
    ^ 2 - 108 * c ^ 2 - 394 * c * q ^ 7 - 1074 * c * q ^ 5 - 1074 * c * q ^ 3 - 394 * c * q + 54
    * q ^ 8 + 117 * q ^ 6 - 546 * q ^ 4 + 117 * q ^ 2 + 54) / (9 * (c - 1) ^ 2 * (c + 1) ^ 2 * q
    ^ 6 * (-2 * c * q + q ^ 2 + 1) ^ 2)

theorem hasDerivAt_angV {q c : ℝ} (hq : q ≠ 0) (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0)
    (hs : -2 * c * q + q ^ 2 + 1 ≠ 0) : HasDerivAt (angV q) (angV' q c) c := by
  have hN := hasDerivAt_six (-108 * q ^ 8 + 1838 * q ^ 6 + 4564 * q ^ 4 + 1838 * q ^ 2 - 108) (108 *
      q ^ 7 - 4018 * q ^
    5 - 4018 * q ^ 3 + 108 * q) (108 * q ^ 8 - 1444 * q ^ 6 - 3884 * q ^ 4 - 1444 * q ^ 2 + 108)
    (-108 * q ^ 7 + 3164 * q ^ 5 + 3164 * q ^ 3 - 108 * q) (-88 * q ^ 6 + 544 * q ^ 4 - 88 * q ^
    2) (-64 * q ^ 5 - 64 * q ^ 3) (0) c
  have hD := hasDerivAt_six (-9 * q ^ 9 - 9 * q ^ 7) (18 * q ^ 8) (9 * q ^ 9 + 9 * q ^ 7) (-18 * q
      ^ 8) (0) (0) (0) c
  have e1 : 9 * (c - 1) * (c + 1) * q ^ 7 * (-2 * c * q + q ^ 2 + 1) ≠ 0 := by
    positivity
  have e2 : 9 * (c - 1) ^ 2 * (c + 1) ^ 2 * q ^ 6 * (-2 * c * q + q ^ 2 + 1) ^ 2 ≠ 0 := by
    positivity
  have e3 := e1
  rw [show 9 * (c - 1) * (c + 1) * q ^ 7 * (-2 * c * q + q ^ 2 + 1) = (-9 * q ^ 9 - 9 * q ^ 7) + (18
      * q ^ 8) * c + (9 * q ^ 9 + 9 * q ^ 7) * c ^ 2 + (-18 * q ^
    8) * c ^ 3 + (0) * c ^ 4 + (0) * c ^ 5 + (0) * c ^ 6 by ring] at e3
  refine ((hN.div hD e3).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · unfold angV'
    rw [div_eq_div_iff (pow_ne_zero 2 e3) e2]
    ring
  · unfold angV
    simp only [Pi.div_apply]
    congr 1 <;> ring

/-- The derivative of `angZ` in the cosine. -/
noncomputable def angZ' (q c : ℝ) : ℝ :=
  (-2) * (-64 * c ^ 4 * q ^ 6 - 64 * c ^ 4 * q ^ 4 - 360 * c ^ 3 * q ^ 7 - 1152 * c ^ 3 * q ^
    5 - 360 * c ^ 3 * q ^ 3 + 636 * c ^ 2 * q ^ 8 + 2556 * c ^ 2 * q ^ 6 + 2556 * c ^ 2 * q ^ 4
    + 636 * c ^ 2 * q ^ 2 - 226 * c * q ^ 9 - 2722 * c * q ^ 7 - 5568 * c * q ^ 5 - 2722 * c * q
    ^ 3 - 226 * c * q + 3 * q ^ 10 + 834 * q ^ 8 + 2703 * q ^ 6 + 2703 * q ^ 4 + 834 * q ^ 2 +
    3) / (27 * q ^ 6 * (-2 * c * q + q ^ 2 + 1) ^ 3)

theorem hasDerivAt_angZ {q c : ℝ} (hq : q ≠ 0)
    (hs : -2 * c * q + q ^ 2 + 1 ≠ 0) : HasDerivAt (angZ q) (angZ' q c) c := by
  have hN := hasDerivAt_six (-330 * q ^ 10 + 3332 * q ^ 8 + 11394 * q ^ 6 + 11394 * q ^ 4 + 3332 * q
      ^ 2 - 330) (1314 *
    q ^ 9 - 16310 * q ^ 7 - 34672 * q ^ 5 - 16310 * q ^ 3 + 1314 * q) (-1088 * q ^ 8 + 20120 * q
    ^ 6 + 20120 * q ^ 4 - 1088 * q ^ 2) (-424 * q ^ 7 - 1280 * q ^ 5 - 424 * q ^ 3) (-32 * q ^ 6
    - 32 * q ^ 4) (0) (0) c
  have hD := hasDerivAt_six (27 * q ^ 11 + 54 * q ^ 9 + 27 * q ^ 7) (-108 * q ^ 10 - 108 * q ^ 8)
      (108 * q ^ 9) (0) (0)
    (0) (0) c
  have e1 : 27 * q ^ 7 * (-2 * c * q + q ^ 2 + 1) ^ 2 ≠ 0 := by
    positivity
  have e2 : 27 * q ^ 6 * (-2 * c * q + q ^ 2 + 1) ^ 3 ≠ 0 := by
    positivity
  have e3 := e1
  rw [show 27 * q ^ 7 * (-2 * c * q + q ^ 2 + 1) ^ 2 = (27 * q ^ 11 + 54 * q ^ 9 + 27 * q ^ 7) +
      (-108 * q ^ 10 - 108 * q ^ 8) * c + (108 * q ^ 9)
    * c ^ 2 + (0) * c ^ 3 + (0) * c ^ 4 + (0) * c ^ 5 + (0) * c ^ 6 by ring] at e3
  refine ((hN.div hD e3).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · unfold angZ'
    rw [div_eq_div_iff (pow_ne_zero 2 e3) e2]
    ring
  · unfold angZ
    simp only [Pi.div_apply]
    congr 1 <;> ring

/-- The derivative of `angY` in the cosine. -/
noncomputable def angY' (q c : ℝ) : ℝ :=
  (-4) * (-256 * c ^ 8 * q ^ 6 + 256 * c ^ 8 * q ^ 4 + 144 * c ^ 7 * q ^ 7 + 720 * c ^ 7 * q ^
    5 - 864 * c ^ 7 * q ^ 3 + 168 * c ^ 6 * q ^ 8 - 400 * c ^ 6 * q ^ 6 - 680 * c ^ 6 * q ^ 4 +
    912 * c ^ 6 * q ^ 2 - 196 * c ^ 5 * q ^ 9 - 356 * c ^ 5 * q ^ 7 + 2088 * c ^ 5 * q ^ 5 +
    4304 * c ^ 5 * q ^ 3 - 704 * c ^ 5 * q + 54 * c ^ 4 * q ^ 10 - 132 * c ^ 4 * q ^ 8 + 2450 *
    c ^ 4 * q ^ 6 - 3428 * c ^ 4 * q ^ 4 - 4320 * c ^ 4 * q ^ 2 + 240 * c ^ 4 + 392 * c ^ 3 * q
    ^ 9 - 3392 * c ^ 3 * q ^ 7 - 9090 * c ^ 3 * q ^ 5 - 508 * c ^ 3 * q ^ 3 + 2326 * c ^ 3 * q -
    108 * c ^ 2 * q ^ 10 + 1596 * c ^ 2 * q ^ 8 + 5739 * c ^ 2 * q ^ 6 + 3741 * c ^ 2 * q ^ 4 -
    63 * c ^ 2 * q ^ 2 - 633 * c ^ 2 - 502 * c * q ^ 9 - 986 * c * q ^ 7 + 3528 * c * q ^ 5 +
    2882 * c * q ^ 3 + 214 * c * q + 54 * q ^ 10 + 204 * q ^ 8 - 1719 * q ^ 6 - 2643 * q ^ 4 -
    1119 * q ^ 2 + 87) / (9 * (q - 1) * (q + 1) * (c - 1) ^ 2 * (c + 1) ^ 2 * q ^ 4 * (-2 * c *
    q + q ^ 2 + 1) ^ 3)

theorem hasDerivAt_angY {q c : ℝ} (hq : q ≠ 0) (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0)
    (hs : -2 * c * q + q ^ 2 + 1 ≠ 0) (hq1 : q ^ 2 ≠ 1) : HasDerivAt (angY q) (angY' q c) c := by
  have h3 : q - 1 ≠ 0 := fun h => hq1 (by rw [sub_eq_zero.1 h]; norm_num)
  have h4 : q + 1 ≠ 0 := fun h => hq1 (by rw [eq_neg_of_add_eq_zero_left h]; norm_num)
  have hN := hasDerivAt_six (216 * q ^ 10 - 1276 * q ^ 8 - 7456 * q ^ 6 - 6044 * q ^ 4 + 1888 * q
      ^ 2 + 2400) (-648 * q
    ^ 9 + 6568 * q ^ 7 + 16380 * q ^ 5 - 2776 * q ^ 3 - 9252 * q) (-216 * q ^ 10 + 920 * q ^ 8 -
    728 * q ^ 6 + 4904 * q ^ 4 + 7792 * q ^ 2 - 2400) (648 * q ^ 9 - 3896 * q ^ 7 - 15984 * q ^
    5 + 320 * q ^ 3 + 8640 * q) (-256 * q ^ 8 + 4768 * q ^ 6 + 2720 * q ^ 4 - 7232 * q ^ 2)
    (-224 * q ^ 7 + 1440 * q ^ 5 - 1216 * q ^ 3) (-256 * q ^ 6 + 256 * q ^ 4) c
  have hD := hasDerivAt_six (-9 * q ^ 11 - 9 * q ^ 9 + 9 * q ^ 7 + 9 * q ^ 5) (36 * q ^ 10 - 36 * q
      ^ 6) (9 * q ^ 11 -
    27 * q ^ 9 + 27 * q ^ 7 - 9 * q ^ 5) (-36 * q ^ 10 + 36 * q ^ 6) (36 * q ^ 9 - 36 * q ^ 7)
    (0) (0) c
  have e1 :
      9 * (c - 1) * (q - 1) * (c + 1) * (q + 1) * q ^ 5 * (-2 * c * q + q ^ 2 + 1) ^ 2 ≠ 0 := by
    positivity
  have e2 :
      9 * (q - 1) * (q + 1) * (c - 1) ^ 2 * (c + 1) ^ 2 * q ^ 4 * (-2 * c * q + q ^ 2 + 1) ^ 3
        ≠ 0 := by
    positivity
  have e3 := e1
  rw [show 9 * (c - 1) * (q - 1) * (c + 1) * (q + 1) * q ^ 5 * (-2 * c * q + q ^ 2 + 1) ^ 2 = (-9 *
      q ^ 11 - 9 * q ^ 9 + 9 * q ^ 7 + 9 * q ^ 5) + (36 * q ^ 10 - 36 * q ^ 6) * c + (9 * q
    ^ 11 - 27 * q ^ 9 + 27 * q ^ 7 - 9 * q ^ 5) * c ^ 2 + (-36 * q ^ 10 + 36 * q ^ 6) * c ^ 3 +
    (36 * q ^ 9 - 36 * q ^ 7) * c ^ 4 + (0) * c ^ 5 + (0) * c ^ 6 by ring] at e3
  refine ((hN.div hD e3).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · unfold angY'
    rw [div_eq_div_iff (pow_ne_zero 2 e3) e2]
    ring
  · unfold angY
    simp only [Pi.div_apply]
    congr 1 <;> ring

/-! ### The four identities, with `s = 1 - 2 q c + q²` -/

theorem angS_identity {q c s : ℝ} (hs : s = -2 * c * q + q ^ 2 + 1) (hs0 : s ≠ 0) (hq : q ≠ 0)
    (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0) (h3 : q - 1 ≠ 0) (h4 : q + 1 ≠ 0) :
    (1 - c ^ 2) * totA (q ^ 2) 1 s * 2 / q =
      -(1 - c ^ 2) * angU' q c + mSin q + mCot q * c + mPoisson q * (1 - c ^ 2) / s := by
  have hd : triDisc (q ^ 2) 1 s = 4 * q ^ 2 * ((c - 1) * (c + 1)) := by
    subst hs; unfold triDisc; ring
  unfold totA angU' mSin mCot mPoisson
  rw [hd, ← hs]
  field_simp
  subst hs
  ring

theorem angLogS_identity {q c s : ℝ} (hs : s = -2 * c * q + q ^ 2 + 1) (hs0 : s ≠ 0) (hq : q ≠ 0)
    (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0) :
    (1 - c ^ 2) * totB₃ (q ^ 2) 1 s =
      -(angU q c / 2) + (c * angV q c - (1 - c ^ 2) * angV' q c) + mLog q + mLogPoisson q / s := by
  have hd : triDisc (q ^ 2) 1 s = 4 * q ^ 2 * ((c - 1) * (c + 1)) := by
    subst hs; unfold triDisc; ring
  unfold totB₃ angU angV angV' mLog mLogPoisson
  rw [hd, ← hs]
  field_simp
  subst hs
  ring

theorem angOne_identity {q c s : ℝ} (hs : s = -2 * c * q + q ^ 2 + 1) (hs0 : s ≠ 0) (hq : q ≠ 0)
    (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0) :
    (1 - c ^ 2) * totC (q ^ 2) 1 s =
      (1 - c ^ 2) * angV q c * (2 * q) / s + (c * angZ q c - (1 - c ^ 2) * angZ' q c) + mOne q +
    mOnePoisson q / s := by
  have hd : triDisc (q ^ 2) 1 s = 4 * q ^ 2 * ((c - 1) * (c + 1)) := by
    subst hs; unfold triDisc; ring
  unfold totC angV angZ angZ' mOne mOnePoisson
  rw [hd, ← hs]
  field_simp
  subst hs
  ring

theorem angLogQ_identity {q c s : ℝ} (hs : s = -2 * c * q + q ^ 2 + 1) (hs0 : s ≠ 0) (hq : q ≠ 0)
    (h1 : c - 1 ≠ 0) (h2 : c + 1 ≠ 0) (h3 : q - 1 ≠ 0) (h4 : q + 1 ≠ 0) :
    (1 - c ^ 2) * (2 * totB₁ (q ^ 2) 1 s) =
      -(angU q c * (q * c - q ^ 2) / s) + (c * angY q c - (1 - c ^ 2) * angY' q c) + mLogOne q +
    mLogOnePoisson q / s := by
  have hd : triDisc (q ^ 2) 1 s = 4 * q ^ 2 * ((c - 1) * (c + 1)) := by
    subst hs; unfold triDisc; ring
  unfold totB₁ angU angY angY' mLogOne mLogOnePoisson
  rw [hd, ← hs]
  field_simp
  subst hs
  ring

end QED.TotalProof.Lbl

end
