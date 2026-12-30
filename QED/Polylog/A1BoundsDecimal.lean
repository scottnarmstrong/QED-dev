/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.TwoLoop.A1Four
public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Polylog.DecimalConstants

/-! # Hundred-decimal enclosures of the frozen two- and three-loop coefficients

The closed forms are evaluated using rational interval arithmetic with
108-decimal enclosures of the constituent constants. The final endpoints
are consecutive integer multiples of one over ten to the hundredth power.
-/

public section

open Real

namespace QED.Polylog

open DecimalInterval

/-- The two-loop coefficient lies strictly between consecutive hundred-decimal endpoints. -/
theorem a1Four_bounds_d100 :
    -3284789655791937845821728169648923924111192986796278218945275875116206743644935532407631418701603391 / 10 ^ 100 <
      QED.TwoLoop.a1Four ∧
    QED.TwoLoop.a1Four <
      -3284789655791937845821728169648923924111192986796278218945275875116206743644935532407631418701603390 / 10 ^ 100 := by
  have hp2 := contains_mul pi_contains_d108 pi_contains_d108
    (by decide +kernel) (by decide +kernel)
  have hpl := contains_mul hp2 logTwo_contains_d108 (by decide +kernel) (by decide +kernel)
  have h := contains_add
    (contains_sub (contains_add (contains_point (197 / 144))
      (contains_scale hp2 (1 / 12) (by decide +kernel))) (contains_scale hpl (1 / 2) (by decide +kernel)))
    (contains_scale zetaThree_contains_d108 (3 / 4) (by decide +kernel))
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  have e : (197 / 144 : ℝ) + 1 / 12 * (π * π) - 1 / 2 * (π * π * log 2) +
      3 / 4 * zeta3 = QED.TwoLoop.a1Four := by
    unfold QED.TwoLoop.a1Four zeta3
    ring
  rw [e] at h
  have hc := contains_strict h
    (lo := -3284789655791937845821728169648923924111192986796278218945275875116206743644935532407631418701603391 / 10 ^ 100)
    (hi := -3284789655791937845821728169648923924111192986796278218945275875116206743644935532407631418701603390 / 10 ^ 100)
    (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_pow, Rat.cast_ofNat] using hc

/-- The frozen Laporta–Remiddi coefficient lies strictly between consecutive
hundred-decimal endpoints. -/
theorem a1SixLR_bounds_d100 :
    11812414565872000062747539822128778533687893909321316689572001157864227446616652780978562356576891103 / 10 ^ 100 <
      QED.ThreeLoop.a1SixLR ∧
    QED.ThreeLoop.a1SixLR <
      11812414565872000062747539822128778533687893909321316689572001157864227446616652780978562356576891104 / 10 ^ 100 := by
  have hp2 := contains_mul pi_contains_d108 pi_contains_d108 (by decide +kernel) (by decide +kernel)
  have hp4 := contains_mul hp2 hp2 (by decide +kernel) (by decide +kernel)
  have hl2 := contains_mul logTwo_contains_d108 logTwo_contains_d108
    (by decide +kernel) (by decide +kernel)
  have hl4 := contains_mul hl2 hl2 (by decide +kernel) (by decide +kernel)
  have hpz := contains_mul hp2 zetaThree_contains_d108 (by decide +kernel) (by decide +kernel)
  have hpl := contains_mul hp2 logTwo_contains_d108 (by decide +kernel) (by decide +kernel)
  have hpl2 := contains_mul hp2 hl2 (by decide +kernel) (by decide +kernel)
  have ha := contains_sub (contains_scale hpz (83 / 72) (by decide +kernel))
    (contains_scale zetaFive_contains_d108 (215 / 24) (by decide +kernel))
  have hb := contains_scale
    (contains_sub (contains_add liFour_contains_d108 (contains_scale hl4 (1 / 24) (by decide +kernel)))
      (contains_scale hpl2 (1 / 24) (by decide +kernel))) (100 / 3) (by decide +kernel)
  have hc := contains_sub (contains_add ha hb) (contains_scale hp4 (239 / 2160) (by decide +kernel))
  have hd := contains_sub (contains_add hc (contains_scale zetaThree_contains_d108 (139 / 18) (by decide +kernel)))
    (contains_scale hpl (298 / 9) (by decide +kernel))
  have h := contains_add (contains_add hd (contains_scale hp2 (17101 / 810) (by decide +kernel)))
    (contains_point (28259 / 5184))
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  have e : 83 / 72 * (π * π * zeta3) - 215 / 24 * zeta5 +
      100 / 3 * (Li 4 (1 / 2) + 1 / 24 * (log 2 * log 2 * (log 2 * log 2)) -
        1 / 24 * (π * π * (log 2 * log 2))) -
      239 / 2160 * (π * π * (π * π)) + 139 / 18 * zeta3 -
      298 / 9 * (π * π * log 2) + 17101 / 810 * (π * π) + 28259 / 5184 =
      QED.ThreeLoop.a1SixLR := by
    unfold QED.ThreeLoop.a1SixLR Li zeta3 zeta5
    ring
  rw [e] at h
  have hf := contains_strict h
    (lo := 11812414565872000062747539822128778533687893909321316689572001157864227446616652780978562356576891103 / 10 ^ 100)
    (hi := 11812414565872000062747539822128778533687893909321316689572001157864227446616652780978562356576891104 / 10 ^ 100)
    (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hf

end QED.Polylog
