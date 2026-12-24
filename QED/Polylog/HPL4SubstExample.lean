/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Mobius
public import QED.Polylog.HPL4Square

/-!
# Examples of the two substitutions, with images computed by the kernel

One word for each of `y ↦ y²` and `y ↦ (1 - y)/(1 + y)`, and one regularized value. The list of
the images is checked by `decide +kernel`, as in a certificate.
-/

public section

namespace QED.Polylog.HPL4

open Letter4

theorem sqImage_example : sqImage [.zero, .negOne, .one] =
    [(4, [zero, qb, one]), (-4, [zero, qb, negOne])] := by decide +kernel

/-- `H(0, -1, 1; 1) = 4 H(0, qb, 1; 1) - 4 H(0, qb, -1; 1)`. -/
theorem hpl_one_sq_example : HPL.hpl [.zero, .negOne, .one] 1 =
    4 * hpl4 [zero, qb, one] 1 - 4 * hpl4 [zero, qb, negOne] 1 := by
  rw [hpl_one_eq_sqImage (by decide), sqImage_example]
  simp only [hpl4Eval_cons, hpl4Eval_nil]
  push_cast
  ring

theorem sqRegImage_example : sqRegImage [.one, .negOne] =
    [(-2, [qb, one]), (2, [qb, negOne])] := by decide +kernel

theorem mob4Image_example : mob4Image [qb, zero, one, qa] =
    [(1, [qa, zero, one, negOne]), (-1, [qa, zero, one, qb]),
      (1, [qa, zero, negOne, negOne]), (-1, [qa, zero, negOne, qb]),
      (-1, [qa, negOne, one, negOne]), (1, [qa, negOne, one, qb]),
      (-1, [qa, negOne, negOne, negOne]), (1, [qa, negOne, negOne, qb])] := by decide +kernel

/-- The value of the word `qb, 0, 1, qa` at `1` in words of the image under
`y ↦ (1 - y)/(1 + y)`. -/
theorem hpl4_one_mob4_example : hpl4 [qb, zero, one, qa] 1 =
    hpl4 [qa, zero, one, negOne] 1 - hpl4 [qa, zero, one, qb] 1 +
      hpl4 [qa, zero, negOne, negOne] 1 - hpl4 [qa, zero, negOne, qb] 1 -
      hpl4 [qa, negOne, one, negOne] 1 + hpl4 [qa, negOne, one, qb] 1 -
      hpl4 [qa, negOne, negOne, negOne] 1 + hpl4 [qa, negOne, negOne, qb] 1 := by
  rw [hpl4_one_eq_mob4Image (by decide) (by decide), mob4Image_example]
  simp only [hpl4Eval_cons, hpl4Eval_nil]
  push_cast
  ring

end QED.Polylog.HPL4

end
