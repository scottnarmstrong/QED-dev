/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstOrder

/-!
# The constant of the light-by-light term: the sum over the six orderings

Rational identities: the sum of the coefficients of one ordering over the
six orderings, which is `totA, totB₁, totB₂, totB₃, totC`.
-/

public section

namespace QED.TotalProof.Lbl

theorem totA_orderings {s₁ s₂ s₃ : ℝ} (h1 : s₁ ≠ 0) (h2 : s₂ ≠ 0) (h3 : s₃ ≠ 0)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    (s₃ ^ 2 * ordNumPhi s₁ s₂ s₃ + s₂ ^ 2 * ordNumPhi s₁ s₃ s₂ + s₃ ^ 2 * ordNumPhi s₂ s₁ s₃ +
      s₁ ^ 2 * ordNumPhi s₂ s₃ s₁ + s₂ ^ 2 * ordNumPhi s₃ s₁ s₂ + s₁ ^ 2 * ordNumPhi s₃ s₂ s₁) /
        (3 * triDisc s₁ s₂ s₃ ^ 5 * (s₁ * s₂ * s₃) ^ 3) = totA s₁ s₂ s₃ := by
  have hd : triDisc s₁ s₂ s₃ = s₁ ^ 2 - 2 * s₁ * s₂ - 2 * s₁ * s₃ + s₂ ^ 2 - 2 * s₂ * s₃ +
      s₃ ^ 2 := by
    unfold triDisc; ring
  unfold totA ordNumPhi ordNumPhi13 ordNumPhi12 ordNumPhi11 ordNumPhi10 ordNumPhi9 ordNumPhi8
      ordNumPhi7
    ordNumPhi6 ordNumPhi5 ordNumPhi4 ordNumPhi3 ordNumPhi2 ordNumPhi1 ordNumPhi0
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  subst hd
  ring

theorem totB₁_orderings {s₁ s₂ s₃ : ℝ} (h1 : s₁ ≠ 0) (h2 : s₂ ≠ 0) (h3 : s₃ ≠ 0)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    (s₃ ^ 2 * ordNumLog₁ s₁ s₂ s₃ + s₂ ^ 2 * ordNumLog₁ s₁ s₃ s₂ + s₃ ^ 2 * ordNumLog₂ s₂ s₁ s₃
      + s₁ ^ 2 * ordNumLog₃ s₂ s₃ s₁ + s₂ ^ 2 * ordNumLog₂ s₃ s₁ s₂ + s₁ ^ 2 * ordNumLog₃ s₃ s₂
      s₁) /
        (3 * triDisc s₁ s₂ s₃ ^ 5 * (s₁ * s₂ * s₃) ^ 3) = totB₁ s₁ s₂ s₃ := by
  have hd : triDisc s₁ s₂ s₃ = s₁ ^ 2 - 2 * s₁ * s₂ - 2 * s₁ * s₃ + s₂ ^ 2 - 2 * s₂ * s₃ +
      s₃ ^ 2 := by
    unfold triDisc; ring
  unfold totB₁ ordNumLog₁ ordNumLog₂ ordNumLog₃ ordNumLog₁P13 ordNumLog₁P12 ordNumLog₁P11
      ordNumLog₁P10
    ordNumLog₁P9 ordNumLog₁P8 ordNumLog₁P7 ordNumLog₁P6 ordNumLog₁P5 ordNumLog₁P4 ordNumLog₁P3
    ordNumLog₁P2 ordNumLog₁P1 ordNumLog₁P0 ordNumLog₂P13 ordNumLog₂P12 ordNumLog₂P11
    ordNumLog₂P10 ordNumLog₂P9 ordNumLog₂P8 ordNumLog₂P7 ordNumLog₂P6 ordNumLog₂P5 ordNumLog₂P4
    ordNumLog₂P3 ordNumLog₂P2 ordNumLog₂P1 ordNumLog₂P0 ordNumLog₃P13 ordNumLog₃P12
    ordNumLog₃P11 ordNumLog₃P10 ordNumLog₃P9 ordNumLog₃P8 ordNumLog₃P7 ordNumLog₃P6 ordNumLog₃P5
    ordNumLog₃P4 ordNumLog₃P3 ordNumLog₃P2 ordNumLog₃P1 ordNumLog₃P0
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  subst hd
  ring

theorem totB₂_orderings {s₁ s₂ s₃ : ℝ} (h1 : s₁ ≠ 0) (h2 : s₂ ≠ 0) (h3 : s₃ ≠ 0)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    (s₃ ^ 2 * ordNumLog₂ s₁ s₂ s₃ + s₂ ^ 2 * ordNumLog₃ s₁ s₃ s₂ + s₃ ^ 2 * ordNumLog₁ s₂ s₁ s₃
      + s₁ ^ 2 * ordNumLog₁ s₂ s₃ s₁ + s₂ ^ 2 * ordNumLog₃ s₃ s₁ s₂ + s₁ ^ 2 * ordNumLog₂ s₃ s₂
      s₁) /
        (3 * triDisc s₁ s₂ s₃ ^ 5 * (s₁ * s₂ * s₃) ^ 3) = totB₂ s₁ s₂ s₃ := by
  have hd : triDisc s₁ s₂ s₃ = s₁ ^ 2 - 2 * s₁ * s₂ - 2 * s₁ * s₃ + s₂ ^ 2 - 2 * s₂ * s₃ +
      s₃ ^ 2 := by
    unfold triDisc; ring
  unfold totB₂ ordNumLog₂ ordNumLog₃ ordNumLog₁ ordNumLog₁P13 ordNumLog₁P12 ordNumLog₁P11
      ordNumLog₁P10
    ordNumLog₁P9 ordNumLog₁P8 ordNumLog₁P7 ordNumLog₁P6 ordNumLog₁P5 ordNumLog₁P4 ordNumLog₁P3
    ordNumLog₁P2 ordNumLog₁P1 ordNumLog₁P0 ordNumLog₂P13 ordNumLog₂P12 ordNumLog₂P11
    ordNumLog₂P10 ordNumLog₂P9 ordNumLog₂P8 ordNumLog₂P7 ordNumLog₂P6 ordNumLog₂P5 ordNumLog₂P4
    ordNumLog₂P3 ordNumLog₂P2 ordNumLog₂P1 ordNumLog₂P0 ordNumLog₃P13 ordNumLog₃P12
    ordNumLog₃P11 ordNumLog₃P10 ordNumLog₃P9 ordNumLog₃P8 ordNumLog₃P7 ordNumLog₃P6 ordNumLog₃P5
    ordNumLog₃P4 ordNumLog₃P3 ordNumLog₃P2 ordNumLog₃P1 ordNumLog₃P0
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  subst hd
  ring

theorem totB₃_orderings {s₁ s₂ s₃ : ℝ} (h1 : s₁ ≠ 0) (h2 : s₂ ≠ 0) (h3 : s₃ ≠ 0)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    (s₃ ^ 2 * ordNumLog₃ s₁ s₂ s₃ + s₂ ^ 2 * ordNumLog₂ s₁ s₃ s₂ + s₃ ^ 2 * ordNumLog₃ s₂ s₁ s₃
      + s₁ ^ 2 * ordNumLog₂ s₂ s₃ s₁ + s₂ ^ 2 * ordNumLog₁ s₃ s₁ s₂ + s₁ ^ 2 * ordNumLog₁ s₃ s₂
      s₁) /
        (3 * triDisc s₁ s₂ s₃ ^ 5 * (s₁ * s₂ * s₃) ^ 3) = totB₃ s₁ s₂ s₃ := by
  have hd : triDisc s₁ s₂ s₃ = s₁ ^ 2 - 2 * s₁ * s₂ - 2 * s₁ * s₃ + s₂ ^ 2 - 2 * s₂ * s₃ +
      s₃ ^ 2 := by
    unfold triDisc; ring
  unfold totB₃ ordNumLog₃ ordNumLog₂ ordNumLog₁ ordNumLog₁P13 ordNumLog₁P12 ordNumLog₁P11
      ordNumLog₁P10
    ordNumLog₁P9 ordNumLog₁P8 ordNumLog₁P7 ordNumLog₁P6 ordNumLog₁P5 ordNumLog₁P4 ordNumLog₁P3
    ordNumLog₁P2 ordNumLog₁P1 ordNumLog₁P0 ordNumLog₂P13 ordNumLog₂P12 ordNumLog₂P11
    ordNumLog₂P10 ordNumLog₂P9 ordNumLog₂P8 ordNumLog₂P7 ordNumLog₂P6 ordNumLog₂P5 ordNumLog₂P4
    ordNumLog₂P3 ordNumLog₂P2 ordNumLog₂P1 ordNumLog₂P0 ordNumLog₃P13 ordNumLog₃P12
    ordNumLog₃P11 ordNumLog₃P10 ordNumLog₃P9 ordNumLog₃P8 ordNumLog₃P7 ordNumLog₃P6 ordNumLog₃P5
    ordNumLog₃P4 ordNumLog₃P3 ordNumLog₃P2 ordNumLog₃P1 ordNumLog₃P0
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  subst hd
  ring

theorem totC_orderings {s₁ s₂ s₃ : ℝ} (h1 : s₁ ≠ 0) (h2 : s₂ ≠ 0) (h3 : s₃ ≠ 0)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    (s₃ ^ 2 * ordNumOne s₁ s₂ s₃ + s₂ ^ 2 * ordNumOne s₁ s₃ s₂ + s₃ ^ 2 * ordNumOne s₂ s₁ s₃ +
      s₁ ^ 2 * ordNumOne s₂ s₃ s₁ + s₂ ^ 2 * ordNumOne s₃ s₁ s₂ + s₁ ^ 2 * ordNumOne s₃ s₂ s₁) /
        (3 * triDisc s₁ s₂ s₃ ^ 5 * (s₁ * s₂ * s₃) ^ 3) = totC s₁ s₂ s₃ := by
  have hd : triDisc s₁ s₂ s₃ = s₁ ^ 2 - 2 * s₁ * s₂ - 2 * s₁ * s₃ + s₂ ^ 2 - 2 * s₂ * s₃ +
      s₃ ^ 2 := by
    unfold triDisc; ring
  unfold totC ordNumOne ordNumOne13 ordNumOne12 ordNumOne11 ordNumOne10 ordNumOne9 ordNumOne8
      ordNumOne7
    ordNumOne6 ordNumOne5 ordNumOne4 ordNumOne3 ordNumOne2 ordNumOne1 ordNumOne0
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  subst hd
  ring

end QED.TotalProof.Lbl

end
