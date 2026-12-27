/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CompactTarget

/-!
# The left side of a certificate in the variables `t` and `d - 4`

`tgLabels_sum` is stated for polynomials in `d` and `t`. The left side of a certificate which is cut
modulo a power of `d - 4` has polynomials in `t` and `d - 4`. `cutPoly` expands the powers of
`d - 4`, and `tgLabels_cut` is the statement for these certificates.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ} {k : ℕ}

/-- A monomial in `t`, `d - 4`, `z`, as a polynomial in `d`, `t`, `z`. -/
def cutMon (w : ℕ × ℕ × ℕ × ℤ) : Poly3 :=
  (List.range (w.2.1 + 1)).map fun m =>
    (m, w.1, w.2.2.1, w.2.2.2 * ((-4) ^ (w.2.1 - m) * (w.2.1.choose m : ℤ)))

/-- A polynomial in `t`, `d - 4`, `z`, as a polynomial in `d`, `t`, `z`. -/
def cutPoly (p : Poly3) : Poly3 := p.flatMap cutMon

theorem cutMon_eval (w : ℕ × ℕ × ℕ × ℤ) (x y z : ℂ) :
    (cutMon w).eval x y z = w.2.2.2 * y ^ w.1 * (x - 4) ^ w.2.1 * z ^ w.2.2.1 := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_range, Poly3.eval,
    cutMon, List.map_map, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  simp only [Function.comp_apply]
  push_cast
  ring

theorem cutPoly_eval (p : Poly3) (x y z : ℂ) : (cutPoly p).eval x y z = p.eval y (x - 4) z := by
  induction p with
  | nil => rfl
  | cons w l ih =>
    have h : (cutPoly (w :: l)).eval x y z = (cutMon w).eval x y z + (cutPoly l).eval x y z := by
      simp only [cutPoly, Poly3.eval, List.flatMap_cons, List.map_append, List.sum_append]
    rw [h, ih, cutMon_eval]
    simp only [Poly3.eval, List.map_cons, List.sum_cons]

/-- The left side of a cut certificate, with polynomials in `d` and `t`. -/
def cutSide (l : List (List ℤ × Poly3)) : List (List ℤ × Poly3) :=
  l.map fun u => (u.1, cutPoly u.2)

/-- **The left side of a cut certificate** is the combination of labels. -/
theorem tgLabels_cut (h9 : (P.sec k).N + (P.sec k).M = 9) {l : List (List ℤ × Poly3)}
    (h : tgOk (P.sec k).N (cutSide l) = true) (z : ℂ) :
    ((tgLabels k (cutSide l)).map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum =
      (l.map fun u => u.2.eval (t : ℂ) ((d : ℂ) - 4) z * secVal P d t k (vec 9 u.1)).sum := by
  rw [tgLabels_sum h9 h z, cutSide, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, cutPoly_eval]

end QED.DimReg.GaussCert
