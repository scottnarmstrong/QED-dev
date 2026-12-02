/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Cert
public import QED.DimReg.ThreeLoopZero
import Mathlib.Tactic.Ring

/-!
# The full set (d) certificate lies on the last face

The coefficient of a term that raises the last index from zero vanishes.
The local checker therefore suffices, provided that each actual seed and
scaleless label has a nonpositive last index. The reduction denominator
factors into linear polynomials with rational roots.
-/

public section

namespace QED.ThreeLoopD.SetDCertFull

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector
open QED.DimReg.TwoLoopSESector (Irr)

private theorem sdSeeds_face8_check :
    sdSeeds.all (fun s => intNonpos (s.2.2.getD 8 0)) = true := by
  decide +kernel

/-- All full-certificate seeds have a nonpositive last index. -/
theorem sdSeeds_face8 : ∀ s ∈ sdSeeds, s.2.2.getD 8 0 ≤ 0 :=
  fun s hs => nonpos_of_intNonpos (List.all_eq_true.1 sdSeeds_face8_check s hs)

private theorem sdZeros_face8_check :
    sdZeros.all (fun z => intNonpos (z.getD 8 0)) = true := by
  decide +kernel

/-- All labels declared zero by the local checker have a nonpositive last index. -/
theorem sdZeros_face8 : ∀ z ∈ sdZeros, z.getD 8 0 ≤ 0 :=
  fun z hz => nonpos_of_intNonpos (List.all_eq_true.1 sdZeros_face8_check z hz)

private theorem sdDen_factor8 (d : ℂ) : Poly.eval d sdDen =
    144 * d ^ 2 * (d - 6) ^ 2 * (d - 5) ^ 5 * (d - 4) ^ 4 * (d - 3) ^ 4 *
      (d - 2) ^ 2 * (d - 1) ^ 2 * (2 * d - 9) * (2 * d - 7) ^ 2 * (2 * d - 5) *
      (3 * d - 13) * (3 * d - 11) * (3 * d - 8) * (3 * d - 7) * (3 * d - 4) := by
  simp only [sdDen, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero]
  push_cast
  ring

/-- No irrational dimension is a root of the full certificate denominator. -/
theorem sdDen_ne_of_irr {d : ℂ} (hd : Irr d) : Poly.eval d sdDen ≠ 0 := by
  have hn (a b : ℚ) (ha : a ≠ 0) : (a : ℂ) * d - b ≠ 0 := by
    intro he
    apply hd (b / a)
    push_cast
    apply (eq_div_iff (by exact_mod_cast ha : (a : ℂ) ≠ 0)).2
    simpa only [mul_comm] using sub_eq_zero.mp he
  rw [sdDen_factor8]
  have h0 : d ≠ 0 := by simpa using hd 0
  have hi (b : ℚ) : d - b ≠ 0 := by simpa only [Rat.cast_one, one_mul] using hn 1 b one_ne_zero
  have h2 (b : ℚ) : 2 * d - b ≠ 0 := by
    simpa only [Rat.cast_ofNat] using hn 2 b (by norm_num)
  have h3 (b : ℚ) : 3 * d - b ≠ 0 := by
    simpa only [Rat.cast_ofNat] using hn 3 b (by norm_num)
  simp only [mul_ne_zero_iff]
  repeat' apply And.intro
  · norm_num
  · exact pow_ne_zero _ h0
  · exact pow_ne_zero _ (by exact_mod_cast hi 6)
  · exact pow_ne_zero _ (by exact_mod_cast hi 5)
  · exact pow_ne_zero _ (by exact_mod_cast hi 4)
  · exact pow_ne_zero _ (by exact_mod_cast hi 3)
  · exact pow_ne_zero _ (by exact_mod_cast hi 2)
  · exact pow_ne_zero _ (by exact_mod_cast hi 1)
  · exact_mod_cast h2 9
  · exact pow_ne_zero _ (by exact_mod_cast h2 7)
  · exact_mod_cast h2 5
  · exact_mod_cast h3 13
  · exact_mod_cast h3 11
  · exact_mod_cast h3 8
  · exact_mod_cast h3 7
  · exact_mod_cast h3 4

end QED.ThreeLoopD.SetDCertFull
