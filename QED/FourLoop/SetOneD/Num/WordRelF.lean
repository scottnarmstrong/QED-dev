/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Factor
public import QED.FourLoop.SetOneD.Num.WordRel

/-!
# Reductions of words with common factors

`WordData.reductionF`: a reduction of a word from the check `checkF`, where the multipliers are
stored without their common factors. The conclusion is that of `WordData.reduction`.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.Algebra.CompactCert QED.ThreeLoopE.ThmR
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

open Rel

namespace WordData

variable (W : WordData)

variable {W} in
/-- **A checked reduction of a word**: `16 q` times the function `H` is the combination `E` of
values of labels of the 44 sectors. The check has groups of steps. -/
theorem reductionF {r : Route} {κ : ℕ} (h : W.redOK r κ = true) {D₀ : ℤ} {A₀ : List (List ℤ)}
    (h₀ : (toSec W.loop).ok W.loop.loops D₀ A₀ = true) {j : ℕ} (hj : j < sectors.length)
    (hG : prob.Fams j) (h₁ : W.loop.likeOK (sectors.getD j ⟨0, [], []⟩) = true) {B D A : ℕ}
    {T : T} {q : List (ℕ × ℕ × ℤ)} {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Grp prob)}
    (hE : ∀ p ∈ E, Proper sectors p.1) (hc : checkF B D A T κ q (W.redTerms r) E l = true)
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    16 * evL q d s * W.top.val d s = (combOf sectors false E).val d s := by
  have hP := prob_good hd hs
  have h' := h
  simp only [redOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩ := h'
  have hF : (more W.loop).Fine d s 44 := by
    refine fine_of_sector more_last h5 hP.pos h₀ hs.le (by rw [more_sq]; exact hs.le) ?_
    rw [more_sq]
    exact Sector.valued_of_fams hj hG h₁ (irr_of_mem hd) (.inl hs)
  have h1 := checkF_sound hP hc
  have h2 : ((W.redTerms r).map fun p => evL p.1 (d : ℂ) (s : ℂ) * prodVal prob d s p.2 κ).sum =
      ((16 * (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum : ℝ) : ℂ) := by
    rw [redTerms, List.map_map, ← List.sum_map_mul_left, ← WordData.ofReal_list_sum]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have h8 := h7 t ht
    have h9 : (2 : ℝ) ^ (4 - t.1.sum) * 2 ^ t.1.sum = 16 := by
      rw [← pow_add, Nat.sub_add_cancel h8.1.1.1.1.2]; norm_num
    simp only [Function.comp_apply]
    rw [term_eq h hP.pos hF (hP.fine _ h3) ht, evL_cast, evL_monos h8.1.1.1.2,
      ← Complex.ofReal_mul]
    congr 1
    push_cast
    linear_combination coefAt t.2 d s * (W.labelAt t.1).val d s * h9
  have h4 : (E.map fun p => evL p.2 (d : ℂ) (s : ℂ) * prob.value d s p.1).sum =
      (((E.map fun p => evL p.2 d s * 2 ^ deg (unpack sectors p.1) *
        (unpack sectors p.1).val d s).sum : ℝ) : ℂ) := by
    rw [← WordData.ofReal_list_sum]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [value_eq same_sectors (hE p hp) hP.pos (hP.fine _ (hE p hp).1), prob_sq, evL_cast]
    push_cast
    ring
  rw [h2, h4, evL_cast, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  have h10 : W.top.val d s = (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum /
      loopGamma d ^ 3 := by
    rw [Comb.val, top, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, Point.val, labelAt, h5]
    simp only [Bool.false_eq_true, ite_false]
    ring
  have h11 : (combOf sectors false E).val d s = (E.map fun p => evL p.2 d s *
      2 ^ deg (unpack sectors p.1) * (unpack sectors p.1).val d s).sum / loopGamma d ^ 3 := by
    rw [Comb.val, combOf, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h4 : (unpack sectors p.1).sector.loops = 3 := (same_sectors.sec (hE p hp).1).2
    simp only [Function.comp_apply, Point.val]
    rw [h4]
    simp only [Bool.false_eq_true, ite_false]
    ring
  rw [h10, h11, ← h1]
  ring

end WordData

end QED.FourLoop.QuenchedLoop.Num
