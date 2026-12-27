/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedParts
public import QED.FourLoop.SetOneD.Num.TwoRows

/-!
# The rows of the loops with at most one photon

`parts_low`: near `d = 4` the sums `1`, `2` and `3` are the combinations of the masters with the
coefficients `P` of `reduction ρ z`.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The indices of a combination are indices for values at `s`. -/
def Row.low (E : Row) : Bool := E.all fun p => decide (p.1 < restOff)

theorem comb_low {E : Row} (h : E.low = true) (d s : ℝ) :
    (Rel.combOf Rel.sectors false E).val d s = E.val d s (allVal d s) := by
  rw [Comb.val, Rel.combOf, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [allVal, ite_eq_left (of_decide_eq_true (List.all_eq_true.1 h p hp))]
  change _ * _ * Point.val _ d s = _ * (_ * Point.val _ d s)
  ring

/-- The row of the words with one photon and one mass insertion with its denominator. -/
def lowRow1 : List (ℤ × Rcomb) := [(1, ⟨0, 576, [0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1],
  TwoLoop.rowE1⟩)]

/-- The common denominator for the words with one photon and one mass insertion. -/
def lowDen1 : Fc := (18432, [2, 4, 0, 2, 5, 1, 2, 2, 0, 0, 1, 1, 0, 1, 0, 1])

/-- The row of two mass insertions with its denominator. -/
def lowRow2 : List (ℤ × Rcomb) := [(1, ⟨0, 576, [0, 1, 0, 0, 2], TwoLoop.rowE2⟩)]

/-- The common denominator for two mass insertions. -/
def lowDen2 : Fc := (9216, [2, 4, 0, 2, 5, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1])

/-- The row of one mass insertion with its denominator. -/
def lowRow3 : List (ℤ × Rcomb) := [(1, ⟨0, 288, [0, 1, 0, 0, 1], TwoLoop.rowE3⟩)]

/-- The common denominator for one mass insertion. -/
def lowDen3 : Fc := (9216, [2, 4, 0, 2, 4, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1])

/-- The tree of the labels. -/
def lowTree : T := .nd 852121651319 (.nd 508524132215 (.nd 233646225271 (.nd 96207271815 (.nd
  27487790967 (.lf 27487790967 0 0) (.nd 96207271799 (.lf 96207271799 0 0) (.lf 96207271815 0 0)))
  (.nd 96207275895 (.lf 96207275895 0 0) (.nd 164926748535 (.lf 164926748535 0 0) (.lf
  233646225271 0 0)))) (.nd 439804655479 (.nd 233646229367 (.lf 233646229367 0 0) (.nd
  371085178743 (.lf 371085178743 0 0) (.lf 439804655479 0 0))) (.nd 439804659847 (.nd 439804659575
  (.lf 439804659575 0 0) (.lf 439804659847 0 0)) (.nd 439804663671 (.lf 439804663671 0 0) (.lf
  508524132215 0 0))))) (.nd 645963217015 (.nd 645963151223 (.nd 508524136583 (.lf 508524136583 0
  0) (.nd 577243674487 (.lf 577243674487 0 0) (.lf 645963151223 0 0))) (.nd 645963155319 (.lf
  645963155319 0 0) (.nd 645963216759 (.lf 645963216759 0 0) (.lf 645963217015 0 0)))) (.nd
  714682697847 (.nd 645963221111 (.lf 645963221111 0 0) (.nd 714682693751 (.lf 714682693751 0 0)
  (.lf 714682697847 0 0))) (.nd 852121581431 (.nd 714682759287 (.lf 714682759287 0 0) (.lf
  852121581431 0 0)) (.nd 852121646967 (.lf 852121646967 0 0) (.lf 852121651319 0 0)))))) (.nd
  1745475827575 (.nd 1126999623543 (.nd 1058280081271 (.nd 1058280011639 (.lf 1058280011639 0 0)
  (.nd 1058280077175 (.lf 1058280077175 0 0) (.lf 1058280081271 0 0))) (.nd 1126999558007 (.lf
  1126999558007 0 0) (.nd 1126999562103 (.lf 1126999562103 0 0) (.lf 1126999623543 0 0)))) (.nd
  1333157988215 (.nd 1264438441847 (.lf 1264438441847 0 0) (.nd 1333157918583 (.lf 1333157918583 0
  0) (.lf 1333157988215 0 0))) (.nd 1401879558007 (.nd 1401878443895 (.lf 1401878443895 0 0) (.lf
  1401879558007 0 0)) (.nd 1470599034743 (.lf 1470599034743 0 0) (.lf 1745475827575 0 0))))) (.nd
  2363984672631 (.nd 2020353734519 (.nd 1745475831671 (.lf 1745475831671 0 0) (.nd 1745476876151
  (.lf 1745476876151 0 0) (.lf 2020353734519 0 0))) (.nd 2020354783095 (.lf 2020354783095 0 0)
  (.nd 2226513213303 (.lf 2226513213303 0 0) (.lf 2363984672631 0 0)))) (.nd 2501406852983 (.nd
  2501406848887 (.lf 2501406848887 0 0) (.nd 2501406849143 (.lf 2501406849143 0 0) (.lf
  2501406852983 0 0))) (.nd 2570126325623 (.nd 2501423626103 (.lf 2501423626103 0 0) (.lf
  2570126325623 0 0)) (.nd 2570126329719 (.lf 2570126329719 0 0) (.lf 2707565279095 0 0))))))

theorem lowRow1_check : linK 106 25 lowTree fac₂ (partItems lowDen1 1 lowRow1) = true := by
  decide +kernel

theorem lowRow1_ok : (partOk lowDen1 1 lowRow1 && Row.low TwoLoop.rowE1 &&
    facK TwoLoop.rowQ1 576 [0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1]) = true := by decide +kernel

theorem lowRow2_check : linK 106 25 lowTree fac₂ (partItems lowDen2 2 lowRow2) = true := by
  decide +kernel

theorem lowRow2_ok : (partOk lowDen2 2 lowRow2 && Row.low TwoLoop.rowE2 &&
    facK TwoLoop.rowQ2 576 [0, 1, 0, 0, 2]) = true := by decide +kernel

theorem lowRow3_check : linK 106 25 lowTree fac₂ (partItems lowDen3 3 lowRow3) = true := by
  decide +kernel

theorem lowRow3_ok : (partOk lowDen3 3 lowRow3 && Row.low TwoLoop.rowE3 &&
    facK TwoLoop.rowQ3 288 [0, 1, 0, 0, 1]) = true := by decide +kernel

/-- One row, given as a combination of the old labels with a denominator. -/
theorem low_row (ρ : ℝ → ℝ) (z : ℝ) {W D : ℕ} {T : T} {q : Fc} {c : ℤ} {x : List ℕ} {E : Row}
    {Q : List (ℕ × ℕ × ℤ)} (w : Fin 4)
    (hc : linK W D T fac₂ (partItems q w [(1, ⟨0, c, x, E⟩)]) = true)
    (hk : (partOk q w [(1, ⟨0, c, x, E⟩)] && E.low && facK Q c x) = true) (hq : q.1 ≠ 0) {F : ℝ}
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (h1 : ∀ f ∈ fac₂, pv f (d - 4) s ≠ 0)
    (h : evL Q d s * F = (Rel.combOf Rel.sectors false E).val d s) :
    F = ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hk
  have hq' : q.val d s ≠ 0 := mul_ne_zero (by exact_mod_cast hq) (mon_ne h1 _)
  rw [← part_row ρ z w hc hk.1.1 hd hs hq']
  have h2 : Fc.val (c, x) d s = evL Q d s := (facK_ok hk.2 d s).symm
  have h3 := Fc.cut_mul (List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hk.1.1).1 _
    (List.mem_singleton.2 rfl)) d s
  have h4 : Fc.val (c, x) d s ≠ 0 := fun h => hq' (by rw [← h3]; exact mul_eq_zero_of_right _ h)
  have h5 : rowsVal [(1, ⟨0, c, x, E⟩)] d s = E.val d s (allVal d s) / Fc.val (c, x) d s := by
    simp [rowsVal, Rcomb.den]
  rw [h5, eq_div_iff h4, h2, mul_comm, h, comb_low hk.1.2]

/-- **The rows `1`, `2` and `3`** of the four sums. -/
theorem parts_low (ρ : ℝ → ℝ) (z : ℝ) : Near fun d s => ∀ w : Fin 4, w ≠ 0 →
    bareLoop oneTableD d s w =
      ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s := by
  refine (near_dims.and near_fac₂).mono fun d s ⟨⟨hd, hs⟩, h1⟩ => ?_
  intro w hw
  have h := TwoLoop.row_eq w hw d hd s hs
  fin_cases w
  · exact absurd rfl hw
  · exact low_row ρ z 1 lowRow1_check lowRow1_ok (by decide) hd hs h1 h
  · exact low_row ρ z 2 lowRow2_check lowRow2_ok (by decide) hd hs h1 h
  · exact low_row ρ z 3 lowRow3_check lowRow3_ok (by decide) hd hs h1 h

end QED.FourLoop.QuenchedLoop.Num.Red
