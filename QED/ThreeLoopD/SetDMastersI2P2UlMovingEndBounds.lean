/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingConnection
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Full-interval bounds for the moving-letter integrands

With an integrable first letter, the parameter derivative
can be taken over the full angular interval.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

/-- Symmetric endpoint majorant on the full angular interval. -/
@[expose] noncomputable def i2P2Ul_moveRootDom (v : ℝ) : ℝ := 1/sqrt v+1/sqrt (1-v)

theorem integrableOn_i2P2Ul_moveRootDom : IntegrableOn i2P2Ul_moveRootDom (Ioo 0 1) := by
  have hi : IntervalIntegrable (fun v : ℝ => v^(-(1/2):ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hj : IntervalIntegrable (fun v : ℝ => (1-v)^(-(1/2):ℝ)) volume 0 1 := by
    simpa using (hi.comp_sub_left 1).symm
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (hi.add hj)
  refine h.congr_fun (fun v hv => ?_) measurableSet_Ioo
  dsimp only [Pi.add_apply, i2P2Ul_moveRootDom]
  rw [rpow_neg hv.1.le, rpow_neg (sub_nonneg.mpr hv.2.le), ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    one_div, one_div]

private theorem i2P2Ul_moveRootDom_left {v : ℝ} : 1/sqrt v ≤ i2P2Ul_moveRootDom v :=
  le_add_of_nonneg_right (one_div_nonneg.mpr (sqrt_nonneg _))

private theorem i2P2Ul_moveRootDom_right {v : ℝ} : 1/sqrt (1-v) ≤ i2P2Ul_moveRootDom v :=
  le_add_of_nonneg_left (one_div_nonneg.mpr (sqrt_nonneg _))

theorem i2P2Ul_moveP_le_rootDom {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveP v ≤ i2P2Ul_moveRootDom v := by
  unfold i2P2Ul_moveP
  exact (div_le_div_of_nonneg_right ((sqrt_le_one).2 hv.2.le) (sqrt_nonneg _)).trans
    i2P2Ul_moveRootDom_right

private theorem i2P2Ul_moveRootDom_nonneg {v : ℝ} : 0 ≤ i2P2Ul_moveRootDom v :=
  (one_div_nonneg.mpr (sqrt_nonneg v)).trans i2P2Ul_moveRootDom_left

theorem i2P2Ul_moveP_div_le_rootDom {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    (1/v)*i2P2Ul_moveP v ≤ 2*i2P2Ul_moveRootDom v := by
  have h0 := sqrt_pos.2 hv.1
  have h1 := sqrt_pos.2 (sub_pos.mpr hv.2)
  have he : (1/v)*i2P2Ul_moveP v = (1/sqrt v)*(1/sqrt (1-v)) := by
    let a := sqrt v
    let b := sqrt (1-v)
    change (1/v)*(a/b) = (1/a)*(1/b)
    have ea : a^2 = v := sq_sqrt hv.1.le
    rw [← ea]
    field_simp [show a ≠ 0 from h0.ne',show b ≠ 0 from h1.ne']
  have hb (x : ℝ) (hx : 1/2 ≤ x) : 1/sqrt x ≤ 2 := by
    have hh : 0 < sqrt x := sqrt_pos.2 (by linarith)
    apply (div_le_iff₀ hh).2
    have ha := sq_sqrt (show 0 ≤ x by linarith)
    by_contra! h
    nlinarith [mul_pos hh (show 0 < 1/2-sqrt x by linarith)]
  rw [he]
  rcases le_total v (1/2) with h | h
  · have hh := hb (1-v) (by linarith)
    exact (mul_le_mul_of_nonneg_left hh (one_div_nonneg.mpr h0.le)).trans
      ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left i2P2Ul_moveRootDom_left two_pos.le))
  · have hh := hb v h
    exact (mul_le_mul_of_nonneg_right hh (one_div_nonneg.mpr h1.le)).trans
      (mul_le_mul_of_nonneg_left i2P2Ul_moveRootDom_right two_pos.le)

theorem i2P2Ul_moveG_le_rootDom {c : ℝ} (hc : 0 < c) (w : List I2UlLetter) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveRootDom v := by
  cases hZ : i2P2Ul_moveZero w
  case true =>
    obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_zeroWord_bound w hZ
    exact ⟨C,hC,fun t _ v hv => (h t v hv).trans
      (mul_le_mul_of_nonneg_left i2P2Ul_moveRootDom_left hC)⟩
  case false =>
    obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_bound hc hZ
    exact ⟨C,hC,fun t ht v hv => (h t ht v hv).trans
      (mul_le_mul_of_nonneg_left (i2P2Ul_moveP_le_rootDom hv) hC)⟩

private theorem i2P2Ul_end_ext_bound {a : I2UlLetter} (ha : a ≠ .zero) (ha' : a ≠ .one)
    {c t v : ℝ} (hc : 0 < c) (ht : t ∈ Ioo c 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    |i2P2Ul_moveKer a t v| ≤ 2/c^2 := by
  have ht0 := hc.trans ht.1
  have h := i2P2Ul_moveKer_ext_bound ha ha' ⟨ht0,ht.2⟩ ⟨hv.1.le,hv.2.le⟩
  refine h.trans ((div_le_div_of_nonneg_right
    (show 2*(1-t) ≤ 2 by linarith) (sq_nonneg t)).trans ?_)
  exact div_le_div_of_nonneg_left two_pos.le (sq_pos_of_pos hc)
    (pow_le_pow_left₀ hc.le ht.1.le 2)

private theorem i2P2Ul_move_end_bound_G {c : ℝ} (hc : 0 < c) {a : I2UlLetter}
    (ha : a ≠ .one) (w : List I2UlLetter) (hw : i2P2Ul_moveZero (a::w) = false) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKer a t v*i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveRootDom v := by
  by_cases ha' : a = .zero
  · subst a
    have hz : i2P2Ul_moveZero w = false := by simpa [i2P2Ul_moveZero] using hw
    obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_bound hc hz
    refine ⟨2*C,by positivity,fun t ht v hv => ?_⟩
    rw [abs_mul,i2P2Ul_moveKer_fixed.1,abs_of_pos (one_div_pos.mpr hv.1)]
    calc
      _ ≤ (1/v)*(C*i2P2Ul_moveP v) :=
        mul_le_mul_of_nonneg_left (h t ht v hv) (one_div_nonneg.mpr hv.1.le)
      _ = C*((1/v)*i2P2Ul_moveP v) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (i2P2Ul_moveP_div_le_rootDom hv) hC).trans_eq
        (by ring)
  obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_le_rootDom hc w
  refine ⟨2/c^2*C,by positivity,fun t ht v hv => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (i2P2Ul_end_ext_bound ha' ha hc ht hv) (h t ht v hv) (abs_nonneg _)
    (div_nonneg two_pos.le (sq_nonneg _))

theorem i2P2Ul_move_end_bounds {c d : ℝ} (hc : 0 < c) (hd : d < 1)
    {a : I2UlLetter} (ha : a ≠ .one) (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero (a::w) = false) :
    (∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKer a t v*i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveRootDom v) ∧
    (∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v+
        i2P2Ul_moveKer a t v*i2P2Ul_moveT w t v| ≤ C*i2P2Ul_moveRootDom v) := by
  obtain ⟨C,hC,h⟩ := i2P2Ul_move_end_bound_G hc ha w hw
  refine ⟨⟨C,hC,fun t ht => h t ⟨ht.1,ht.2.trans hd⟩⟩,?_⟩
  obtain ⟨D,hD,hT⟩ := i2P2Ul_moveT_bound hc hd w
  by_cases ha' : a = .zero
  · subst a
    refine ⟨2*D,by positivity,fun t ht v hv => ?_⟩
    simp only [i2P2Ul_moveKerDeriv,i2P2Ul_letterDeriv,zero_mul,zero_add,abs_mul,
      i2P2Ul_moveKer_fixed.1,abs_of_pos (one_div_pos.mpr hv.1)]
    calc
      _ ≤ (1/v)*(D*i2P2Ul_moveP v) :=
        mul_le_mul_of_nonneg_left (hT t ht v hv) (one_div_nonneg.mpr hv.1.le)
      _ = D*((1/v)*i2P2Ul_moveP v) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (i2P2Ul_moveP_div_le_rootDom hv) hD).trans_eq
        (by ring)
  obtain ⟨A,hA,hK⟩ := i2P2Ul_moveKerDeriv_uniform a hc hd
  obtain ⟨B,hB,hG⟩ := i2P2Ul_moveG_le_rootDom hc w
  refine ⟨A*B+2/c^2*D,by positivity,fun t ht v hv => ?_⟩
  have h' : t ∈ Ioo c 1 := ⟨ht.1,ht.2.trans hd⟩
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add
    (mul_le_mul (hK t ht v hv) (hG t h' v hv) (abs_nonneg _) hA)
    (mul_le_mul (i2P2Ul_end_ext_bound ha' ha hc h' hv)
      ((hT t ht v hv).trans (mul_le_mul_of_nonneg_left (i2P2Ul_moveP_le_rootDom hv) hD))
      (abs_nonneg _) (div_nonneg two_pos.le (sq_nonneg _)))

end QED.ThreeLoopD
