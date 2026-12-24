/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product majorants for the change of the damping of a block

Family-independent estimates. `N` is the sum of the parameters of a block, `π` the product of their
ratios to `N`.

* `shpPhi c t = t⁻¹ (min t t⁻¹) ^ c` is integrable on the half line for `0 < c`, and so is the
  product of such functions on the orthant (`integrableOn_shpPhi_prod`).
* `shp_exp_sub_le`: two exponentials whose exponents lie between `N π ^ 2` and `N` differ by at most
  `3 (min N N⁻¹) ^ δ π ^ (-2 δ)`. This is the gain at both ends of the scale of the block.
* `shp_rpow_le`: the effect of a small change of the power of the Symanzik polynomial.
* `shp_outer_le`: the bound of the one-loop block that remains.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE.SetEShp

/-- The function of one variable of the product majorants. -/
@[expose] noncomputable def shpPhi (c t : ℝ) : ℝ := t⁻¹ * (min t t⁻¹) ^ c

theorem integrableOn_shpPhi {c : ℝ} (hc : 0 < c) : IntegrableOn (shpPhi c) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun t : ℝ => t ^ (c - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    have h1 : t ≤ t⁻¹ := ht.2.trans ((one_le_inv₀ ht.1).2 ht.2)
    simp only [shpPhi, min_eq_left h1]
    rw [Real.rpow_sub_one ht.1.ne']; ring
  · refine (integrableOn_Ioi_rpow_of_lt (a := -1 - c) (by linarith) one_pos).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := ht
    have h0 : 0 < t := one_pos.trans ht1
    have h1 : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht1.le).trans ht1.le
    simp only [shpPhi, min_eq_right h1]
    rw [Real.inv_rpow h0.le, sub_eq_add_neg, Real.rpow_add h0, Real.rpow_neg_one,
      Real.rpow_neg h0.le]

/-- A product of the functions `shpPhi c` is integrable on the orthant. -/
theorem integrableOn_shpPhi_prod {n : ℕ} {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun α : Fin n → ℝ => ∏ i, shpPhi c (α i)) {α | ∀ i, 0 < α i} := by
  have e : {α : Fin n → ℝ | ∀ i, 0 < α i} = univ.pi fun _ => Ioi 0 := by ext; simp
  rw [e, IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => integrableOn_shpPhi hc

theorem shp_min_pos {N : ℝ} (hN : 0 < N) : 0 < min N N⁻¹ := lt_min hN (inv_pos.2 hN)

theorem shp_min_le_one (N : ℝ) : min N N⁻¹ ≤ 1 := by
  rcases le_total N 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)

/-- The two-sided decay of one parameter, from its ratio to the scale and the scale. -/
theorem shp_ratio_le {a N : ℝ} (ha : 0 < a) (h : a ≤ N) :
    a / N * min N N⁻¹ ≤ min a a⁻¹ := by
  have hN := ha.trans_le h
  refine le_min ?_ ?_
  · calc a / N * min N N⁻¹ ≤ a / N * N := by gcongr; exact min_le_left _ _
      _ = a := by field_simp
  · calc a / N * min N N⁻¹ ≤ 1 * N⁻¹ := by
          gcongr
          · exact (div_le_one hN).2 h
          · exact min_le_right _ _
      _ ≤ a⁻¹ := by rw [one_mul]; exact inv_anti₀ ha h

theorem shp_exp_neg_le {u s : ℝ} (hu : 0 < u) (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    Real.exp (-u) ≤ 3 * u ^ (-s) := by
  have h1 : u ^ s ≤ 3 * Real.exp u := by
    have e1 : 1 ≤ Real.exp u := Real.one_le_exp hu.le
    rcases le_total u 1 with h | h
    · linarith [Real.rpow_le_one hu.le h h0]
    · have := Real.rpow_le_rpow_of_exponent_le h h2
      rw [Real.rpow_two] at this
      linarith [Real.quadratic_le_exp_of_nonneg hu.le]
  have hp := Real.rpow_pos_of_pos hu s
  rw [Real.exp_neg, Real.rpow_neg hu.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos u) hp]
  linarith

/-- **The gain from the difference of two dampings.** -/
theorem shp_exp_sub_le {N π G S δ : ℝ} (hN : 0 < N) (hπ : 0 < π) (h1 : π ≤ 1)
    (hG : N * π ^ 2 ≤ G) (hG' : G ≤ N) (hS : N * π ^ 2 ≤ S) (hS' : S ≤ N) (h0 : 0 ≤ δ)
    (hδ : δ ≤ 1) :
    |Real.exp (-G) - Real.exp (-S)| ≤ 3 * ((min N N⁻¹) ^ δ * π ^ (-(2 * δ))) := by
  have hp : 0 < N * π ^ 2 := by positivity
  have hπ' : 1 ≤ π ^ (-(2 * δ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hπ h1 (by linarith)
  rcases le_total N 1 with h | h
  · rw [min_eq_left (h.trans ((one_le_inv₀ hN).2 h))]
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N → |Real.exp (-a) - Real.exp (-b)| ≤ N := by
      intro a b ha hab hb
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
      have e : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      have l := Real.add_one_le_exp (-(b - a))
      have l1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have l0 := Real.exp_pos (-a)
      rw [e]; nlinarith
    have hd : |Real.exp (-G) - Real.exp (-S)| ≤ N := by
      rcases le_total G S with g | g
      · exact key _ _ (hp.le.trans hG) g hS'
      · rw [abs_sub_comm]; exact key _ _ (hp.le.trans hS) g hG'
    have hr : N ≤ N ^ δ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hN h hδ
    have hq := Real.rpow_pos_of_pos hN δ
    nlinarith [mul_le_mul_of_nonneg_left hπ' hq.le]
  · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
    have a1 : Real.exp (-G) ≤ Real.exp (-(N * π ^ 2)) := Real.exp_le_exp.2 (by linarith)
    have a2 : Real.exp (-S) ≤ Real.exp (-(N * π ^ 2)) := Real.exp_le_exp.2 (by linarith)
    have a3 : |Real.exp (-G) - Real.exp (-S)| ≤ Real.exp (-(N * π ^ 2)) :=
      abs_le.2 ⟨by linarith [Real.exp_pos (-G)], by linarith [Real.exp_pos (-S)]⟩
    refine (a3.trans (shp_exp_neg_le hp h0 (by linarith))).trans_eq ?_
    rw [Real.mul_rpow hN.le (by positivity), ← Real.rpow_natCast π 2, ← Real.rpow_mul hπ.le,
      Real.inv_rpow hN.le, Real.rpow_neg hN.le]
    congr 3
    push_cast; ring

/-- **A small change of the power** of a quantity between `N ^ 2 π` and `N ^ 2`. -/
theorem shp_rpow_le {N π U e η : ℝ} (hN : 0 < N) (hπ : 0 < π) (h1 : π ≤ 1)
    (hU : N ^ 2 * π ≤ U) (hU' : U ≤ N ^ 2) (he : |e| ≤ η) :
    U ^ e ≤ (min N N⁻¹) ^ (-(2 * η)) * π ^ (-η) := by
  have hm := shp_min_pos hN
  have hm1 := shp_min_le_one N
  have hp : 0 < N ^ 2 * π := by positivity
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have hs : (N ^ 2) ^ e ≤ (min N N⁻¹) ^ (-(2 * η)) := by
    have e0 : (N ^ 2) ^ e = N ^ (2 * e) := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]; norm_num
    rw [e0]
    rcases le_total 0 e with h | h
    · calc N ^ (2 * e) = (N⁻¹) ^ (-(2 * e)) := by
            rw [Real.inv_rpow hN.le, Real.rpow_neg hN.le, inv_inv]
        _ ≤ (min N N⁻¹) ^ (-(2 * e)) :=
            Real.rpow_le_rpow_of_nonpos hm (min_le_right _ _) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)
    · calc N ^ (2 * e) ≤ (min N N⁻¹) ^ (2 * e) :=
            Real.rpow_le_rpow_of_nonpos hm (min_le_left _ _) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)
  have hq : 1 ≤ π ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hπ h1 (by linarith [abs_nonneg e])
  have hs0 : 0 < (N ^ 2) ^ e := Real.rpow_pos_of_pos (by positivity) e
  rcases le_total 0 e with h | h
  · calc U ^ e ≤ (N ^ 2) ^ e := Real.rpow_le_rpow (hp.le.trans hU) hU' h
      _ = (N ^ 2) ^ e * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hs hq zero_le_one (hs0.le.trans hs)
  · calc U ^ e ≤ (N ^ 2 * π) ^ e := Real.rpow_le_rpow_of_nonpos hp hU h
      _ = (N ^ 2) ^ e * π ^ e := Real.mul_rpow (by positivity) hπ.le
      _ ≤ _ := mul_le_mul hs (Real.rpow_le_rpow_of_exponent_ge hπ h1 (by linarith))
          (Real.rpow_nonneg hπ.le _) (hs0.le.trans hs)

/-- **The remaining one-loop block** `{a, b}`, with the photon `a` and the electron `b`. -/
theorem shp_outer_le {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : |e| ≤ 1 / 96) :
    a * b ^ 2 * (a + b) ^ (-2 + e) * (b / (a + b)) * Real.exp (-(b ^ 2 / (a + b))) ≤
      3 * (a / (a + b) * (b / (a + b)) * (min (a + b) (a + b)⁻¹) ^ 2) ^ (1 / 288 : ℝ) := by
  obtain ⟨he1, he2⟩ := abs_le.1 he
  obtain ⟨A, hA⟩ : ∃ A, A = a + b := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = a / A := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = b / A := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hz0 : 0 < z := by rw [hz]; positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hA0]; linarith
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hA0]; linarith
  have ea : a = r * A := by rw [hr]; field_simp
  have eb : b = z * A := by rw [hz]; field_simp
  have hm := shp_min_pos hA0
  rw [← hA, ← hr, ← hz]
  have e1 : b ^ 2 / A = A * z ^ 2 := by rw [eb]; field_simp
  have e2 : a * b ^ 2 * A ^ (-2 + e) * z = r * z ^ 3 * A ^ (1 + e) := by
    have : A ^ (1 + e) = A ^ 3 * A ^ (-2 + e) := by
      rw [← Real.rpow_natCast A 3, ← Real.rpow_add hA0]; congr 1; push_cast; ring
    rw [this, ea, eb]; ring
  rw [e1, e2, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (min A A⁻¹) 2,
    ← Real.rpow_mul hm.le]
  have hrz1 : r * z ≤ 1 := by nlinarith
  have hrz : r * z ≤ (r * z) ^ (1 / 288 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (mul_pos hr0 hz0) hrz1
      (by norm_num : (1 / 288 : ℝ) ≤ 1)
  have hx1 : Real.exp (-(A * z ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < A * z ^ 2 := by positivity
    linarith)
  rcases le_total A 1 with h | h
  · rw [min_eq_left (h.trans ((one_le_inv₀ hA0).2 h))]
    have h3 : A ^ (1 + e) ≤ A ^ ((1 / 288 : ℝ) * 0 + (2 : ℕ) * (1 / 288 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hA0 h (by norm_num; linarith)
    rw [mul_zero, zero_add] at h3
    have h4 : r * z ^ 3 ≤ r * z := by
      have : z ^ 3 ≤ z := by simpa using pow_le_pow_of_le_one hz0.le hz1 (by norm_num : 1 ≤ 3)
      gcongr
    have p1 := Real.rpow_pos_of_pos hA0 (1 + e)
    have p2 := Real.rpow_pos_of_pos (mul_pos hr0 hz0) (1 / 288 : ℝ)
    calc r * z ^ 3 * A ^ (1 + e) * Real.exp (-(A * z ^ 2))
        ≤ (r * z) ^ (1 / 288 : ℝ) * A ^ ((2 : ℕ) * (1 / 288 : ℝ)) * 1 := by
          gcongr; exact h4.trans hrz
      _ ≤ _ := by
          have := mul_pos p2 (Real.rpow_pos_of_pos hA0 ((2 : ℕ) * (1 / 288 : ℝ)))
          linarith
  · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
    have hx := shp_exp_neg_le (s := 5 / 4) (by positivity : 0 < A * z ^ 2) (by norm_num)
      (by norm_num)
    have e3 : (A * z ^ 2) ^ (-(5 / 4) : ℝ) = A ^ (-(5 / 4) : ℝ) * z ^ (-(5 / 2) : ℝ) := by
      rw [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_natCast z 2, ← Real.rpow_mul hz0.le]
      norm_num
    have e4 : z ^ 3 * z ^ (-(5 / 2) : ℝ) = z ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast z 3, ← Real.rpow_add hz0]; norm_num
    have e5 : A ^ (1 + e) * A ^ (-(5 / 4) : ℝ) = A ^ (-(1 / 4) + e) := by
      rw [← Real.rpow_add hA0]; congr 1; ring
    have e6 : (A⁻¹) ^ ((2 : ℕ) * (1 / 288 : ℝ)) = A ^ (-(1 / 144) : ℝ) := by
      rw [Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le]; norm_num
    have h5 : A ^ (-(1 / 4) + e) ≤ A ^ (-(1 / 144) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h6 : r * z ^ (1 / 2 : ℝ) ≤ (r * z) ^ (1 / 288 : ℝ) := by
      rw [Real.mul_rpow hr0.le hz0.le]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by norm_num))
        (Real.rpow_nonneg hz0.le _) (Real.rpow_nonneg hr0.le _)
      simpa using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num : (1 / 288 : ℝ) ≤ 1)
    have p1 := Real.rpow_pos_of_pos hA0 (1 + e)
    rw [e6]
    calc r * z ^ 3 * A ^ (1 + e) * Real.exp (-(A * z ^ 2))
        ≤ r * z ^ 3 * A ^ (1 + e) * (3 * (A * z ^ 2) ^ (-(5 / 4) : ℝ)) := by gcongr
      _ = 3 * (r * (z ^ 3 * z ^ (-(5 / 2) : ℝ)) * (A ^ (1 + e) * A ^ (-(5 / 4) : ℝ))) := by
          rw [e3]; ring
      _ = 3 * (r * z ^ (1 / 2 : ℝ) * A ^ (-(1 / 4) + e)) := by rw [e4, e5]
      _ ≤ _ := by gcongr

end QED.ThreeLoopE.SetEShp
