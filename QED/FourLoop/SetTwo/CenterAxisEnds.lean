/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndEndpoints.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicEnds
import Mathlib.Tactic.FinCases

/-!
# Signed leading tails for self-energy and corner terms
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open QED.TwoLoop.UnitSCLimit
open Cubic (sqrt_sq_add_mul_le ladderMass_bounds selfK_coeff_bounds)

theorem abs_self_radial_tail_sub_le {T Y x : ℝ} (la : ℝ)
    (hrd : Ready T ψ) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let d := 1 - Y
    let c := Y * d
    let h := ladderInnerMass 1 la x / x
    let A := (Y ^ 2 + c * h) / d
    let W := (selfK1 Y x + selfK2 Y x / h) / h
    |W * (photonTail ψ A - photonTail ψ 0)| ≤
      14 / (√d * √T) := by
  intro d c h A W
  have hd : 0 < d := sub_pos.mpr hY.2
  have hd' := Real.sqrt_pos.2 hd
  have hc : 0 < c := mul_pos hY.1 hd
  obtain ⟨hhx, hroot⟩ := ladderMass_bounds la hx
  change x ≤ h at hhx
  change x ≤ √h at hroot
  have hh := hx.1.trans_le hhx
  have hh' := Real.sqrt_pos.2 hh
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨hk₁, hk₂⟩ := selfK_coeff_bounds hY hx
  have hx' := sub_nonneg.mpr hx.2.le
  have hW : |W| ≤ 7 / 2 * (x / h) := by
    dsimp only [W]
    rw [abs_div, abs_of_pos hh]
    apply (div_le_iff₀ hh).2
    have h2 : |selfK2 Y x / h| ≤ x * (1 - x) := by
      rw [abs_div, abs_of_pos hh]
      apply (div_le_iff₀ hh).2
      refine hk₂.trans ?_
      calc
        x ^ 2 * (1 - x) = (x * (1 - x)) * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hhx (mul_nonneg hx.1.le hx')
    have hsum := (abs_add_le (selfK1 Y x) (selfK2 Y x / h)).trans (add_le_add hk₁ h2)
    have hs : x * (1 - x) ≤ x := mul_le_of_le_one_right hx.1.le (by linarith only [hx.1])
    rw [mul_assoc, div_mul_cancel₀ _ hh.ne']
    linarith only [hsum, hs, show 5 / 2 * x * (1 - x) = 5 / 2 * (x * (1 - x)) by ring]
  have hA' : √A ≤ (Y + √c * √h) / √d := by
    rw [show √A = √(Y ^ 2 + c * h) / √d by exact Real.sqrt_div (by positivity) d]
    exact div_le_div_of_nonneg_right (sqrt_sq_add_mul_le hY.1.le hc.le hh.le) hd'.le
  have hc' : √c ≤ 1 := by
    have hd₁ : d ≤ 1 := sub_le_self _ hY.1.le
    have hle : c ≤ 1 := by
      change Y * d ≤ 1
      exact (mul_le_of_le_one_right hY.1.le hd₁).trans hY.2.le
    simpa using Real.sqrt_le_sqrt hle
  have hterm : x / h * (Y + √c * √h) ≤ 2 := by
    have e : x / h * (Y + √c * √h) = (x / h) * Y + (x / √h) * √c := by
      field_simp [hh.ne', hh'.ne']
      linear_combination x * √c * Real.sq_sqrt hh.le
    rw [e]
    have h₁ : x / h * Y ≤ 1 :=
      (mul_le_of_le_one_left hY.1.le ((div_le_one hh).2 hhx)).trans hY.2.le
    have h₂ : x / √h * √c ≤ 1 :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) ((div_le_one hh').2 hroot)).trans hc'
    linarith only [h₁, h₂]
  refine (tail_weight hrd hA).trans ?_
  have hprod : |W| * √A ≤ 7 / √d := calc
    _ ≤ (7 / 2 * (x / h)) * ((Y + √c * √h) / √d) :=
      mul_le_mul hW hA' (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (div_nonneg hx.1.le hh.le))
    _ = (7 / 2 * (x / h * (Y + √c * √h))) / √d := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (by
        have H := mul_le_mul_of_nonneg_left hterm (by norm_num : 0 ≤ (7 / 2 : ℝ))
        exact H.trans_eq (by norm_num)) hd'.le
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num))
    (Real.sqrt_nonneg T)).trans_eq (by ring)

/-- The centered leading corner master, with a bound uniform in the outer photon mass. -/
theorem abs_corner_radial_tail_sub_le {T y3 y4 x : ℝ} (la : ℝ)
    (hrd : Ready T ψ)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) :
    let d := 1 - (y3 + y4)
    let h := ladderInnerMass 1 la x / x
    let β := betaG (cornerG y3 y4) (y3 * y4) x
    let A := (cornerMass la 0 y3 y4 + β * h) / d
    let W := cornerC0 x / h
    |W * (photonTail ψ A - photonTail ψ 0)| ≤
      2 / (√d * √T) := by
  intro d h β A W
  have hd : 0 < d := sub_pos.mpr hY
  have hd' := Real.sqrt_pos.2 hd
  have hxpos := hx.1
  have hx' := sub_pos.mpr hx.2
  obtain ⟨hhx, hroot⟩ := ladderMass_bounds la hx
  change x ≤ h at hhx
  change x ≤ √h at hroot
  have hh := hx.1.trans_le hhx
  have hh' := Real.sqrt_pos.2 hh
  have hb : 0 ≤ β := (mul_pos h3 (by linarith : 0 < 1 - y3 - y4)).le.trans (le_max_left _ _)
  have hA0 : 0 ≤ cornerMass la 0 y3 y4 + β * h := corner_radial_endpoint_nonneg h3 h4 hY hx
  have hA : 0 ≤ A := div_nonneg hA0 hd.le
  have hW : 0 ≤ W := by
    dsimp only [W, cornerC0]
    positivity
  have hA' : √A ≤ (y3 + y4 + √β * √h) / √d := by
    rw [show √A = √(cornerMass la 0 y3 y4 + β * h) / √d by exact Real.sqrt_div hA0 d]
    apply div_le_div_of_nonneg_right _ hd'.le
    refine (Real.sqrt_le_sqrt ?_).trans (sqrt_sq_add_mul_le (by positivity) hb hh.le)
    simp only [cornerMass, zero_pow two_ne_zero, mul_zero, add_zero]
    exact add_le_add_left (sub_le_self ((y3 + y4) ^ 2)
      (mul_nonneg (sq_nonneg la) (mul_nonneg h3.le h4.le))) (β * h)
  have h₃ : y3 ≤ 1 := by linarith only [hY, h4]
  have h₄ : y4 ≤ 1 := by linarith only [hY, h3]
  have hβ : β ≤ 1 / (1 - x) := by
    apply max_le
    · have hg : cornerG y3 y4 ≤ 1 := by
        unfold cornerG
        exact (mul_le_of_le_one_right h3.le (by linarith only [h3, h4])).trans h₃
      exact hg.trans ((le_div_iff₀ hx').2 (by linarith only [hx.1]))
    · apply div_le_div_of_nonneg_right _ hx'.le
      exact (mul_le_of_le_one_right (mul_nonneg h3.le h4.le) hx.2.le).trans
        ((mul_le_of_le_one_right h3.le h₄).trans h₃)
  have hxβ : (1 - x) * √β ≤ 1 := by
    have h := Real.sqrt_le_sqrt hβ
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h
    refine (mul_le_mul_of_nonneg_left h hx'.le).trans ?_
    have hxroot := Real.sqrt_pos.2 hx'
    have e : (1 - x) * (1 / √(1 - x)) = √(1 - x) := by
      field_simp [hxroot.ne']
      exact (Real.sq_sqrt hx'.le).symm
    rw [e]
    simpa using Real.sqrt_le_sqrt (sub_le_self 1 hx.1.le)
  have hprod : W * √A ≤ 1 / √d := calc
    _ ≤ W * ((y3 + y4 + √β * √h) / √d) := mul_le_mul_of_nonneg_left hA' hW
    _ = (x / h * ((1 - x) * (y3 + y4)) +
        x / √h * ((1 - x) * √β)) / (2 * √d) := by
      dsimp only [W, cornerC0]
      field_simp [hh.ne', hh'.ne', hd'.ne']
      linear_combination √β * Real.sq_sqrt hh.le
    _ ≤ _ := by
      have hleft : x / h * ((1 - x) * (y3 + y4)) ≤ 1 := by
        have hxy : (1 - x) * (y3 + y4) ≤ 1 :=
          (mul_le_of_le_one_left (by positivity) (sub_le_self 1 hx.1.le)).trans hY.le
        exact (mul_le_of_le_one_left (by positivity) ((div_le_one hh).2 hhx)).trans hxy
      have hright : x / √h * ((1 - x) * √β) ≤ 1 :=
        (mul_le_of_le_one_left (by positivity) ((div_le_one hh').2 hroot)).trans hxβ
      apply (div_le_iff₀ (mul_pos two_pos hd')).2
      rw [show 1 / √d * (2 * √d) = 2 by field_simp]
      exact (add_le_add hleft hright).trans_eq (by norm_num)
  exact (tail_weight hrd hA).trans (by
    rw [abs_of_nonneg hW]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num))
      (Real.sqrt_nonneg T)).trans_eq (by ring))
end
end QED.ChainPilot.Centered
end
