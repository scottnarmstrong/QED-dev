/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI10Def
import QED.ThreeLoopD.SetDMastersI9Analytic
import QED.DimReg.BetaPrimeNested

/-!
# The Feynman-parameter integral of I₁₀ on a strip

`i10Feyn` converges absolutely and is analytic on `0 < re ε < 1/2`. The joined parameter
`τ = z ρ + (1 - z) σ` is at least `z ρ` and at least `(1 - z) σ`, so `τ ^ (-p)` is bounded by a small
power of `z (1 - z)` times a power of `ρ σ` above `-1`. The last factor lies between `u` and `1`.
-/

@[expose] public section

open Complex Filter Metric MeasureTheory Set QED.DimReg QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The domain `(0,1)⁴` of `i10Feyn`. -/
abbrev i10FeynCube : Set (ℝ × ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))

theorem measurableSet_i10FeynCube : MeasurableSet i10FeynCube :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))

/-- The integrand of `i10Feyn` at `(z, ρ, σ, u)`. -/
noncomputable def i10FeynF (ε : ℂ) (q : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  i10A ε q.2.1 * i10A ε q.2.2.1 * i10W ε q.1 * ((i10Tau q.1 q.2.1 q.2.2.1 : ℝ) : ℂ) ^ (ε - 1) *
    (q.2.2.2 : ℂ) ^ (-ε) * ((1 - (1 - q.2.2.2) * i10Tau q.1 q.2.1 q.2.2.1 : ℝ) : ℂ) ^ (1 - 3 * ε)

theorem i10Feyn_eq (ε : ℂ) : i10Feyn ε = ∫ q in i10FeynCube, i10FeynF ε q := rfl

theorem measurable_i10FeynF (ε : ℂ) : Measurable (i10FeynF ε) := by
  unfold i10FeynF i10A i10W i10Tau
  fun_prop

theorem i10Tau_mem {z ρ σ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) : i10Tau z ρ σ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨z0, z1⟩ := hz
  obtain ⟨r0, r1⟩ := hρ
  obtain ⟨s0, s1⟩ := hσ
  have z1' : 0 < 1 - z := sub_pos.mpr z1
  have h₁ := mul_pos z0 r0
  have h₂ := mul_pos z1' s0
  have h₃ := mul_lt_mul_of_pos_left r1 z0
  have h₄ := mul_lt_mul_of_pos_left s1 z1'
  unfold i10Tau
  constructor <;> linarith

private theorem rpow_anti {t u v : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (h : u ≤ v) : t ^ v ≤ t ^ u :=
  Real.rpow_le_rpow_of_exponent_ge ht ht' h

private theorem tau_half {z ρ σ p θ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (h : z ≤ 1 / 2)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    i10Tau z ρ σ ^ (-p) ≤
      2 * ((z * (1 - z)) ^ (-(θ * p)) * (ρ ^ (-((1 - θ) * p)) * σ ^ (-((1 - θ) * p)))) := by
  have hτ := (i10Tau_mem hz hρ hσ).1
  have z1' : 0 < 1 - z := sub_pos.mpr hz.2
  have t₁ : 0 < θ * p := mul_pos hθ.1 hp.1
  have t₂ : 0 < (1 - θ) * p := mul_pos (by linarith [hθ.2]) hp.1
  have t₃ : (1 - θ) * p ≤ 1 := by nlinarith [hθ.1, hp.1, hp.2]
  have t₄ : θ * p ≤ (1 - θ) * p := mul_le_mul_of_nonneg_right (by linarith [hθ.2]) hp.1.le
  have b₁ : z * ρ ≤ i10Tau z ρ σ := by
    unfold i10Tau; linarith [mul_pos z1' hσ.1]
  have b₂ : σ / 2 ≤ i10Tau z ρ σ := by
    unfold i10Tau; nlinarith [mul_pos hz.1 hρ.1, hσ.1]
  have e₁ : i10Tau z ρ σ ^ (-(θ * p)) ≤ (z * (1 - z)) ^ (-(θ * p)) * ρ ^ (-((1 - θ) * p)) := by
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos hz.1 hρ.1) b₁ (by linarith)).trans ?_
    rw [Real.mul_rpow hz.1.le hρ.1.le]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (mul_pos hz.1 z1') (by nlinarith [hz.1]) (by linarith))
      (rpow_anti hρ.1 hρ.2.le (by linarith)) (Real.rpow_nonneg hρ.1.le _)
      (Real.rpow_nonneg (mul_pos hz.1 z1').le _)
  have e₂ : i10Tau z ρ σ ^ (-((1 - θ) * p)) ≤ 2 * σ ^ (-((1 - θ) * p)) := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hσ.1) b₂ (by linarith)).trans ?_
    rw [Real.div_rpow hσ.1.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hσ.1.le _)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two t₃).trans_eq (Real.rpow_one 2)
  calc
    _ = i10Tau z ρ σ ^ (-(θ * p)) * i10Tau z ρ σ ^ (-((1 - θ) * p)) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    _ ≤ _ := mul_le_mul e₁ e₂ (Real.rpow_nonneg hτ.le _)
      (mul_nonneg (Real.rpow_nonneg (mul_pos hz.1 z1').le _) (Real.rpow_nonneg hρ.1.le _))
    _ = _ := by ring

private theorem tau_bound {z ρ σ p θ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    i10Tau z ρ σ ^ (-p) ≤
      2 * ((z * (1 - z)) ^ (-(θ * p)) * (ρ ^ (-((1 - θ) * p)) * σ ^ (-((1 - θ) * p)))) := by
  rcases le_total z (1 / 2) with h | h
  · exact tau_half hz h hρ hσ hp hθ
  · have H := tau_half (z := 1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ (by linarith)
      hσ hρ hp hθ
    rw [show i10Tau (1 - z) σ ρ = i10Tau z ρ σ by unfold i10Tau; ring,
      show (1 - z) * (1 - (1 - z)) = z * (1 - z) by ring, mul_comm (σ ^ _)] at H
    exact H

private noncomputable def feynMajorant (a b : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  2 * ((q.1 * (1 - q.1)) ^ (a - 1 - a / 2 * (1 - a)) *
    ((q.2.1 ^ (-((1 - a / 2) * (1 - a))) * (1 - q.2.1) ^ (-b)) *
      ((q.2.2.1 ^ (-((1 - a / 2) * (1 - a))) * (1 - q.2.2.1) ^ (-b)) *
        q.2.2.2 ^ min (-b) (1 - 4 * b))))

private theorem last_bound {t u e b : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hb : e ≤ b) :
    u ^ (-e) * (1 - (1 - u) * t) ^ (1 - 3 * e) ≤ u ^ min (-b) (1 - 4 * b) := by
  have hv : 0 < 1 - u := sub_pos.mpr hu.2
  have h₁ : u ≤ 1 - (1 - u) * t := by nlinarith [mul_lt_mul_of_pos_left ht.2 hv]
  have h₂ : 1 - (1 - u) * t ≤ 1 := by linarith [mul_pos hv ht.1]
  have hP := hu.1.trans_le h₁
  by_cases h : 0 ≤ 1 - 3 * e
  · refine (mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_le_one hP.le h₂ h)).trans (rpow_anti hu.1 hu.2.le ?_)
    exact (min_le_left _ _).trans (by linarith)
  · refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu.1 h₁ (le_of_not_ge h)) (Real.rpow_nonneg hu.1.le _)).trans ?_
    rw [← Real.rpow_add hu.1]
    exact rpow_anti hu.1 hu.2.le ((min_le_right _ _).trans (by linarith))

private theorem norm_i10FeynF_le {ε : ℂ} {a b : ℝ} (h0 : 0 < a) (h1 : a < 1) (ha : a ≤ ε.re)
    (hb : ε.re ≤ b) {q : ℝ × ℝ × ℝ × ℝ} (hq : q ∈ i10FeynCube) :
    ‖i10FeynF ε q‖ ≤ feynMajorant a b q := by
  obtain ⟨z, ρ, σ, u⟩ := q
  obtain ⟨hz, hρ, hσ, hu⟩ := hq
  change z ∈ Ioo (0 : ℝ) 1 at hz
  change ρ ∈ Ioo (0 : ℝ) 1 at hρ
  change σ ∈ Ioo (0 : ℝ) 1 at hσ
  change u ∈ Ioo (0 : ℝ) 1 at hu
  have hτ := i10Tau_mem hz hρ hσ
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hs : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hc : 0 < z * (1 - z) := i9_c_pos hz
  have hc₁ : z * (1 - z) ≤ 1 := (i9_c_le z).trans (by norm_num)
  have hP : 0 < 1 - (1 - u) * i10Tau z ρ σ := by
    nlinarith [hτ.1, hτ.2, hu.1, hu.2]
  change ‖((1 - ρ : ℝ) : ℂ) ^ (-ε) * ((1 - σ : ℝ) : ℂ) ^ (-ε) *
    ((z * (1 - z) : ℝ) : ℂ) ^ (ε - 1) * ((i10Tau z ρ σ : ℝ) : ℂ) ^ (ε - 1) * (u : ℂ) ^ (-ε) *
      ((1 - (1 - u) * i10Tau z ρ σ : ℝ) : ℂ) ^ (1 - 3 * ε)‖ ≤ _
  simp only [norm_mul]
  rw [norm_cpow_eq_rpow_re_of_pos hr, norm_cpow_eq_rpow_re_of_pos hs,
    norm_cpow_eq_rpow_re_of_pos hc, norm_cpow_eq_rpow_re_of_pos hτ.1,
    norm_cpow_eq_rpow_re_of_pos hu.1, norm_cpow_eq_rpow_re_of_pos hP]
  simp only [sub_re, neg_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  have b₁ := rpow_anti hr (by linarith [hρ.1]) (neg_le_neg hb)
  have b₂ := rpow_anti hs (by linarith [hσ.1]) (neg_le_neg hb)
  have b₃ := rpow_anti hc hc₁ (sub_le_sub_right ha 1)
  have b₄ := (rpow_anti hτ.1 hτ.2.le (show -(1 - a) ≤ ε.re - 1 by linarith)).trans
    (tau_bound hz hρ hσ (p := 1 - a) (θ := a / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)
  have b₅ := last_bound hτ hu hb
  have n {t : ℝ} (ht : 0 < t) (e : ℝ) : 0 ≤ t ^ e := Real.rpow_nonneg ht.le e
  rw [mul_assoc _ (u ^ _)]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul b₁ b₂ (n hs _) (n hr _)) b₃ (n hc _)
    (mul_nonneg (n hr _) (n hs _))) b₄ (n hτ.1 _)
    (mul_nonneg (mul_nonneg (n hr _) (n hs _)) (n hc _))) b₅
    (mul_nonneg (n hu.1 _) (n hP _)) ?_).trans_eq ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg (n hr _) (n hs _)) (n hc _))
      (mul_nonneg two_pos.le (mul_nonneg (n hc _) (mul_nonneg (n hρ.1 _) (n hσ.1 _))))
  · unfold feynMajorant
    dsimp only
    rw [show a - 1 - a / 2 * (1 - a) = (a - 1) + -(a / 2 * (1 - a)) by ring, Real.rpow_add hc]
    ring

private theorem integrable_rpow_pair {r s : ℝ} (hr : -1 < r) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ r * (1 - x) ^ s) (Ioo 0 1) := by
  refine (integrableOn_mul_one_sub_rpow_Ioo (lt_min hr hs)).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
    (Real.rpow_nonneg hx'.le _)), Real.mul_rpow hx.1.le hx'.le]
  exact mul_le_mul (rpow_anti hx.1 hx.2.le (min_le_left _ _))
    (rpow_anti hx' (by linarith [hx.1]) (min_le_right _ _)) (Real.rpow_nonneg hx'.le _)
    (Real.rpow_nonneg hx.1.le _)

/-- **Convergence of the joined bubbles**: with bounded or mildly singular bubble weights `f`, `g`
the density `f(ρ) g(σ) (z(1 - z)) ^ (ε - 1) τ ^ (ε - 1)` is integrable for `0 < re ε < 1/2`. -/
theorem integrableOn_i10Join {ε : ℂ} (h0 : 0 < ε.re) (h2 : ε.re < 1 / 2) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ))
    (hg' : ∀ x ∈ Ioo (0 : ℝ) 1, ‖g x‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ)) :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => f q.2.1 * g q.2.2 * i10W ε q.1 *
      ((i10Tau q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (ε - 1))
      (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  set a := ε.re with ha
  have hκ : -1 < -((1 - a / 2) * (1 - a)) := by nlinarith
  have hA := integrableOn_mul_one_sub_rpow_Ioo
    (show -1 < a - 1 - a / 2 * (1 - a) by nlinarith [mul_pos h0 h0])
  have hB := integrable_rpow_pair hκ (show (-1 : ℝ) < -(1 / 2) by norm_num)
  have hI : IntegrableOn (fun q : ℝ × ℝ × ℝ =>
      8 * ((q.1 * (1 - q.1)) ^ (a - 1 - a / 2 * (1 - a)) *
        ((q.2.1 ^ (-((1 - a / 2) * (1 - a))) * (1 - q.2.1) ^ (-(1 / 2) : ℝ)) *
          (q.2.2 ^ (-((1 - a / 2) * (1 - a))) * (1 - q.2.2) ^ (-(1 / 2) : ℝ)))))
      (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
    rw [IntegrableOn, volume_restrict_prod3]
    exact (hA.mul_prod (hB.mul_prod hB)).const_mul 8
  have hm : Measurable (fun q : ℝ × ℝ × ℝ => f q.2.1 * g q.2.2 * i10W ε q.1 *
      ((i10Tau q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (ε - 1)) := by
    have h₁ : Measurable fun q : ℝ × ℝ × ℝ => f q.2.1 := hf.comp (by fun_prop)
    have h₂ : Measurable fun q : ℝ × ℝ × ℝ => g q.2.2 := hg.comp (by fun_prop)
    have h₃ : Measurable fun q : ℝ × ℝ × ℝ => i10W ε q.1 := by unfold i10W; fun_prop
    have h₄ : Measurable fun q : ℝ × ℝ × ℝ =>
        ((i10Tau q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (ε - 1) := by unfold i10Tau; fun_prop
    exact ((h₁.mul h₂).mul h₃).mul h₄
  refine hI.mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)) fun q hq => ?_)
  obtain ⟨z, ρ, σ⟩ := q
  obtain ⟨hz, hρ, hσ⟩ := hq
  change z ∈ Ioo (0 : ℝ) 1 at hz
  change ρ ∈ Ioo (0 : ℝ) 1 at hρ
  change σ ∈ Ioo (0 : ℝ) 1 at hσ
  have hτ := i10Tau_mem hz hρ hσ
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hs : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hc : 0 < z * (1 - z) := i9_c_pos hz
  have n {t : ℝ} (ht : 0 < t) (e : ℝ) : 0 ≤ t ^ e := Real.rpow_nonneg ht.le e
  have hW : ‖i10W ε z‖ = (z * (1 - z)) ^ (a - 1) := by
    rw [i10W, norm_cpow_eq_rpow_re_of_pos hc, sub_re, one_re]
  have hT : ‖((i10Tau z ρ σ : ℝ) : ℂ) ^ (ε - 1)‖ ≤
      2 * ((z * (1 - z)) ^ (-(a / 2 * (1 - a))) *
        (ρ ^ (-((1 - a / 2) * (1 - a))) * σ ^ (-((1 - a / 2) * (1 - a))))) := by
    rw [norm_cpow_eq_rpow_re_of_pos hτ.1, sub_re, one_re, ← ha, show a - 1 = -(1 - a) by ring]
    exact tau_bound hz hρ hσ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  change ‖f ρ * g σ * i10W ε z * ((i10Tau z ρ σ : ℝ) : ℂ) ^ (ε - 1)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, hW]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (hf' ρ hρ) (hg' σ hσ) (norm_nonneg _)
    (mul_nonneg two_pos.le (n hr _))) (n hc _)) hT (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (n hr _)) (mul_nonneg two_pos.le (n hs _)))
      (n hc _))).trans_eq ?_
  dsimp only
  rw [show a - 1 - a / 2 * (1 - a) = (a - 1) + -(a / 2 * (1 - a)) by ring, Real.rpow_add hc]
  ring

theorem volume_restrict_i10FeynCube :
    (volume.restrict i10FeynCube : Measure (ℝ × ℝ × ℝ × ℝ)) =
      (volume.restrict (Ioo 0 1)).prod ((volume.restrict (Ioo 0 1)).prod
        ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1)))) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, volume_restrict_prod3]

private theorem feynMajorant_integrable {a b : ℝ} (h0 : 0 < a) (h1 : a < 1) (hb : b < 1 / 2) :
    IntegrableOn (feynMajorant a b) i10FeynCube := by
  have hκ : -1 < -((1 - a / 2) * (1 - a)) := by nlinarith [mul_pos h0 (sub_pos.mpr h1)]
  have hA := integrableOn_mul_one_sub_rpow_Ioo
    (show -1 < a - 1 - a / 2 * (1 - a) by nlinarith [mul_pos h0 h0])
  have hB := integrable_rpow_pair hκ (show -1 < -b by linarith)
  have hC := integrableOn_rpow_Ioo (show -1 < min (-b) (1 - 4 * b) from
    lt_min (by linarith) (by linarith))
  rw [IntegrableOn, volume_restrict_i10FeynCube]
  exact (hA.mul_prod (hB.mul_prod (hB.mul_prod hC))).const_mul 2

/-- The integrand of `i10Feyn` is absolutely integrable for `0 < re ε < 1/2`. -/
theorem integrableOn_i10FeynF {ε : ℂ} (ha : 0 < ε.re) (hb : ε.re < 1 / 2) :
    IntegrableOn (i10FeynF ε) i10FeynCube :=
  (feynMajorant_integrable ha (by linarith) hb).mono' (measurable_i10FeynF ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_i10FeynCube
      fun _ hq => norm_i10FeynF_le ha (by linarith) le_rfl le_rfl hq)

private theorem differentiable_i10FeynF {q : ℝ × ℝ × ℝ × ℝ} (hq : q ∈ i10FeynCube) :
    Differentiable ℂ fun ε => i10FeynF ε q := by
  obtain ⟨hz, hρ, hσ, hu⟩ := hq
  have hτ := i10Tau_mem hz hρ hσ
  have hP : 0 < 1 - (1 - q.2.2.2) * i10Tau q.1 q.2.1 q.2.2.1 := by
    nlinarith [hτ.1, hτ.2, hu.1, hu.2]
  have c {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      Differentiable ℂ fun ε => (t : ℂ) ^ f ε :=
    hf.const_cpow (Or.inl (ofReal_ne_zero.mpr ht.ne'))
  exact (((((c (sub_pos.mpr hρ.2) (by fun_prop)).mul (c (sub_pos.mpr hσ.2) (by fun_prop))).mul
    (c (i9_c_pos hz) (by fun_prop))).mul (c hτ.1 (by fun_prop))).mul
      (c hu.1 (by fun_prop))).mul (c hP (by fun_prop))

/-- `i10Feyn` is analytic on `0 < re ε < 1/2`. -/
theorem analyticAt_i10Feyn {ε : ℂ} (ha : 0 < ε.re) (hb : ε.re < 1 / 2) :
    AnalyticAt ℂ i10Feyn ε := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 / 2}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  apply DifferentiableOn.analyticAt (s := S) ?_ (hS.mem_nhds ⟨ha, hb⟩)
  intro w hw
  change 0 < w.re ∧ w.re < 1 / 2 at hw
  let R := min (w.re / 2) ((1 / 2 - w.re) / 2)
  have hR : 0 < R := lt_min (by linarith [hw.1]) (by linarith [hw.2])
  have ha' : 0 < w.re - R := by linarith [min_le_left (w.re / 2) ((1 / 2 - w.re) / 2), hw.1]
  have hb' : w.re + R < 1 / 2 := by
    linarith [min_le_right (w.re / 2) ((1 / 2 - w.re) / 2), hw.2]
  have h1' : w.re - R < 1 := by linarith [hw.2]
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun ω => ∫ q in i10FeynCube, i10FeynF ω q) w
  refine differentiableAt_integral_of_holomorphic hR (b := feynMajorant (w.re - R) (w.re + R))
    (feynMajorant_integrable ha' h1' hb')
    (fun ω _ => (measurable_i10FeynF ω).aestronglyMeasurable) ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_i10FeynCube fun q hq ω hω => ?_
    have he := (abs_re_le_norm (ω - w)).trans_lt (by rwa [mem_ball, dist_eq_norm] at hω)
    rw [sub_re, abs_sub_lt_iff] at he
    exact norm_i10FeynF_le ha' h1' (by linarith [he.2]) (by linarith [he.1]) hq
  · exact ae_restrict_of_forall_mem measurableSet_i10FeynCube fun q hq ω _ =>
      (differentiable_i10FeynF hq ω).differentiableWithinAt

end QED.ThreeLoopE
