/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperSecondOutside

/-!
# Centered models at the second-large-pair endpoint

The centered pole stays finite, while the normalized slopes divided
by the intercepts vanish with positive order.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

/-- Leading centered primitive, with a vanishing dilogarithm argument. -/
@[expose] noncomputable def i1SecondCenteredModel (p q u t : ℝ) (i : Fin 14) : ℝ :=
  let V := i1SecondLargePhotonLead p q u i
  let k := i1SecondSlopeOrder i-i1SecondInterceptOrder i
  π^2/6+(i1BoundaryLogModel k (V.2/V.1) t)^2/2

private theorem i1SecondCenteredOrder {i : Fin 14}
    (hi : i=0 ∨ i=6 ∨ i=2 ∨ i=4) :
    i ≠ 5 ∧ 0 < i1SecondSlopeOrder i-i1SecondInterceptOrder i := by
  rcases hi with rfl | rfl | rfl | rfl <;> decide

private theorem i1SecondIntercept_centered_pos {p q u : ℝ} (hq : q ∈ Ioo 0 1)
    (hu : 0 < u) {i : Fin 14} (hi : i=0 ∨ i=6 ∨ i=2 ∨ i=4) :
    0 < (i1SecondLargePhotonUnit p q u 0 i).1 := by
  have hq₀ := hq.1
  have hq₁ := sub_pos.mpr hq.2
  rw [i1SecondLargePhotonUnit_zero]
  rcases hi with rfl | rfl | rfl | rfl <;> norm_num [i1SecondLargePhotonLead] <;> positivity

private theorem i1SecondCentered_ratio {t B S R : ℝ} {m n : ℤ} {l : ℕ} (ht : 0 < t)
    (hl : (l : ℤ) = m-n) :
    (t^m*B)/(t^n*S+(t^m*B)*R) = t^l*(B/(S+t^l*B*R)) := by
  have E : t^m = t^n*t^l := by
    rw [← zpow_natCast t l, ← zpow_add₀ ht.ne', hl, add_sub_cancel]
  rw [E]
  have F : t^n*S+t^n*t^l*B*R = t^n*(S+t^l*B*R) := by ring
  rw [F,mul_assoc,mul_div_mul_left _ _ (zpow_ne_zero _ ht.ne'),mul_div_assoc]

/-- At the bounded centered pole the displayed logarithmic model has vanishing error. -/
theorem tendsto_i1SecondLargeCenteredError {p q : ℝ} {u : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hu : DifferentiableAt ℝ u 0) (hu₀ : 0 < u 0)
    {i : Fin 14} (hi : i=0 ∨ i=6 ∨ i=2 ∨ i=4) :
    Tendsto (fun t => i1FourPhotonAtPole (i1FractionPairs p q (u t) (1/t)) 8 i 1 0 -
      i1SecondCenteredModel p q (u 0) t i) (𝓝[>] 0) (𝓝 0) := by
  let V (j : Fin 14) (t : ℝ) := i1SecondLargePhotonUnit p q (u t) t j
  let S (j : Fin 14) (t : ℝ) := (V j t).1
  let B (j : Fin 14) (t : ℝ) := (V j t).2
  let R (t : ℝ) := -(S 8 t/B 8 t)
  let n := i1SecondInterceptOrder i
  let m := i1SecondSlopeOrder i
  let l := (m-n).toNat
  let K (t : ℝ) := B i t/(S i t+t^l*B i t*R t)
  obtain ⟨hi₅,hord⟩ := i1SecondCenteredOrder hi
  have hl : 0 < l := by
    change 0 < (m-n).toNat
    change 0 < m-n at hord
    omega
  have hl' : (l : ℤ) = m-n := Int.toNat_of_nonneg hord.le
  have hs (j : Fin 14) : DifferentiableAt ℝ (S j) 0 :=
    differentiableAt_i1SecondLargePhotonUnit_intercept hu j
  have hb (j : Fin 14) : DifferentiableAt ℝ (B j) 0 :=
    differentiableAt_i1SecondLargePhotonUnit_slope hu j
  have hS : 0 < S i 0 := i1SecondIntercept_centered_pos hq hu₀ hi
  have hB (j : Fin 14) (hj : j ≠ 5) : 0 < B j 0 :=
    i1SecondLarge_unit_slope_pos hp hq hu₀ hj
  have hR : DifferentiableAt ℝ R 0 := ((hs 8).div (hb 8) (hB 8 (by decide)).ne').neg
  have hz : (0 : ℝ)^l = 0 := zero_pow hl.ne'
  have hK : DifferentiableAt ℝ K 0 := (hb i).div
    ((hs i).add (((differentiableAt_id.pow l).mul (hb i)).mul hR))
    (by change S i 0+(0 : ℝ)^l*B i 0*R 0 ≠ 0; simpa only [hz,zero_mul,add_zero] using hS.ne')
  have hK₀ : K 0 = (i1SecondLargePhotonLead p q (u 0) i).2 /
      (i1SecondLargePhotonLead p q (u 0) i).1 := by
    unfold K S B V
    rw [hz,zero_mul,zero_mul,add_zero,i1SecondLargePhotonUnit_zero]
  have hKp : 0 < K 0 := by
    change 0 < B i 0/(S i 0+(0 : ℝ)^l*B i 0*R 0)
    simpa only [hz,zero_mul,add_zero] using div_pos (hB i hi₅) hS
  let P (t : ℝ) := i1FourPhotonRoot (i1FractionPairs p q (u t) (1/t)) 8
  let F (t : ℝ) := (i1LastAffine (i1FractionPairs p q (u t) (1/t)) i).2
  let G (t : ℝ) := (i1LastAffine (i1FractionPairs p q (u t) (1/t)) i).1
  have hP {t : ℝ} (ht : 0 < t) : P t = R t := by
    unfold P
    rw [i1SecondLargePhotonRoot_eq ht]
    norm_num [i1SecondInterceptOrder,i1SecondSlopeOrder,i1UpperSecondAffineOrder,R,S,B,V]
  have hrat : ∀ᶠ t in 𝓝[>] 0, F t/(G t+F t*P t) = t^l*K t := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    have ht' : 0 < t := ht
    unfold F G
    rw [i1SecondLargePhotonAffine_eq ht'.ne',hP ht']
    exact i1SecondCentered_ratio ht' hl'
  have hL := tendsto_i1BoundaryLogModel (F := fun t => F t/(G t+F t*P t)) (n := (l : ℤ))
    hK hKp (hrat.mono fun t ht => by rwa [zpow_natCast])
  have hL' := tendsto_i1BoundaryLogProduct hL.1 hL.1 hL.2 hL.2
  have harg : Tendsto (fun t => P t*(F t/(G t+F t*P t))) (𝓝[>] 0) (𝓝 0) := by
    have H := (hR.continuousAt.mul ((continuousAt_id.pow l).mul hK.continuousAt)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun t => R t*(t^l*K t)) (𝓝[>] 0) (𝓝 (R 0*((0 : ℝ)^l*K 0))) at H
    rw [hz,zero_mul,mul_zero] at H
    refine H.congr' ?_
    filter_upwards [hrat,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t he ht
    rw [he,hP (show 0 < t from ht)]
  have H := tendsto_i1BoundaryCentered (a := 0) zero_lt_one
    (by simpa only [pow_two] using hL') harg
  have H' := H.sub_const (π^2/6)
  have he : QED.TwoLoop.UnitXClose.dilogI 0 = 0 := by simp [QED.TwoLoop.UnitXClose.dilogI]
  rw [hl',hK₀,he,add_zero,sub_self] at H'
  refine H'.congr ?_
  intro t
  unfold i1SecondCenteredModel
  simp only [i1FourPhotonAtPole,ite_true]
  ring

end QED.ThreeLoopE
