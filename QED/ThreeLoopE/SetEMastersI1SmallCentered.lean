/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallOutside

/-!
# Small-scale centered moments on the electron chart

Along the four centered logarithms the slope and the pole contribute
one power of the scale less and one power more than the intercept,
respectively. The normalized denominator stays positive at zero.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

private theorem i1SmallCentered_diff_pos {a b c d : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hd : 0 < d) {i : Fin 14} (hi : i = 0 ∨ i = 6 ∨ i = 2 ∨ i = 4) :
    let V := i1SmallAffineUnit a b c d 0
    0 < (V i).1+(V i).2*(-(V 8).1/(V 8).2) := by
  rcases hi with rfl | rfl | rfl | rfl
  · norm_num [i1SmallAffineUnit]
    rw [show a+b+c+d+(-(b*c)+a*d)/c = (a+c)*(c+d)/c by field_simp [hc.ne']; ring]
    positivity
  · norm_num [i1SmallAffineUnit]
    rw [show (a+c)*(b+d)+(a+c)*((-(b*c)+a*d)/c) = (a+c)^2*d/c by
      field_simp [hc.ne']; ring]
    positivity
  · norm_num [i1SmallAffineUnit]
    rw [show (a+c)*(b+d)+(a+c)*((-(b*c)+a*d)/c) = (a+c)^2*d/c by
      field_simp [hc.ne']; ring]
    positivity
  · norm_num [i1SmallAffineUnit]
    rw [show a+b+c+d+(-(b*c)+a*d)/c = (a+c)*(c+d)/c by field_simp [hc.ne']; ring]
    positivity

private theorem i1SmallCentered_ratio {t B S R : ℝ} {m n : ℕ} (ht : 0 < t)
    (hn : n=m+1) :
    (t^m*B)/(t^n*S+(t^m*B)*(t*R)) = t^(-1 : ℤ)*(B/(S+B*R)) := by
  have E : t^n*S+(t^m*B)*(t*R) = t^m*(t*(S+B*R)) := by rw [hn,pow_succ]; ring
  rw [E,mul_div_mul_left _ _ (pow_ne_zero _ ht.ne'), zpow_neg,zpow_one,div_eq_mul_inv,
    mul_inv_rev]
  ring

/-- Scaling by the radial variable suppresses each centered photon moment at zero. -/
theorem tendsto_i1SmallChartCentered {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0)
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hc₀ : 0 < c 0) (hd₀ : 0 < d 0)
    {i : Fin 14} (hi : i = 0 ∨ i = 6 ∨ i = 2 ∨ i = 4) :
    Tendsto (fun t => t*i1FourPhotonAtPole (i1ScaleAmplitudePoint t
      (a t) (b t) (c t) (d t)) 8 i 1 0) (𝓝[>] 0) (𝓝 0) := by
  let Y (t : ℝ) := i1ScaleAmplitudePoint t (a t) (b t) (c t) (d t)
  let U (j : Fin 14) (t : ℝ) := i1SmallAffineUnit (a t) (b t) (c t) (d t) t j
  let S (j : Fin 14) (t : ℝ) := (U j t).1
  let B (j : Fin 14) (t : ℝ) := (U j t).2
  let R (t : ℝ) := -S 8 t/B 8 t
  let D (t : ℝ) := S i t+B i t*R t
  let K (t : ℝ) := B i t/D t
  have hS (j : Fin 14) : DifferentiableAt ℝ (S j) 0 :=
    differentiableAt_i1SmallAffineUnit_intercept ha hb hc hd j
  have hB (j : Fin 14) : DifferentiableAt ℝ (B j) 0 :=
    differentiableAt_i1SmallAffineUnit_slope ha hb hc hd j
  have hBp {j : Fin 14} (h : j ≠ 5) : 0 < B j 0 :=
    i1SmallAffineUnit_slope_pos _ _ ha₀ hc₀ h
  have hi₅ : i ≠ 5 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
  have hi₈ : i ≠ 8 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
  have hR : DifferentiableAt ℝ R 0 := (hS 8).neg.div (hB 8) (hBp (by decide : (8 : Fin 14) ≠ 5)).ne'
  have hDp : 0 < D 0 := i1SmallCentered_diff_pos ha₀ hc₀ hd₀ hi
  have hK : DifferentiableAt ℝ K 0 := (hB i).div ((hS i).add ((hB i).mul hR)) hDp.ne'
  have hK₀ : 0 < K 0 := div_pos (hBp hi₅) hDp
  have hR₀ : R 0*K 0 < 1 := by
    change R 0*(B i 0/D 0) < 1
    rw [← mul_div_assoc, div_lt_one hDp]
    have h := i1SmallAffineUnit_intercept_pos ha₀ hb₀ hc₀ hd₀ hi₈
    change 0 < S i 0 at h
    change R 0*B i 0 < S i 0+B i 0*R 0
    linarith only [h, mul_comm (R 0) (B i 0)]
  let F (t : ℝ) := (i1LastAffine (Y t) i).2
  let G (t : ℝ) := (i1LastAffine (Y t) i).1
  let P (t : ℝ) := i1FourPhotonRoot (Y t) 8
  have hr {t : ℝ} (ht : 0 < t) : P t = t*R t := by
    change i1FourPhotonRoot (Y t) 8 = _
    rw [i1SmallAffine_root ht.ne' (by decide : 8 ≤ (8 : Fin 14).val)]
    unfold R
    rw [neg_div,mul_neg]
  have hK' : ∀ᶠ t in 𝓝[>] 0, F t/(G t+F t*P t) = t^(-1 : ℤ)*K t := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    have ht' : 0 < t := ht
    have he := i1SmallAffine_eq (a t) (b t) (c t) (d t) t i
    have hord : (i1SmallAffineOrder i).1 = (i1SmallAffineOrder i).2+1 := by
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    unfold F G
    rw [show i1LastAffine (Y t) i = _ from he, hr ht']
    exact i1SmallCentered_ratio ht' hord
  have harg : Tendsto (fun t => P t*(F t/(G t+F t*P t))) (𝓝[>] 0) (𝓝 (R 0*K 0)) := by
    have H := (hR.continuousAt.mul hK.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine H.congr' ?_
    filter_upwards [hK',self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t he ht
    have ht' : 0 < t := ht
    change R t*K t = _
    rw [he,hr ht',zpow_neg,zpow_one]
    field_simp [ht'.ne']
  have H := tendsto_i1SmallScale_centered (-1) hK hK₀ hK' hR₀ harg
  simpa only [i1FourPhotonAtPole,ite_true,F,G,P,Y] using H

end QED.ThreeLoopE
