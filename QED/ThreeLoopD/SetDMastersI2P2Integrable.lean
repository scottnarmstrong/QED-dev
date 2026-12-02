/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2Red

/-!
# Integrability of the second-order moments of the set (d) master I₂

The ratio ℱ / 𝒰 lies between 1 and 1 + y₄ on the integration domain. Its logarithm
squared consumes only a small power of 1 + y₄ from the majorant in
`QED/ThreeLoopD/SetDMastersI2Analytic.lean`. The bound on the second derivative of
the analytic integrand controls the square of the Taylor logarithm. Together
these bounds control the square of log 𝒰 and hence also the mixed moment.
-/

public section

open Real Set MeasureTheory

namespace QED.ThreeLoopD

private theorem i2P2_ratio_bounds {x w y a b : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    1 ≤ i2F x w y a b / i2U x w y a b ∧ i2F x w y a b / i2U x w y a b ≤ 1 + y := by
  obtain ⟨hA, -, hB, -, hC, -⟩ := i2_lines_pos hx hw
  have ha' : 0 < i2LineA x w a := by unfold i2LineA; linarith
  have hb' : 0 < i2LineB x w b := by unfold i2LineB; linarith
  have hc' : y ≤ i2LineC x w y := by unfold i2LineC; linarith
  have hU := (i2UF_pos (z := (x, w, y, a, b)) ⟨hx, hw, hy, ha, hb⟩).1
  change 0 < i2U x w y a b at hU
  have hs : 0 ≤ i2LineA x w a + i2LineB x w b := by positivity
  constructor
  · rw [one_le_div hU, i2F]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg y) hs)
  · rw [div_le_iff₀ hU, i2F]
    have h : y * (i2LineA x w a + i2LineB x w b) ≤ i2U x w y a b := by
      unfold i2U
      nlinarith [mul_le_mul_of_nonneg_right hc' hs, mul_pos ha' hb']
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]

private noncomputable def i2P2LogMaj (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (z.1 * (1 - z.1)) ^ (-(14 / 15) : ℝ) * ((z.2.1 * (1 - z.2.1)) ^ (-(14 / 15) : ℝ) *
    ((z.2.2.1 ^ (-(9 / 10) : ℝ) * (1 + z.2.2.1) ^ (-(21 / 100) : ℝ)) *
      ((z.2.2.2.1 ^ (-(9 / 10) : ℝ) * (1 + z.2.2.2.1) ^ (-(2 / 5) : ℝ)) *
        (z.2.2.2.2 ^ (-(9 / 10) : ℝ) * (1 + z.2.2.2.2) ^ (-(2 / 5) : ℝ)))))

private theorem i2P2LogMaj_eq (z : ℝ × ℝ × ℝ × ℝ × ℝ) (hy : 0 < z.2.2.1) :
    i2Maj z * (1 + z.2.2.1) ^ (1 / 25 : ℝ) = i2P2LogMaj z := by
  unfold i2Maj i2P2LogMaj
  rw [← rpow_mul_rpow_eq (a := -(1 / 4)) (b := 1 / 25) (c := -(21 / 100))
    (show 0 < 1 + z.2.2.1 by linarith) (by norm_num)]
  ring

private theorem integrable_i2P2LogMaj : IntegrableOn i2P2LogMaj i2Dom := by
  unfold IntegrableOn
  rw [i2Dom, volume_restrict_prod5]
  exact (integrableOn_mul_one_sub_rpow_Ioo (by norm_num)).mul_prod
    ((integrableOn_mul_one_sub_rpow_Ioo (by norm_num)).mul_prod
      ((integrableOn_i2_ypart (by norm_num)).mul_prod
        ((integrableOn_i2_ypart (by norm_num)).mul_prod (integrableOn_i2_ypart (by norm_num)))))

/-- The squared logarithm of the ratio ℱ / 𝒰 is integrable with the master weight. -/
theorem integrableOn_i2P2ll : IntegrableOn i2P2ll i2Dom := by
  have hm : Measurable i2P2ll := by
    unfold i2P2ll i2F i2U i2LineA i2LineB i2LineC
    fun_prop
  refine (integrable_i2P2LogMaj.const_mul 2500).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_i2Dom ?_)
  intro z hz
  obtain ⟨hU, _⟩ := i2UF_pos hz
  obtain ⟨hx, hw, hy, ha, hb⟩ := hz
  have hw' : 0 ≤ 1 - z.2.1 := by linarith [hw.2]
  set U := i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  set F := i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  obtain ⟨hr, hr'⟩ := i2P2_ratio_bounds hx hw hy ha hb
  have hy' : 0 < 1 + z.2.2.1 := by linarith [show 0 < z.2.2.1 from hy]
  have hl : log (F / U) ≤ 50 * (1 + z.2.2.1) ^ (1 / 50 : ℝ) := by
    have h := (log_le_log (zero_lt_one.trans_le hr) hr').trans
      (log_le_rpow_div hy'.le (by norm_num : (0 : ℝ) < 1 / 50))
    convert h using 1
    ring
  have hsq : log (F / U) ^ 2 ≤ 2500 * (1 + z.2.2.1) ^ (1 / 25 : ℝ) := by
    have h := pow_le_pow_left₀ (log_nonneg hr) hl 2
    rw [mul_pow, pow_two ((1 + z.2.2.1) ^ (1 / 50 : ℝ)),
      rpow_mul_rpow_eq hy' (by norm_num : (1 / 50 : ℝ) + 1 / 50 = 1 / 25)] at h
    norm_num at h ⊢
    exact h
  have hbase : (1 - z.2.1) / U ^ 2 ≤ i2Maj z := by
    have h := i2_integrand_le hx hw hy ha hb (s := 0) (by norm_num) (by norm_num)
    change (1 - z.2.1) * U ^ (-2 + 4 * (0 : ℝ)) * F ^ (-3 * (0 : ℝ)) ≤ i2Maj z at h
    rw [mul_zero, add_zero, mul_zero, rpow_zero, mul_one, rpow_neg hU.le,
      rpow_two, ← div_eq_mul_inv] at h
    exact h
  have heq : i2P2ll z = (1 - z.2.1) / U ^ 2 * log (F / U) ^ 2 := by
    unfold i2P2ll
    ring
  rw [heq, Real.norm_of_nonneg (by positivity),
    ← i2P2LogMaj_eq z hy]
  calc
    (1 - z.2.1) / U ^ 2 * log (F / U) ^ 2 ≤
        i2Maj z * (2500 * (1 + z.2.2.1) ^ (1 / 25 : ℝ)) :=
      mul_le_mul hbase hsq (sq_nonneg _) ((div_nonneg hw' (sq_nonneg _)).trans hbase)
    _ = _ := by ring

private noncomputable def i2P2TaylorSq (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 - z.2.1) * i2PL z ^ 2 / i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2

private theorem integrableOn_i2P2TaylorSq : IntegrableOn i2P2TaylorSq i2Dom := by
  have hbd : ∀ z ∈ i2Dom, ‖i2PD 2 0 z‖ ≤ i2Maj z / (1 / 60) ^ 2 := fun z hz =>
    norm_le_of_hasDerivAt_chain (D := fun k e => i2PD k e z) (R := 1 / 20) (ρ := 1 / 60)
      (by norm_num) (fun k ε => (hasDerivAt_i9KExp k _ _ ε).const_mul _)
      (fun ε hε => by rw [i2PD_zero_eq hz]; exact norm_i2Integrand_le hε hz) 2 0
      (by norm_num)
  have hm : Measurable (i2PD 2 0) := by
    unfold i2PD i9KExp i2PL i2F i2U i2LineA i2LineB i2LineC
    fun_prop
  have hI : Integrable (i2PD 2 0) (volume.restrict i2Dom) :=
    (integrable_i2Maj.div_const _).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_i2Dom hbd)
  refine IntegrableOn.congr_fun hI.re (fun z hz => ?_) measurableSet_i2Dom
  rw [i2PD_at_zero hz 2]
  exact RCLike.ofReal_re _

/-- The squared logarithm of 𝒰 is integrable with the master weight. -/
theorem integrableOn_i2P2UU : IntegrableOn i2P2UU i2Dom := by
  have hm : Measurable i2P2UU := by
    unfold i2P2UU i2U i2LineA i2LineB i2LineC
    fun_prop
  refine ((integrableOn_i2P2TaylorSq.const_mul 2).add
    (integrableOn_i2P2ll.const_mul 18)).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_i2Dom ?_)
  intro z hz
  obtain ⟨hU, hF⟩ := i2UF_pos hz
  have hw : 0 ≤ 1 - z.2.1 := by linarith [hz.2.1.2]
  set U := i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  set F := i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hL : i2PL z = log U - 3 * log (F / U) := by
    rw [log_div hF.ne' hU.ne']
    unfold i2PL U F
    ring
  have hsq : log U ^ 2 ≤ 2 * i2PL z ^ 2 + 18 * log (F / U) ^ 2 := by
    rw [hL]
    nlinarith [sq_nonneg (log U - 6 * log (F / U))]
  simp only [i2P2UU, i2P2TaylorSq, i2P2ll, Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1 - z.2.1) * (2 * i2PL z ^ 2 + 18 * log (F / U) ^ 2) / U ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hw) (sq_nonneg _)
    _ = _ := by ring

/-- The mixed logarithmic moment is integrable with the master weight. -/
theorem integrableOn_i2P2Ul : IntegrableOn i2P2Ul i2Dom :=
  (i2P2_reduction integrableOn_i2P2UU integrableOn_i2P2ll).1

end QED.ThreeLoopD
