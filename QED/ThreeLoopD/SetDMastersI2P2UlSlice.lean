/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlCap

/-!
# Integration in the second simplex coordinate

The upper limit of the admissible simplex slice changes at
`q = u(1-u)`. The full angular interval gives elementary primitives.
The capped angular interval uses the same primitives above the
threshold and a dilogarithmic correction below it.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

/-- Upper limit of the simplex coordinate at fixed shifted photon variable. -/
@[expose] noncomputable def i2P2Ul_V (q u : ℝ) : ℝ :=
  if q < u*(1-u) then q*u/(u-q) else 1-u

theorem i2P2Ul_V_slice {q u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    v ∈ Ioo 0 (i2P2Ul_V q u) ↔
      v ∈ Ioo 0 (1-u) ∧ u*v/(u+v) < q := by
  unfold i2P2Ul_V
  have hu0 := hu.1
  split_ifs with h
  · have hd : 0 < u-q := by nlinarith [sq_pos_of_pos hu0]
    have hV : q*u/(u-q) < 1-u := by
      rw [div_lt_iff₀ hd]
      nlinarith
    constructor
    · intro hv
      have hv' : v ∈ Ioo 0 (1-u) := ⟨hv.1, hv.2.trans hV⟩
      exact ⟨hv', (i2P2Ul_low_slice hu hv' h).2 hv.2⟩
    · rintro ⟨hv,hqv⟩
      exact ⟨hv.1, (i2P2Ul_low_slice hu hv h).1 hqv⟩
  · constructor
    · intro hv
      have hv0 := hv.1
      have hK : u*v/(u+v) < u*(1-u) := by
        rw [div_lt_iff₀ (add_pos hu0 hv0)]
        have hprod := mul_pos hu0 (sub_pos.mpr hv.2)
        nlinarith only [mul_pos hu0 hprod]
      exact ⟨hv, hK.trans_le (le_of_not_gt h)⟩
    · exact And.left

/-- The lower endpoint of `s=q-u v` in the simplex slice. -/
theorem i2P2Ul_V_pos {q u : ℝ} (hq : 0 < q) (hu : u ∈ Ioo (0 : ℝ) 1)
    (he : q ≠ u*(1-u)) :
    0 < i2P2Ul_V q u ∧ 0 < q-u*(i2P2Ul_V q u) := by
  have hu0 := hu.1
  unfold i2P2Ul_V
  split_ifs with h
  · have hd : 0 < u-q := by nlinarith [sq_pos_of_pos hu0]
    refine ⟨by positivity, ?_⟩
    rw [show q-u*(q*u/(u-q)) = q*(u*(1-u)-q)/(u-q) by field_simp [hd.ne']; ring]
    exact div_pos (mul_pos hq (sub_pos.mpr h)) hd
  · refine ⟨sub_pos.mpr hu.2, ?_⟩
    exact sub_pos.mpr ((le_of_not_gt h).lt_of_ne he.symm)

/-- Primitive of the angular logarithm over a full angular interval. -/
@[expose] noncomputable def i2P2Ul_fullPrim (s : ℝ) : ℝ :=
  log s ^ 2 / 2 + 2 * log s

private theorem i2P2Ul_fullPrim_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt i2P2Ul_fullPrim ((log s + 2)/s) s := by
  have hl := hasDerivAt_log hs.ne'
  refine (((hl.pow 2).div_const 2).add (hl.const_mul 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- The full length and logarithmic angular primitives on an affine simplex slice. -/
theorem integral_i2P2Ul_full_slice {u q V : ℝ} (hu : 0 < u) (hV : 0 < V)
    (hs : 0 < q-u*V) :
    (∫ v in Ioo 0 V, 1/(q-u*v)) = (log q - log (q-u*V))/u ∧
    (∫ v in Ioo 0 V, i2P2UlThetaPrim (q-u*v) 1 / (q-u*v)) =
      (i2P2Ul_fullPrim q - i2P2Ul_fullPrim (q-u*V))/u := by
  have hpos v (hv : v ∈ Icc 0 V) : 0 < q-u*v :=
    hs.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.le) q)
  have hc : ContinuousOn (fun v => q-u*v) (Icc 0 V) := by fun_prop
  have hL := hc.log fun v hv => (hpos v hv).ne'
  have ha (v : ℝ) : HasDerivAt (fun v => q-u*v) (-u) v := by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul u).const_sub q
  constructor
  · have hcont : ContinuousOn (fun v => 1/(q-u*v)) (Icc 0 V) :=
      continuousOn_const.div hc (fun v hv => (hpos v hv).ne')
    have hd v (hv : v ∈ Icc 0 V) :
        HasDerivAt (fun v => -log (q-u*v)/u) (1/(q-u*v)) v := by
      refine (((ha v).log (hpos v hv).ne').neg.div_const u).congr_deriv ?_
      field_simp [hu.ne', (hpos v hv).ne']
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hV.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (by simpa only [uIcc_of_le hV.le] using hd) (hcont.intervalIntegrable_of_Icc hV.le)]
    simp only [mul_zero, sub_zero]
    ring
  · have hcont : ContinuousOn (fun v => (log (q-u*v)+2)/(q-u*v)) (Icc 0 V) :=
      (hL.add continuousOn_const).div hc (fun v hv => (hpos v hv).ne')
    have hd v (hv : v ∈ Icc 0 V) :
        HasDerivAt (fun v => -i2P2Ul_fullPrim (q-u*v)/u) ((log (q-u*v)+2)/(q-u*v)) v := by
      refine (((i2P2Ul_fullPrim_deriv (hpos v hv)).comp v (ha v)).neg.div_const u).congr_deriv ?_
      field_simp [hu.ne', (hpos v hv).ne']
    simp only [i2P2UlThetaPrim, one_mul, sub_self, log_one, zero_mul, sub_zero, add_zero, mul_one]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hV.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (by simpa only [uIcc_of_le hV.le] using hd) (hcont.intervalIntegrable_of_Icc hV.le)]
    simp only [mul_zero, sub_zero]
    ring

private theorem i2P2Ul_cap_min {u q v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo 0 (1-u)) :
    let K := u*(1-u)
    let A := u*(1-u-v)
    let s := q-u*v
    A = K-u*v ∧ (q < K → min 1 (s/A) = s/A) ∧ (K ≤ q → min 1 (s/A) = 1) := by
  have hA := mul_pos hu.1 (sub_pos.mpr hv.2)
  dsimp only
  constructor
  · ring
  constructor
  · intro h
    apply min_eq_right
    rw [div_le_one hA]
    nlinarith
  · intro h
    apply min_eq_left
    rw [one_le_div hA]
    nlinarith

/-- Length weight after replacing the two capped contributions by twice the first. -/
@[expose] noncomputable def i2P2Ul_W0 (q u : ℝ) : ℝ :=
  let K := u*(1-u)
  let r := q-u*i2P2Ul_V q u
  let T := (K-q)/(1-q/u)
  if q < K then (2*(log K-log T) - (log q-log r))/u
    else (log q-log r)/u

/-- Logarithmic angular weight after the same reflection of the simplex. -/
@[expose] noncomputable def i2P2Ul_W1 (q u : ℝ) : ℝ :=
  let K := u*(1-u)
  let r := q-u*i2P2Ul_V q u
  let T := (K-q)/(1-q/u)
  if q < K then (2*(i2P2Ul_fullPrim K-i2P2Ul_fullPrim T+Li₂ (q/u)-Li₂ (q/K)) -
    (i2P2Ul_fullPrim q-i2P2Ul_fullPrim r))/u
    else (i2P2Ul_fullPrim q-i2P2Ul_fullPrim r)/u

/-- The symmetrized angular weights integrated in the second simplex coordinate. -/
theorem integral_i2P2Ul_sym_slice {u q : ℝ} (hq : 0 < q) (hu : u ∈ Ioo (0 : ℝ) 1)
    (he : q ≠ u*(1-u)) :
    let V := i2P2Ul_V q u
    (∫ v in Ioo 0 V, (2 * min 1 ((q-u*v)/(u*(1-u-v))) - 1)/(q-u*v)) =
      i2P2Ul_W0 q u ∧
    (∫ v in Ioo 0 V,
      (2 * i2P2UlThetaPrim (q-u*v) (min 1 ((q-u*v)/(u*(1-u-v)))) -
        i2P2UlThetaPrim (q-u*v) 1)/(q-u*v)) = i2P2Ul_W1 q u := by
  let V := i2P2Ul_V q u
  let K := u*(1-u)
  obtain ⟨hV, hS⟩ := i2P2Ul_V_pos hq hu he
  have hV' : 0 < V := hV
  have hS' : 0 < q-u*V := hS
  obtain ⟨h0,h1⟩ := integral_i2P2Ul_full_slice hu.1 hV' hS'
  have hs v (hv : v ∈ Icc 0 V) : 0 < q-u*v :=
    hS'.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.1.le) q)
  change _ ∧ _
  by_cases hK : q < K
  · have hVeq : V = q*u/(u-q) := by unfold V i2P2Ul_V; exact ite_eq_left hK
    have hP (v : ℝ) (hv : v ∈ Icc 0 V) : 0 < K-u*v := by
      linarith [hs v hv]
    have hce (v : ℝ) (hv : v ∈ Ioo 0 V) :
        min 1 ((q-u*v)/(u*(1-u-v))) = (q-u*v)/(K-u*v) := by
      have hvt : v ∈ Ioo 0 (1-u) := ((i2P2Ul_V_slice hu).1 hv).1
      obtain ⟨e, hh, _⟩ := i2P2Ul_cap_min hu hvt
      rw [hh hK, e]
    have hqC : ContinuousOn (fun v => q-u*v) (Icc 0 V) := by fun_prop
    have hKC : ContinuousOn (fun v => K-u*v) (Icc 0 V) := by fun_prop
    have hS0 v hv := (hs v hv).ne'
    have hP0 v hv := (hP v hv).ne'
    have hn0 := (continuousOn_const (c := (1 : ℝ))).div hqC hS0
    have hc0 := (hqC.div hKC hP0).div hqC hS0
    have hL := hqC.log hS0
    have hn1 : ContinuousOn (fun v => (log (q-u*v)+2)/(q-u*v)) (Icc 0 V) :=
      (hL.add (continuousOn_const (c := (2 : ℝ)))).div hqC hS0
    let m (v : ℝ) := (q-u*v)/(K-u*v)
    have hm : ContinuousOn m (Icc 0 V) := hqC.div hKC hP0
    have hr : ContinuousOn (fun v => 1-m v) (Icc 0 V) :=
      (continuousOn_const (c := (1 : ℝ))).sub hm
    have hmp v (hv : v ∈ Icc 0 V) : 0 < m v := div_pos (hs v hv) (hP v hv)
    have hmr v (hv : v ∈ Icc 0 V) : 0 < 1-m v :=
      sub_pos.mpr ((div_lt_one (hP v hv)).2 (by linarith))
    have hc1 : ContinuousOn (fun v => i2P2UlThetaPrim (q-u*v) (m v)/(q-u*v))
      (Icc 0 V) := by
      unfold i2P2UlThetaPrim
      exact ((((hm.mul hL).sub (hm.mul (hm.log fun v hv => (hmp v hv).ne'))).add
        (hr.mul (hr.log fun v hv => (hmr v hv).ne'))).add
        ((continuousOn_const (c := (2 : ℝ))).mul hm)).div hqC hS0
    have hn0' : IntegrableOn (fun v => 1/(q-u*v)) (Ioo 0 V) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hV.le).1
      (hn0.intervalIntegrable_of_Icc hV.le)
    have hn1' : IntegrableOn (fun v => i2P2UlThetaPrim (q-u*v) 1/(q-u*v)) (Ioo 0 V) := by
      simpa only [i2P2UlThetaPrim, one_mul, log_one, sub_self, sub_zero, zero_mul, add_zero,
        mul_one, V]
        using (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hV.le).1
          (hn1.intervalIntegrable_of_Icc hV.le)
    have hc0' : IntegrableOn (fun v => ((q-u*v)/(K-u*v))/(q-u*v)) (Ioo 0 V) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hV.le).1
      (hc0.intervalIntegrable_of_Icc hV.le)
    have hc1' : IntegrableOn (fun v => i2P2UlThetaPrim (q-u*v) (m v)/(q-u*v)) (Ioo 0 V) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hV.le).1
      (hc1.intervalIntegrable_of_Icc hV.le)
    constructor
    · have hf (v : ℝ) (hv : v ∈ Ioo 0 V) :
          (2 * min 1 ((q-u*v)/(u*(1-u-v))) - 1)/(q-u*v) =
            2 * (((q-u*v)/(K-u*v))/(q-u*v)) - 1/(q-u*v) := by
        rw [hce v hv]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hf,
        integral_sub (hc0'.const_mul 2) hn0', integral_const_mul, h0]
      rw [hVeq, integral_i2P2Ul_low_length hu hq hK]
      unfold i2P2Ul_W0
      simp only [ite_eq_left (show q < u*(1-u) from hK), ← hVeq]
      ring
    · have hf (v : ℝ) (hv : v ∈ Ioo 0 V) :
          (2 * i2P2UlThetaPrim (q-u*v) (min 1 ((q-u*v)/(u*(1-u-v)))) -
            i2P2UlThetaPrim (q-u*v) 1)/(q-u*v) =
          2*(i2P2UlThetaPrim (q-u*v) (m v)/(q-u*v)) -
            i2P2UlThetaPrim (q-u*v) 1/(q-u*v) := by
        rw [hce v hv]
        unfold m
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hf,
        integral_sub (hc1'.const_mul 2) hn1', integral_const_mul, h1]
      unfold m
      rw [hVeq, integral_i2P2Ul_low_cap hu hq hK]
      unfold i2P2Ul_W1 i2P2Ul_fullPrim
      simp only [ite_eq_left (show q < u*(1-u) from hK), ← hVeq]
      ring
  · have hmin (v : ℝ) (hv : v ∈ Ioo 0 V) :
        min 1 ((q-u*v)/(u*(1-u-v))) = 1 :=
      (i2P2Ul_cap_min hu ((i2P2Ul_V_slice hu).1 hv).1).2.2 (le_of_not_gt hK)
    constructor
    · rw [setIntegral_congr_fun measurableSet_Ioo
          (g := fun v => 1/(q-u*v)) (fun v hv => by rw [hmin v hv]; ring), h0]
      simp only [i2P2Ul_W0, ite_eq_right (show ¬ q < u*(1-u) from hK)]
      rfl
    · rw [setIntegral_congr_fun measurableSet_Ioo
          (g := fun v => i2P2UlThetaPrim (q-u*v) 1/(q-u*v))
          (fun v hv => by rw [hmin v hv]; ring), h1]
      simp only [i2P2Ul_W1, ite_eq_right (show ¬ q < u*(1-u) from hK)]
      rfl

end QED.ThreeLoopD
