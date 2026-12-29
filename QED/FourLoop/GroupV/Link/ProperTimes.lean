/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The Schwinger form of the regulated photon propagators and an integrable bound
-/

@[expose] public section

open QED.WickModel (Params)
open QED.OrderNine (Momentum)
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth)
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.Algebra.DiracTrace (dotV)
open MeasureTheory Set

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Photon-time integrals -/

/-- The squared photon mass in electron mass units. -/
private def photonMassSq (P : Params) : ℝ := (P.mγ / P.m) ^ 2

/-- The squared regulator mass in electron mass units. -/
private def regulatorMassSq (P : Params) : ℝ := (P.Λ / P.m) ^ 2

/-- The Minkowski square of one shifted photon momentum. -/
private def photonDot (b : ℝ) (v : Momentum) : ℂ :=
  dotV (shiftedBy b v) (shiftedBy b v)

/-- The shift subtracts its square from the Euclidean sum of squares in the real part. -/
private theorem photonDot_re (b : ℝ) (v : Momentum) :
    (photonDot b v).re = (∑ j, (v j) ^ 2) - b ^ 2 := by
  have hmetric (j k : Fin 4) : (QED.Minkowski.metric j k : ℂ) =
      if j = k then (if j = 0 then -1 else 1) else 0 := by
    simp only [QED.Minkowski.metric, apply_ite Complex.ofReal, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_zero]
  unfold photonDot dotV
  simp only [hmetric, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Complex.re_sum]
  calc
    _ = ∑ j : Fin 4, ((v j) ^ 2 - if j = 0 then b ^ 2 else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = 0
      · simp [shiftedBy, hj, Complex.mul_re, Complex.mul_im, pow_two]
        ring
      · simp [shiftedBy, hj, Complex.mul_re, pow_two]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

/-- The contour shift is smaller than the photon mass, which is smaller than the regulator. -/
private theorem photon_mass_gaps (P : Params) (hP : Physical P) :
    0 < photonMassSq P - (contourShift P) ^ 2 ∧ photonMassSq P < regulatorMassSq P := by
  have hγ : 0 < P.mγ / P.m := div_pos hP.hγ hP.hm
  have hΛ : P.mγ / P.m < P.Λ / P.m := div_lt_div_of_pos_right hP.hL hP.hm
  have hhalf : P.mγ / (2 * P.m) = (P.mγ / P.m) / 2 := by ring
  have hb₀ : 0 ≤ contourShift P := by
    unfold contourShift
    rw [hhalf]
    exact le_min (by norm_num) (by positivity)
  have hb : contourShift P < P.mγ / P.m := by
    refine (min_le_right _ _).trans_lt ?_
    rw [hhalf]
    linarith
  exact ⟨sub_pos.mpr (pow_lt_pow_left₀ hb hb₀ (by decide)),
    pow_lt_pow_left₀ hΛ hγ.le (by decide)⟩

/-- The lighter mass gives a positive exponential decay rate at every momentum. -/
private theorem photon_rate_pos (P : Params) (hP : Physical P) (v : Momentum) :
    0 < (photonDot (contourShift P) v).re + photonMassSq P := by
  have hsq : 0 ≤ ∑ j, (v j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
  rw [photonDot_re]
  linarith [(photon_mass_gaps P hP).1]

/-- The regulated factor of one Schwinger parameter, after the parameter in the Gaussian factor is
cancelled. -/
private def photonTime (a c : ℝ) (d : ℂ) (t : ℝ) : ℂ :=
  (((Real.exp (-(a * t)) - Real.exp (-(c * t)) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * d)) / (Real.pi : ℂ) ^ 2

/-- The regulator times the Gaussian exponential adds the squared masses to the rates. -/
private theorem photonTime_eq_exp_sub (a c : ℝ) (d : ℂ) (t : ℝ) :
    photonTime a c d t =
      (Complex.exp (-(d + (a : ℂ)) * t) - Complex.exp (-(d + (c : ℂ)) * t)) /
        (Real.pi : ℂ) ^ 2 := by
  have h (r : ℝ) : Complex.exp (-((r : ℂ) * t)) * Complex.exp (-(t : ℂ) * d) =
      Complex.exp (-(d + (r : ℂ)) * t) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [photonTime, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_mul, sub_mul, h]

/-- Each regulated time factor is integrable and its Laplace transform is a resolvent difference.
-/
private theorem integrate_photonTime {a c : ℝ} {d : ℂ} (ha : 0 < d.re + a) (hac : a ≤ c) :
    IntegrableOn (photonTime a c d) (Ioi 0) ∧
      (∫ t in Ioi 0, photonTime a c d t) =
        ((d + (a : ℂ))⁻¹ - (d + (c : ℂ))⁻¹) / (Real.pi : ℂ) ^ 2 := by
  have ha' : (-(d + (a : ℂ))).re < 0 := by
    simpa only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, neg_lt_zero] using ha
  have hc' : (-(d + (c : ℂ))).re < 0 := by
    have hc : 0 < d.re + c := by linarith
    simpa only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, neg_lt_zero] using hc
  have hia := integrableOn_exp_mul_complex_Ioi ha' 0
  have hic := integrableOn_exp_mul_complex_Ioi hc' 0
  rw [show photonTime a c d = (fun t : ℝ =>
    (Complex.exp (-(d + (a : ℂ)) * t) - Complex.exp (-(d + (c : ℂ)) * t)) /
      (Real.pi : ℂ) ^ 2) from funext (photonTime_eq_exp_sub a c d)]
  refine ⟨(hia.sub hic).div_const _, ?_⟩
  rw [integral_div, integral_sub hia hic, integral_exp_mul_complex_Ioi ha',
    integral_exp_mul_complex_Ioi hc']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- For positive Schwinger parameters, each parameter in the Gaussian factor cancels one in the
denominator. -/
private theorem photonTime_prod_eq (P : Params) (u : PlacedWord) (x : Reference.PhotonMomenta u.w)
    {s : PhotonTimes u.photons} (hs : s ∈ orth ↥u.photons) :
    regulatorFactor P u.photons s * heatWeight u (extendTimes u.photons s) (contourShift P) x =
      ∏ i, photonTime (photonMassSq P) (regulatorMassSq P) (photonDot (contourShift P) (x i)) (s i)
          := by
  unfold regulatorFactor heatWeight setERegulator
  simp only [← Finset.prod_coe_sort u.photons, Complex.ofReal_div, Complex.ofReal_prod]
  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have htime : extendTimes u.photons s i = s i := by simp [extendTimes, i.property]
  have hi : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_orth.mp hs i).ne'
  rw [htime]
  unfold photonTime photonMassSq regulatorMassSq photonDot
  rw [← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hi, div_mul_eq_mul_div₀]

/-- Volume restricted to the open orthant is the product of half-line measures. -/
private theorem volume_restrict_orth (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (orth ι) =
      Measure.pi (fun _ : ι => (volume : Measure ℝ).restrict (Ioi 0)) := by
  rw [orth, volume_pi, Measure.restrict_pi_pi]

/-- **The Schwinger form of the regulated photon propagators**, at fixed momenta. -/
theorem integral_regulated_heatWeight : IntegralRegulatedHeatWeight := by
  intro P hP u x
  let f : ↥u.photons → ℝ → ℂ := fun i =>
    photonTime (photonMassSq P) (regulatorMassSq P) (photonDot (contourShift P) (x i))
  have heq : EqOn (fun s => regulatorFactor P u.photons s * heatWeight u (extendTimes u.photons s)
      (contourShift P) x)
      (fun s => ∏ i, f i (s i)) (orth ↥u.photons) := fun _ hs => photonTime_prod_eq P u x hs
  have hsingle (i : ↥u.photons) := integrate_photonTime (photon_rate_pos P hP (x i))
    (photon_mass_gaps P hP).2.le
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_orth
    rw [IntegrableOn, volume_restrict_orth]
    exact Integrable.fintype_prod (fun i => (hsingle i).1)
  · rw [setIntegral_congr_fun measurableSet_orth heq, volume_restrict_orth,
      integral_fintype_prod_eq_prod f]
    unfold regulatedPhotons photonWeight
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simpa only [f, photonMassSq, regulatorMassSq, photonDot, Complex.ofReal_pow] using (hsingle i).2

/-- The positive regulator difference leaves the real exponential rates in the norm. -/
private theorem photonTime_norm {a c : ℝ} {d : ℂ} {t : ℝ} (hac : a ≤ c) (ht : 0 ≤ t) :
    ‖photonTime a c d t‖ =
      (Real.exp (-(d.re + a) * t) - Real.exp (-(d.re + c) * t)) / Real.pi ^ 2 := by
  have hreg : 0 ≤ Real.exp (-(a * t)) - Real.exp (-(c * t)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hac ht)))
  have hexp (r : ℝ) : Real.exp (-(r * t)) * Real.exp (-t * d.re) =
      Real.exp (-(d.re + r) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [photonTime, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hreg, norm_pow, abs_of_pos Real.pi_pos, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero, sub_mul, hexp]

/-- The norm integral is the difference of the inverses of the two real decay rates. -/
private theorem integral_norm_photonTime {a c : ℝ} {d : ℂ} (ha : 0 < d.re + a) (hac : a ≤ c) :
    (∫ t in Ioi 0, ‖photonTime a c d t‖) =
      ((d.re + a)⁻¹ - (d.re + c)⁻¹) / Real.pi ^ 2 := by
  have ha' : -(d.re + a) < 0 := neg_lt_zero.mpr ha
  have hc' : -(d.re + c) < 0 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => photonTime_norm hac (mem_Ioi.mp ht).le),
    integral_div, integral_sub (integrableOn_exp_mul_Ioi ha' 0) (integrableOn_exp_mul_Ioi hc' 0),
    integral_exp_mul_Ioi ha', integral_exp_mul_Ioi hc']
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- The squared sup norm of a momentum is at most its Euclidean sum of squares. -/
private theorem momentum_norm_sq_le_sum (v : Momentum) : ‖v‖ ^ 2 ≤ ∑ j, (v j) ^ 2 := by
  let S : ℝ := ∑ j, (v j) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
  have hv : ‖v‖ ≤ Real.sqrt S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr (fun j => ?_)
    have hj : (v j) ^ 2 ≤ S :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
    rw [← Real.sqrt_sq (norm_nonneg (v j))]
    exact Real.sqrt_le_sqrt (by simpa only [Real.norm_eq_abs, sq_abs] using hj)
  calc
    ‖v‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    _ = S := Real.sq_sqrt hS

/-- Subtracting the resolvents gives two denominator factors with the same lower bound. -/
private theorem resolvent_le {a c S y : ℝ} (ha : 0 < a) (hac : a < c) (hy : 0 ≤ y) (hyS : y ≤ S) :
    ((S + a)⁻¹ - (S + c)⁻¹) / Real.pi ^ 2 ≤
      ((c - a) / Real.pi ^ 2 / (min 1 a) ^ 2) * (1 + y)⁻¹ ^ 2 := by
  let k : ℝ := min 1 a
  have hk : 0 < k := lt_min zero_lt_one ha
  have hy' : 0 < 1 + y := by linarith
  have hbase : 0 < k * (1 + y) := mul_pos hk hy'
  have hA : k * (1 + y) ≤ S + a := by
    have hk₁ : k ≤ 1 := min_le_left _ _
    have hka : k ≤ a := min_le_right _ _
    have hky : k * y ≤ 1 * y := mul_le_mul_of_nonneg_right hk₁ hy
    linarith
  have hC : k * (1 + y) ≤ S + c := hA.trans (by linarith)
  have hApos := hbase.trans_le hA
  have hCpos := hbase.trans_le hC
  rw [inv_sub_inv hApos.ne' hCpos.ne', show S + c - (S + a) = c - a by ring]
  calc
    _ ≤ (c - a) / (k * (1 + y)) ^ 2 / Real.pi ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hac.le) (sq_pos_of_pos hbase)
      simpa only [pow_two] using mul_le_mul hA hC hbase.le hApos.le
    _ = _ := by
      change (c - a) / (k * (1 + y)) ^ 2 / Real.pi ^ 2 =
        ((c - a) / Real.pi ^ 2 / k ^ 2) * (1 + y)⁻¹ ^ 2
      field_simp [hk.ne', hy'.ne', Real.pi_ne_zero]

/-- The integral of the absolute value over the Schwinger parameters decays with the fourth power
of each momentum. -/
theorem integral_norm_heatWeight_le : IntegralNormHeatWeightLe := by
  intro P hP u
  let a := photonMassSq P - (contourShift P) ^ 2
  let c := regulatorMassSq P - (contourShift P) ^ 2
  let K := (c - a) / Real.pi ^ 2 / (min 1 a) ^ 2
  have hm := photon_mass_gaps P hP
  have ha : 0 < a := hm.1
  have hac : a < c := sub_lt_sub_right hm.2 _
  have hK : 0 < K := div_pos (div_pos (sub_pos.mpr hac) (pow_pos Real.pi_pos _))
    (pow_pos (lt_min zero_lt_one ha) _)
  have hsingle (v : Momentum) :
      (∫ t in Ioi 0, ‖photonTime (photonMassSq P) (regulatorMassSq P) (photonDot (contourShift P)
          v) t‖) ≤
        K * (1 + ‖v‖ ^ 2)⁻¹ ^ 2 := by
    let S : ℝ := ∑ j, (v j) ^ 2
    have hrate (r : ℝ) : (photonDot (contourShift P) v).re + r = S + (r - (contourShift P) ^ 2) :=
        by
      rw [photonDot_re]
      dsimp only [S]
      ring
    rw [integral_norm_photonTime (photon_rate_pos P hP v) hm.2.le, hrate, hrate]
    exact resolvent_le ha hac (sq_nonneg _) (momentum_norm_sq_le_sum v)
  refine ⟨K ^ Fintype.card ↥u.photons, pow_pos hK _, fun x => ?_⟩
  let f : ↥u.photons → ℝ → ℂ := fun i =>
    photonTime (photonMassSq P) (regulatorMassSq P) (photonDot (contourShift P) (x i))
  calc
    _ = ∫ s in orth ↥u.photons, ∏ i, ‖f i (s i)‖ := by
      refine setIntegral_congr_fun measurableSet_orth (fun s hs => ?_)
      rw [photonTime_prod_eq P u x hs, norm_prod]
      rfl
    _ = ∏ i, ∫ t in Ioi 0, ‖f i t‖ := by
      rw [volume_restrict_orth]
      exact integral_fintype_prod_eq_prod (fun i t => ‖f i t‖)
    _ ≤ ∏ i, K * (1 + ‖x i‖ ^ 2)⁻¹ ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun i _ => hsingle (x i))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rfl

/-! ## Momentum majorant -/

/-- The momentum majorant is continuous, since both inverse bases are positive. -/
private theorem continuous_major (w : List Photon) : Continuous (majorant w) := by
  unfold majorant momentumSize
  have h := (show Continuous (fun x : Reference.PhotonMomenta w => 1 + ‖x‖) by fun_prop).inv₀
    (fun _ => by positivity)
  refine h.mul (continuous_finsetProd _ (fun i _ => ?_))
  exact ((show Continuous (fun x : Reference.PhotonMomenta w => 1 + ‖x i‖ ^ 2) by fun_prop).inv₀
    (fun _ => by positivity)).pow 2

/-- Distribute the inverse of the full momentum size across all photon momenta. -/
private theorem size_inv_le_prod (w : List Photon) (x : Reference.PhotonMomenta w) {δ : ℝ}
    (hδ : 0 ≤ δ) (hcard : δ * (Fintype.card ↥w.toFinset : ℝ) = 1) :
    (momentumSize w x)⁻¹ ≤ ∏ i, (1 + ‖x i‖ ^ 2) ^ (-δ / 2) := by
  have hsize : 0 < momentumSize w x := by unfold momentumSize; positivity
  have hpoint (i : ↥w.toFinset) : (momentumSize w x) ^ (-δ) ≤ (1 + ‖x i‖ ^ 2) ^ (-δ / 2) := by
    have hsq : 1 + ‖x i‖ ^ 2 ≤ (momentumSize w x) ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg (x i)) (norm_le_pi_norm x i) 2
      unfold momentumSize
      nlinarith [norm_nonneg x]
    calc
      _ = ((momentumSize w x) ^ (2 : ℕ)) ^ (-δ / 2) := by
        rw [← Real.rpow_natCast_mul hsize.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
  calc
    (momentumSize w x)⁻¹ = ∏ _i : ↥w.toFinset, (momentumSize w x) ^ (-δ) := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hsize.le,
        Finset.card_univ, neg_mul, hcard, Real.rpow_neg_one]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hsize.le _) (fun i _ => hpoint i)

/-- The single-momentum weight is integrable at every exponent strictly above the dimension. -/
private theorem integrable_momentum_weight {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun v : Momentum => (1 + ‖v‖ ^ 2) ^ (-(4 + δ) / 2)) := by
  apply integrable_rpow_neg_one_add_norm_sq
  change (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < 4 + δ
  rw [Module.finrank_pi]
  simpa using (show (4 : ℝ) < 4 + δ by linarith)

/-- The bound `majorant` is integrable, for each word. -/
theorem integrable_majorant : IntegrableMajorant := by
  intro w
  cases isEmpty_or_nonempty ↥w.toFinset with
  | inl h =>
    let _ : IsEmpty ↥w.toFinset := h
    have hempty : Integrable (fun x : Reference.PhotonMomenta w => ∏ _i : ↥w.toFinset, (0 : ℝ)) :=
      Integrable.fintype_prod (f := fun (_i : ↥w.toFinset) (_v : Momentum) => (0 : ℝ))
        (fun _ => integrable_zero _ _ _)
    convert hempty using 1
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [majorant, momentumSize, hx]
  | inr h =>
    let _ : Nonempty ↥w.toFinset := h
    let δ : ℝ := (Fintype.card ↥w.toFinset : ℝ)⁻¹
    have hn : (0 : ℝ) < (Fintype.card ↥w.toFinset : ℝ) := by exact_mod_cast Fintype.card_pos
    have hδ : 0 < δ := inv_pos.mpr hn
    have hcard : δ * (Fintype.card ↥w.toFinset : ℝ) = 1 := inv_mul_cancel₀ hn.ne'
    have hprod : Integrable (fun x : Reference.PhotonMomenta w => ∏ i, (1 + ‖x i‖ ^ 2) ^ (-(4 +
        δ) / 2)) :=
      Integrable.fintype_prod (fun _ => integrable_momentum_weight hδ)
    refine hprod.mono' (continuous_major w).aestronglyMeasurable (.of_forall fun x => ?_)
    have hnonneg : 0 ≤ majorant w x := by unfold majorant momentumSize; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, majorant]
    refine (mul_le_mul_of_nonneg_right (size_inv_le_prod w x hδ.le hcard) (by positivity)).trans_eq
        ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    let B : ℝ := 1 + ‖x i‖ ^ 2
    change B ^ (-δ / 2) * B⁻¹ ^ 2 = B ^ (-(4 + δ) / 2)
    have hB : 0 < B := by dsimp [B]; positivity
    rw [← Real.rpow_neg_one B, ← Real.rpow_natCast (B ^ (-1 : ℝ)) 2,
      ← Real.rpow_mul hB.le, ← Real.rpow_add hB]
    congr 1
    push_cast
    ring

end

end QED.FourLoop.GroupV.Link
