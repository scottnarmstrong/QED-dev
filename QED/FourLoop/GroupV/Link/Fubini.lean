/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Topology.Instances.TrivSqZeroExt
public import QED.FourLoop.GroupV.Link.Bounds
public import QED.FourLoop.GroupV.Link.ReferenceSum
public import QED.FourLoop.GroupV.Link.Contour
public import QED.FourLoop.GroupV.Link.ProperTimes

/-!
# From the integral over the Schwinger parameters to the momentum integral
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.DimReg.DilVal (orth)
open QED.ThreeLoopE.SetEShp (measurable_setERegulator)
open MeasureTheory Set
open scoped Classical
open QED.WickModel (Params)
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Extending the times inserts constants in the unused coordinates. -/
private theorem continuous_extend (T : Finset Photon) : Continuous (extendTimes T) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ T
  · simpa only [extendTimes, dite_eq_left hi] using (continuous_apply (⟨i, hi⟩ : ↥T))
  · simp only [extendTimes, dite_eq_right hi]
    exact continuous_const

/-- The regulator and the product of time coordinates form a measurable quotient. -/
private theorem measurable_factor (P : Params) (T : Finset Photon) :
    Measurable (regulatorFactor P T) := by
  have he := continuous_extend T
  have hprod : Measurable (fun s : PhotonTimes T => ∏ i ∈ T, extendTimes T s i) :=
    Finset.measurable_fun_prod _ fun i _ => ((continuous_apply i).comp he).measurable
  exact Complex.measurable_ofReal.comp
    (((measurable_setERegulator T P.m (P.mγ, P.Λ)).comp he.measurable).div hprod)

/-- Moving the temporal coordinate is continuous in the real momentum. -/
private theorem continuous_incomingAt (b : ℝ) : Continuous (shiftedBy b) := by
  refine continuous_pi fun μ => ?_
  have h : Continuous (fun v : Momentum => (v μ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) μ)
  by_cases hμ : μ = 0
  · simp only [shiftedBy, ite_eq_left hμ]
    exact continuous_const.add (h.const_mul Complex.I)
  · simpa only [shiftedBy, ite_eq_right hμ] using h

/-- A routed momentum is a finite sum of continuous coordinate maps. -/
private theorem continuous_mom (u : PlacedWord) (z b : ℝ) (i : ℕ) :
    Continuous (fun x : Reference.PhotonMomenta u.w => lineMomentum u z (shiftedMomenta u.w b x) i)
        := by
  unfold lineMomentum
  refine continuous_const.sub (continuous_finsetSum _ fun l _ => ?_)
  by_cases hl : (u.sites.take (i + 1)).count (some l.val) = 1
  · have hmem : (l : Photon) ∈ u.w.toFinset := l.property
    simp only [ite_eq_left hl, shiftedMomenta, dite_eq_left hmem]
    exact (continuous_incomingAt b).comp (continuous_apply (A := fun _ : ↥u.photons => Momentum) l)
  · simp only [ite_eq_right hl]
    exact continuous_const

/-- The Minkowski product is continuous on continuous momentum families. -/
private theorem continuous_dotV {X : Type*} [TopologicalSpace X] {p r : X →
    Reference.ComplexMomentum}
    (hp : Continuous p) (hr : Continuous r) :
    Continuous (fun x => dotV (p x) (r x)) := by
  unfold dotV
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul ((continuous_apply i).comp hp)).mul ((continuous_apply j).comp hr)

/-- The Gaussian factors are continuous in the Schwinger parameters and the loop momenta together.
-/
private theorem continuous_heat (u : PlacedWord) (b : ℝ) :
    Continuous (fun y : PhotonTimes u.photons × Reference.PhotonMomenta u.w => heatWeight u
        (extendTimes u.photons y.1) b y.2) := by
  unfold heatWeight
  refine continuous_finsetProd _ fun i _ => ?_
  have ht := Complex.continuous_ofReal.comp
    (((continuous_apply (i : Photon)).comp (continuous_extend u.photons)).comp
      (continuous_fst : Continuous (Prod.fst : PhotonTimes u.photons × Reference.PhotonMomenta u.w
          → PhotonTimes u.photons)))
  have hx := (continuous_incomingAt b).comp
    ((continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : PhotonTimes u.photons × Reference.PhotonMomenta u.w
          → Reference.PhotonMomenta u.w)))
  exact (ht.div_const _).mul (Complex.continuous_exp.comp (ht.neg.mul (continuous_dotV hx hx)))

/-- Both propagator components are continuous where the denominator is nonzero. -/
private theorem continuous_seCtProp {X : Type*} [TopologicalSpace X] {p : X →
    Reference.ComplexMomentum}
    (hp : Continuous p) (c : ℂ) (a : Fin 3)
    (hden : ∀ x, dotV (p x) (p x) + 1 ≠ 0) :
    Continuous (fun x => seCtProp c (p x) a) := by
  have hnum : Continuous (fun x => sdUnitNumerator (p x)) := by
    unfold sdUnitNumerator slashV
    refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp hp)).smul continuous_const
  have hprop : Continuous (fun x => (dotV (p x) (p x) + 1)⁻¹ • sdUnitNumerator (p x)) :=
    (((continuous_dotV hp hp).add continuous_const).inv₀ hden).smul hnum
  exact hprop.prodMk (((hprop.mul continuous_const).mul hprop).const_smul c).neg

/-- The product of a finite list of continuous factors in reversed order is continuous. -/
private theorem continuous_reverse_prod {X M : Type*} [TopologicalSpace X] [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] {n : ℕ} {f : Fin n → X → M}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => (List.ofFn fun i => f i x).reverse.prod) := by
  simpa only [List.ofFn_eq_map, List.map_reverse] using
    (continuous_list_prod (f := f) (List.finRange n).reverse fun i _ => hf i)

/-- Each line matrix is a finite sum of ordered products of continuous line factors. -/
private theorem continuous_lineMatrix (u : PlacedWord) (a : u.Insertions) (z b : ℝ)
    (hb : 0 < b)
    (hden : ∀ (x : Reference.PhotonMomenta u.w) (i : ℕ), i + 1 < u.sites.length →
      b / 2 ≤ (dotV (lineMomentum u z (shiftedMomenta u.w b x) i) (lineMomentum u z (shiftedMomenta
          u.w b x) i) + 1).re)
    (d : Fin 3) (μ : Fin 4) :
    Continuous (fun x => lineMatrix u z (shiftedMomenta u.w b x) 1 (bareLine u a) d μ) := by
  unfold lineMatrix
  refine continuous_finsetSum _ fun r _ => Continuous.fun_const_smul ?_ (∏ l,
      sdTraceMetricSign (r l))
  refine continuous_reverse_prod fun i => ?_
  have hi := i.isLt
  by_cases hlast : i.val + 1 = u.sites.length
  · simp only [ite_eq_left hlast]
    exact continuous_const
  · have hlt : i.val + 1 < u.sites.length := lt_of_le_of_ne (Nat.succ_le_of_lt hi) hlast
    have hprop := continuous_seCtProp (continuous_mom u z b i.val) (transferCoeff u i.val) d
      (fun x hzero => by
        have hx := hden x i.val hlt
        rw [hzero, Complex.zero_re] at hx
        exact (not_lt_of_ge hx) (half_pos hb))
    simp only [ite_eq_right hlast, bareLine, dite_eq_left hi]
    exact (hprop.neg.pow _).mul continuous_const

/-- The projections of the line matrices preserve continuity on the safe contour. -/
private theorem continuous_spin (h02 : HalfShiftLeReDenominator) (q : Projection) (u :
    PlacedWord) (hu : PlacedWord.IsFor u q)
    (a : u.Insertions) (z b : ℝ) (hb : 0 < b) (hb' : b ≤ 1 / 16) (hz : |z - 1| < b / 2) :
    Continuous (spinFactor q u a z b) := by
  have hmat := continuous_lineMatrix u a z b hb (h02 q u hu b z hb hb' hz)
  have hV (μ : Fin 4) := TrivSqZeroExt.continuous_fst.comp (hmat 0 μ)
  have hW (d : Fin 3) (μ : Fin 4) := TrivSqZeroExt.continuous_snd.comp (hmat d μ)
  unfold spinFactor
  by_cases hq : q = .pauli
  · simp only [projection, ite_eq_left hq, seCovPauliValue]
    refine (Continuous.sub ?_ (continuous_const.mul ?_)).div_const _
    · refine continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun μ _ => ?_
      exact ((continuous_const.mul (hW d μ)).matrix_trace).add
        (continuous_const.mul ((continuous_const.mul (hV μ)).matrix_trace))
    · exact continuous_finsetSum _ fun μ _ => (continuous_const.mul (hV μ)).matrix_trace
  · simp only [projection, ite_eq_right hq]
    exact ((continuous_const.mul (hV 0)).matrix_trace).div_const _

/-- Integrating the joint norm in time leaves a multiple of the momentum majorant. -/
private theorem joint_norm_integral_le (P : Params) (q : Projection) (z : ℝ) (u : PlacedWord)
    (a : u.Insertions) (x : Reference.PhotonMomenta u.w) {C D : ℝ} (hC : 0 < C)
    (hspin : ‖spinFactor q u a z (contourShift P) x‖ ≤ C / momentumSize u.w x)
    (htime : (∫ s in orth (↥u.photons), ‖regulatorFactor P u.photons s * heatWeight u (extendTimes
        u.photons s) (contourShift P) x‖) ≤
      D * ∏ i, (1 + ‖x i‖ ^ 2)⁻¹ ^ 2) :
    (∫ s in orth (↥u.photons), ‖jointIntegrand P q z u a (s, x)‖) ≤ (C * D) * majorant u.w x := by
  let timeNorm := ∫ s in orth (↥u.photons), ‖regulatorFactor P u.photons s * heatWeight u
      (extendTimes u.photons s) (contourShift P) x‖
  let weight := ∏ i, (1 + ‖x i‖ ^ 2)⁻¹ ^ 2
  have htimeNorm : 0 ≤ timeNorm := integral_nonneg fun _ => norm_nonneg _
  have hdecay : 0 ≤ C / momentumSize u.w x := by
    unfold momentumSize
    positivity
  calc
    _ = timeNorm * ‖spinFactor q u a z (contourShift P) x‖ := by
      simp only [timeNorm, jointIntegrand, ← mul_assoc, norm_mul, integral_mul_const]
    _ ≤ (D * weight) * (C / momentumSize u.w x) :=
      (mul_le_mul_of_nonneg_left hspin htimeNorm).trans
        (mul_le_mul_of_nonneg_right htime hdecay)
    _ = _ := by
      rw [majorant, div_eq_mul_inv]
      dsimp only [weight]
      ac_rfl

/-- Absolute convergence in the Schwinger parameters and the momenta together; from the statements
it depends on. -/
private theorem integrable_jointIntegrand_of : ContourShiftBounds → HalfShiftLeReDenominator →
    NormSpinFactorLe → IntegralRegulatedHeatWeight → IntegralNormHeatWeightLe →
        IntegrableMajorant → IntegrableJointIntegrand := by
  intro h01 h02 h03 h06 h07 h08 P hP q u hu a ha z hz
  obtain ⟨hb, hb', _⟩ := h01 P hP
  obtain ⟨C, hC, hspin⟩ := h03 P hP q u hu a ha
  obtain ⟨D, _, htime⟩ := h07 P hP u
  let μ : Measure (PhotonTimes u.photons) := volume.restrict (orth (↥u.photons))
  have hfactor := (measurable_factor P u.photons).comp (measurable_fst :
    Measurable (Prod.fst : PhotonTimes u.photons × Reference.PhotonMomenta u.w →
        PhotonTimes u.photons))
  have hspinMeas := (continuous_spin h02 q u hu a z (contourShift P) hb hb' hz.1).measurable.comp
    (measurable_snd : Measurable (Prod.snd : PhotonTimes u.photons × Reference.PhotonMomenta u.w →
        Reference.PhotonMomenta u.w))
  have hmeas : AEStronglyMeasurable (jointIntegrand P q z u a) (μ.prod volume) :=
    (hfactor.mul ((continuous_heat u (contourShift P)).measurable.mul
        hspinMeas)).aestronglyMeasurable
  have hjoint : Integrable (jointIntegrand P q z u a) (μ.prod volume) := by
    refine (integrable_prod_iff' hmeas).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
    · have hx : Integrable (fun s => regulatorFactor P u.photons s * heatWeight u (extendTimes
        u.photons s) (contourShift P) x) μ :=
        (h06 P hP u x).1
      simpa only [jointIntegrand, mul_assoc] using hx.mul_const (spinFactor q u a z (contourShift
          P) x)
    · refine ((h08 u.w).const_mul (C * D)).mono' hmeas.norm.prod_swap.integral_prod_right' ?_
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact joint_norm_integral_le P q z u a x hC (hspin z hz x) (htime x)
  constructor
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hjoint
  · refine hjoint.integral_prod_right.congr (ae_of_all _ fun x => ?_)
    change (∫ s in orth (↥u.photons), jointIntegrand P q z u a (s, x)) = bareIntegrand P q z u a x
    simp only [jointIntegrand, ← mul_assoc, integral_mul_const, (h06 P hP u x).2, bareIntegrand]

/-- **Decay of the electron line**: it is bounded by a constant over the size of the largest
momentum. -/
private theorem norm_spinFactor_le : NormSpinFactorLe :=
    norm_spinFactor_le_of half_shift_le_re_denominator

/-- **Absolute convergence in the Schwinger parameters and the momenta together.** -/
theorem integrable_jointIntegrand : IntegrableJointIntegrand :=
    integrable_jointIntegrand_of contourShift_bounds half_shift_le_re_denominator
        norm_spinFactor_le integral_regulated_heatWeight integral_norm_heatWeight_le
            integrable_majorant

/-- Positive Schwinger parameters, extended by ones, are positive. -/
private theorem extend_mem_orth_aux {T : Finset Photon} {s : PhotonTimes T} (hs : s ∈ orth (↥T)) :
    extendTimes T s ∈ orth Photon := by
  rw [mem_orth] at hs ⊢
  intro i
  by_cases hi : i ∈ T
  · simpa only [extendTimes, dite_eq_left hi] using hs ⟨i, hi⟩
  · simpa only [extendTimes, dite_eq_right hi] using (zero_lt_one : (0 : ℝ) < 1)

/-- The integral of the joint integrand over the Schwinger parameters is the regulated integrand. -/
private theorem integral_joint_time (h06 : IntegralRegulatedHeatWeight) (P : Params) (hP :
    Physical P)
    (q : Projection) (z : ℝ) (u : PlacedWord) (a : u.Insertions) (x : Reference.PhotonMomenta u.w) :
    (∫ s in orth (↥u.photons), jointIntegrand P q z u a (s, x)) = bareIntegrand P q z u a x := by
  simp only [jointIntegrand, bareIntegrand, ← mul_assoc, integral_mul_const, (h06 P hP u x).2]

/-- The integral over the Schwinger parameters of a word with mass insertions is its value at fixed
regulators; from the statements it depends on. -/
private theorem timeIntegral_eq_bareValue_of : ContourShiftBounds →
    IntegralEqIntegralContourShift → IntegralRegulatedHeatWeight → IntegrableJointIntegrand →
        TimeIntegralEqBareValue := by
  intro h01 h05 h06 h09 P hP q u hu a ha z hz
  let μ : Measure (PhotonTimes u.photons) := volume.restrict (orth (↥u.photons))
  let ν : Measure (Reference.PhotonMomenta u.w) := volume
  let f (t : Times) : ℂ := ∫ x, heatWeight u t (1/16) x * spinFactor q u a z (1/16) x
  have hJoint : Integrable (jointIntegrand P q z u a) (μ.prod ν) := by
    have h := (h09 P hP q u hu a ha z hz).1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at h
    exact h
  have hSlices : regulated P u.photons f =ᵐ[μ] (fun s => ∫ x, jointIntegrand P q z u a (s, x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_orth (ι := ↥u.photons))]
      with s hs
    have hb : (1/16 : ℝ) ∈ Icc (contourShift P) (1/16) := ⟨(h01 P hP).2.1, le_rfl⟩
    have hShift :=
      (h05 P hP q u hu a ha z hz (extendTimes u.photons s) (extend_mem_orth_aux hs) (1/16) hb).2
    simp only [regulated, f, jointIntegrand, integral_const_mul, hShift]
  refine ⟨hJoint.integral_prod_left.congr hSlices.symm, ?_⟩
  calc
    timeIntegral P u.photons f = ∫ s, (∫ x, jointIntegrand P q z u a (s, x)) ∂μ :=
      integral_congr_ae hSlices
    _ = ∫ y, jointIntegrand P q z u a y ∂(μ.prod ν) := (integral_prod _ hJoint).symm
    _ = ∫ x, (∫ s, jointIntegrand P q z u a (s, x) ∂μ) := integral_prod_symm _ hJoint
    _ = bareValue P q z u a :=
      integral_congr_ae (Filter.Eventually.of_forall (integral_joint_time h06 P hP q z u a))

/-- The members of `massOrders j k` are allowed if photons and insertions together are at most four.
-/
theorem allowed_of_mem_jets {u : PlacedWord} {j k : ℕ} {a : u.Insertions}
    (hDegree : u.photonCount + j + k ≤ 4) (ha : a ∈ u.massOrders j k) : u.IsAllowed a := by
  simp only [PlacedWord.massOrders, Reference.massOrders, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
  obtain ⟨hLast, hLeft, hRight⟩ := ha
  have hExtras : u.insertionCount a = j + k := by
    rw [← hLeft, ← hRight, ← Finset.sum_add_distrib]
    unfold PlacedWord.insertionCount
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i.val < u.cut
    · simp [hi, Nat.not_le.mpr hi]
    · simp [hi, Nat.le_of_not_gt hi]
  exact ⟨hLast, by simpa only [hExtras, ← Nat.add_assoc] using hDegree⟩

/-- A word without an external vertex has no mass insertions after the external vertex. -/
theorem jets_eq_empty_of_no_probe {u : PlacedWord} {j k : ℕ} (hp : u.p = none)
    (hk : k ≠ 0) : u.massOrders j k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  simp only [PlacedWord.massOrders, Reference.massOrders, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
  apply hk
  rw [← ha.2.2]
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val < u.cut := by simp [PlacedWord.cut, hp]
  exact ite_eq_right (Nat.not_le.mpr hi)

/-- At the specified energy the reference word is the integral of the bare kernel. -/
private theorem reference_word_eq_integral (h04 : ReferenceIntegrandEqSum) {P : Params} {q :
    Projection} {u : PlacedWord}
    (hu : u.IsFor q) {j k : ℕ} (hDegree : u.photonCount + j + k ≤ 4)
    {z : ℝ} (hz : IsNearShell P q z) (t : Times) :
    timeValue Reference.values q z u j k t = ∫ x, referenceIntegrand q z u j k t x := by
  have hProbe := hu.2.2
  cases hp : u.p with
  | none =>
    by_cases hk : k = 0
    · have hq : q = .self := by
        cases q <;> simp [hp, isVertex] at hProbe ⊢
      subst q
      subst k
      simp [timeValue, Reference.values, referenceIntegrand, hp]
      rfl
    · have hEmpty := jets_eq_empty_of_no_probe (j := j) hp hk
      have hZero (x : Reference.PhotonMomenta u.w) : referenceIntegrand q z u j k t x = 0 := by
        rw [h04 q u hu j k hDegree z t x, hEmpty, Finset.sum_empty]
      simp only [timeValue, hp, ite_eq_right hk, hZero, integral_zero]
  | some p =>
    have hq : q ≠ .self := by
      intro he
      simp [hp, he, isVertex] at hProbe
    simp [timeValue, Reference.values, referenceIntegrand, hp, hz.2 hq]

/-- At positive times the finite sum of bare kernels can be integrated term by term. -/
private theorem reference_word_eq_sum (h04 : ReferenceIntegrandEqSum) (h05 :
    IntegralEqIntegralContourShift) {P : Params} (hP : Physical P)
    {q : Projection} {u : PlacedWord} (hu : u.IsFor q) {j k : ℕ} (hDegree : u.photonCount + j +
        k ≤ 4)
    {z : ℝ} (hz : IsNearShell P q z) {t : Times} (ht : t ∈ orth Photon) :
    timeValue Reference.values q z u j k t =
      ∑ a ∈ u.massOrders j k, ∫ x, heatWeight u t (1/16) x * spinFactor q u a z (1/16) x := by
  rw [reference_word_eq_integral h04 hu hDegree hz t]
  simp_rw [h04 q u hu j k hDegree z t]
  apply integral_finsetSum
  intro a ha
  exact (h05 P hP q u hu a (allowed_of_mem_jets hDegree ha) z hz t ht
    (1/16) ⟨min_le_left _ _, le_rfl⟩).1

/-- The Gaussian factor depends only on the Schwinger parameters of the photons in the word. -/
private theorem heat_congr_times (u : PlacedWord) {t t' : Times}
    (hTimes : ∀ i ∈ u.photons, t i = t' i) (b : ℝ) (x : Reference.PhotonMomenta u.w) :
    heatWeight u t b x = heatWeight u t' b x := by
  unfold heatWeight
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [hTimes i.val i.property]

/-- The regulated integral of a reference value is the sum of the momentum integrals at fixed
regulators over the places of the mass insertions. The reference value depends on the parameters of
its own photons only; from the statements it depends on. -/
private theorem timeIntegral_timeValue_of : ReferenceIntegrandEqSum →
    IntegralEqIntegralContourShift → TimeIntegralEqBareValue →
        TimeIntegralTimeValue Reference.values := by
  intro h04 h05 h10 P hP q u hu j k hDegree z hz
  let term (a : u.Insertions) (t : Times) : ℂ :=
    ∫ x, heatWeight u t (1/16) x * spinFactor q u a z (1/16) x
  have hTerm (a : u.Insertions) (ha : a ∈ u.massOrders j k) :
      IntegrableOn (regulated P u.photons (term a)) (orth (↥u.photons)) ∧
        timeIntegral P u.photons (term a) = bareValue P q z u a :=
    h10 P hP q u hu a (allowed_of_mem_jets hDegree ha) z hz
  have hLocal : EqOn (regulated P u.photons (timeValue Reference.values q z u j k))
      (fun s => ∑ a ∈ u.massOrders j k, regulated P u.photons (term a) s) (orth (↥u.photons)) := by
    intro s hs
    simp only [regulated]
    rw [reference_word_eq_sum h04 h05 hP hu hDegree hz (extend_mem_orth_aux hs), Finset.mul_sum]
  have hSum : IntegrableOn (fun s => ∑ a ∈ u.massOrders j k, regulated P u.photons (term a) s)
      (orth (↥u.photons)) :=
    integrable_finsetSum _ fun a ha => (hTerm a ha).1
  refine ⟨hSum.congr_fun hLocal.symm measurableSet_orth, ?_, ?_⟩
  · calc
      timeIntegral P u.photons (timeValue Reference.values q z u j k) =
          ∫ s in orth (↥u.photons), ∑ a ∈ u.massOrders j k, regulated P u.photons (term a) s :=
        setIntegral_congr_fun measurableSet_orth hLocal
      _ = ∑ a ∈ u.massOrders j k, timeIntegral P u.photons (term a) :=
        integral_finsetSum _ fun a ha => (hTerm a ha).1
      _ = ∑ a ∈ u.massOrders j k, bareValue P q z u a :=
          Finset.sum_congr rfl fun a ha => (hTerm a ha).2
  · intro t ht t' ht' hTimes
    rw [reference_word_eq_sum h04 h05 hP hu hDegree hz ht,
      reference_word_eq_sum h04 h05 hP hu hDegree hz ht']
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
    exact Filter.Eventually.of_forall fun x =>
      congrArg (fun value => value * spinFactor q u a z (1/16) x) (heat_congr_times u hTimes (1/16)
          x)

/-- **Change of the contour at fixed Schwinger parameters**: the momentum integral is absolutely
convergent and the same for all shifts from `contourShift` to `1/16`. -/
private theorem integral_eq_integral_contourShift : IntegralEqIntegralContourShift :=
    integral_eq_integral_contourShift_of contourShift_bounds half_shift_le_re_denominator

/-- **The integral over the Schwinger parameters of a word with mass insertions is its value at
fixed regulators.** -/
private theorem timeIntegral_eq_bareValue : TimeIntegralEqBareValue :=
    timeIntegral_eq_bareValue_of contourShift_bounds integral_eq_integral_contourShift
        integral_regulated_heatWeight integrable_jointIntegrand

/-- **The regulated integral of a reference value** is the sum of the momentum integrals at fixed
regulators over the places of the mass insertions. The reference value depends on the parameters of
its own photons only. -/
theorem timeIntegral_timeValue : TimeIntegralTimeValue Reference.values :=
    timeIntegral_timeValue_of referenceIntegrand_eq_sum integral_eq_integral_contourShift
        timeIntegral_eq_bareValue

end

end QED.FourLoop.GroupV.Link
