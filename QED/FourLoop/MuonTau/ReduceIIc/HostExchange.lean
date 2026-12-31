module

public import QED.FourLoop.MuonTau.ReduceIIc.HostCurve

/-! The folded spectral average commutes with every value-and-slope chart of the real host. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance (triple)
open QED.ChainPilot.Same.Folded (mass supported)
open QED.ChainPilot.Cubic (line3)
open QFT.Corner (square J both)
open Complex MeasureTheory Filter Topology Set

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

def sampleLine (P : Params) (T : ℝ) := line3 1 (lo P) (hi P) T

def curveBudget (P : Params) := budget (opening P / 8) (tripleBudget P)

theorem sampleLine_eq (hp : Physical P H) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    Frame.normalize P (triple P T) s = sampleLine P T s := by
  rw [← tripleField_real hp hT hs, along, tripleField, photon_eq hp.electronPhysical.toRegulated hs]
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_add, ← ofReal_div, ofReal_re]
  have ha : 0 < lo P := Frame.lo_pos hp.electronPhysical.toRegulated
  have hb : 0 < hi P := div_pos (hp.photon.trans hp.ordered) hp.hm
  have hD : TwoLoop.UnitVPLink.photonD (lo P) (hi P) s = ((hi P) ^ 2 - (lo P) ^ 2) /
      ((s + (lo P) ^ 2) * (s + (hi P) ^ 2)) := by
    rw [TwoLoop.UnitVPLink.photonD]
    field_simp
    ring
  rw [hD, sampleLine, line3, abs_of_nonneg (sub_nonneg.mpr (Frame.ordered hp.electronPhysical))]
  field_simp

/-- The uniform curve bound in the normalized electron coordinates. -/
theorem sampleLine_curve (hp : Physical P H) {T : ℝ} (hT : 1 ≤ T) :
    Curve (curveBudget P) (sampleLine P T) := by
  let R := Frame.normalize P (triple P T)
  let S := sampleLine P T
  have h : Curve (curveBudget P) R := tripleCurve hp hT
  have he (s : ℝ) (hs : 0 < s) : R s = S s := sampleLine_eq hp (zero_lt_one.trans_le hT) hs
  have hev (s : ℝ) (hs : 0 < s) : R =ᶠ[𝓝 s] S := (lt_mem_nhds hs).mono (fun x hx => he x hx)
  have hd (s : ℝ) (hs : 0 < s) : deriv R s = deriv S s := (hev s hs).deriv_eq
  have hevd (s : ℝ) (hs : 0 < s) : deriv R =ᶠ[𝓝 s] deriv S := (lt_mem_nhds hs).mono (fun x hx => hd x hx)
  change Curve _ S
  exact ⟨h.nonneg, fun s hs => (h.smooth s hs).congr_of_eventuallyEq (hev s hs).symm,
    fun s hs => (h.twice s hs).congr_of_eventuallyEq (hevd s hs).symm,
    fun s hs => he s hs ▸ h.bound s hs, fun s hs => hd s hs ▸ h.slope s hs,
    fun s hs => (hevd s hs).deriv_eq ▸ h.second s hs⟩

def foldedLine (P : Params) (H : Fin n → HeavyLepton) (s : ℝ) :=
  ∫ v, chainWeight P H v * sampleLine P (mass v.1) s ∂square

/-- Normalize the pointwise folded average. -/
theorem Physical.foldedLine_eq (hp : Physical P H) {s : ℝ} (hs : 0 < s) :
    foldedLine P H s = Frame.normalize P (lineC P H) s := by
  unfold foldedLine Frame.normalize
  rw [← hp.chainLine_spectral (mul_pos (sq_pos_of_pos hp.hm) hs), ← integral_const_mul]
  refine integral_congr_ae (both.mono fun v hv => ?_)
  change chainWeight P H v * sampleLine P (mass v.1) s = _
  rw [← sampleLine_eq hp (ChainPilot.Same.Folded.mass_pos hv.1) hs, Frame.normalize]
  ring

private theorem sampleLine_meas (P : Params) : Measurable (fun w : ℝ × ℝ => sampleLine P w.1 w.2) :=
  ChainPilot.Cubic.measurable_line3 1 (lo P) (hi P)

/-- At positive masses and arguments the sampled slope is a jointly measurable rational function. -/
def sampleSlope (P : Params) (T s : ℝ) := sampleLine P T s *
  (3 * ((lo P) ^ 2 / (s + (lo P) ^ 2)) - 3 * (s / (s + (hi P) ^ 2)) - s / (s + T)) / s

theorem sampleSlope_eq (hp : Physical P H) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    deriv (sampleLine P T) s = sampleSlope P T s := by
  have h := ChainPilot.Cubic.hasDerivAt_line3 one_pos (Frame.lo_pos hp.electronPhysical.toRegulated)
    (div_pos (hp.photon.trans hp.ordered) hp.hm) hT hs
  simpa only [sampleLine, sampleSlope, hi, one_pow, mul_one] using h.deriv

/-- Differentiate the normalized folded line using the common curve bound. -/
theorem Physical.foldedLine_deriv (hp : Physical P H) {s : ℝ} (hs : 0 < s) :
    deriv (Frame.normalize P (lineC P H)) s =
      ∫ v, chainWeight P H v * deriv (sampleLine P (mass v.1)) s ∂square := by
  have hm : Measurable (fun v : ℝ × ℝ => mass v.1) := by unfold ChainPilot.Same.Folded.mass; fun_prop
  let C := curveBudget P
  have hC : ∀ᵐ v ∂square, Curve C (sampleLine P (mass v.1)) := both.mono fun v hv =>
    sampleLine_curve hp ((by norm_num : (1 : ℝ) ≤ 4).trans (supported hv.1))
  have hmeas (t : ℝ) : Measurable (fun v : ℝ × ℝ => chainWeight P H v * sampleLine P (mass v.1) t) :=
    hp.toFermions.chainWeight_measurable.mul ((sampleLine_meas P).comp (hm.prodMk measurable_const))
  have hint (t : ℝ) (ht : 0 < t) : Integrable (fun v => chainWeight P H v * sampleLine P (mass v.1) t) square := by
    refine (hp.toFermions.chainWeight_integrable.norm.mul_const C).mono' (hmeas t).aestronglyMeasurable ?_
    filter_upwards [hC] with v hv
    rw [norm_mul, Real.norm_eq_abs (sampleLine P (mass v.1) t)]
    exact mul_le_mul_of_nonneg_left ((hv.bound t ht).trans (div_le_self hv.nonneg (by nlinarith))) (norm_nonneg _)
  have hslope : AEStronglyMeasurable (fun v => chainWeight P H v * deriv (sampleLine P (mass v.1)) s) square := by
    have h : Measurable (fun v : ℝ × ℝ => chainWeight P H v * sampleSlope P (mass v.1) s) := by
      unfold sampleSlope
      have hl := (sampleLine_meas P).comp (hm.prodMk (measurable_const (a := s)))
      have hw := hp.toFermions.chainWeight_measurable
      fun_prop
    exact h.aestronglyMeasurable.congr (both.mono fun v hv => by
      change chainWeight P H v * sampleSlope P (mass v.1) s = chainWeight P H v * deriv (sampleLine P (mass v.1)) s
      rw [sampleSlope_eq hp (ChainPilot.Same.Folded.mass_pos hv.1) hs])
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi 0)
    (F := fun t v => chainWeight P H v * sampleLine P (mass v.1) t)
    (F' := fun t v => chainWeight P H v * deriv (sampleLine P (mass v.1)) t)
    (bound := fun v => ‖chainWeight P H v‖ * C) (Ioi_mem_nhds hs)
    (.of_forall fun t => (hmeas t).aestronglyMeasurable) (hint s hs) hslope
    (hC.mono fun v hv t ht => by
      rw [norm_mul, Real.norm_eq_abs (deriv (sampleLine P (mass v.1)) t)]
      exact mul_le_mul_of_nonneg_left ((hv.slope t ht).trans (div_le_self hv.nonneg
        (one_le_pow₀ (by have ht0 : 0 < t := ht; linarith : 1 ≤ 1 + t)))) (norm_nonneg _))
    (hp.toFermions.chainWeight_integrable.norm.mul_const C)
    (hC.mono fun v hv t ht => (hv.smooth t ht).hasDerivAt.const_mul _)).2
  exact (hdiff.congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun t ht => (hp.foldedLine_eq ht).symm)).deriv

/-- Every chart of the complete host reads the folded average by absolute Fubini. -/
theorem chartFold {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    (hp : Physical P H) {M : (ℝ → ℝ) → Ω → ℝ} (hM : Chart ν M)
    (hMeas : AEStronglyMeasurable (fun v : (ℝ × ℝ) × Ω => M (sampleLine P (mass v.1.1)) v.2) (square.prod ν)) :
    Integrable (fun v => chainWeight P H v * (∫ u, M (sampleLine P (mass v.1)) u ∂ν)) square ∧
      (∫ u, M (Frame.normalize P (lineC P H)) u ∂ν) =
        ∫ v, chainWeight P H v * (∫ u, M (sampleLine P (mass v.1)) u ∂ν) ∂square := by
  let C := curveBudget P
  have hpw := hp.toFermions.chainWeight_integrable
  have hC (v : ℝ × ℝ) (hv : v.1 ∈ J) : Curve C (sampleLine P (mass v.1)) :=
    sampleLine_curve hp ((by norm_num : (1 : ℝ) ≤ 4).trans (supported hv))
  have hC0 : 0 ≤ C := (sampleLine_curve hp (T := 1) le_rfl).nonneg
  obtain ⟨A,hA,hbound⟩ := hM.major C hC0
  let F := fun v : (ℝ × ℝ) × Ω => chainWeight P H v.1 * M (sampleLine P (mass v.1.1)) v.2
  have hm := (hp.toFermions.chainWeight_measurable.comp measurable_fst).aestronglyMeasurable.mul hMeas
  have hint : Integrable F (square.prod ν) := by
    refine (hpw.norm.mul_prod hA.abs).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae both,
      Measure.quasiMeasurePreserving_snd.ae hbound] with v hv hu
    change ‖chainWeight P H v.1 * M (sampleLine P (mass v.1.1)) v.2‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (M _ _)]
    exact mul_le_mul_of_nonneg_left ((hu _ (hC v.1 hv.1)).trans (le_abs_self _)) (norm_nonneg _)
  have hrow : (fun v => ∫ u, F (v,u) ∂ν) = fun v => chainWeight P H v * (∫ u, M (sampleLine P (mass v.1)) u ∂ν) :=
    funext fun v => by simp only [F, integral_const_mul]
  refine ⟨hrow ▸ hint.integral_prod_left, ?_⟩
  rw [← congrArg (fun f => ∫ v, f v ∂square) hrow, integral_integral_swap hint]
  refine integral_congr_ae (hM.sites.mono fun u hu => ?_)
  obtain ⟨s,t,A,B,C,D,hs,ht,hpair⟩ := hu
  change ∀ R, M R u = _ at hpair
  change M (Frame.normalize P (lineC P H)) u = ∫ v, F (v,u) ∂square
  rw [hpair, hp.foldedLine_deriv hs, hp.foldedLine_deriv ht, ← hp.foldedLine_eq hs, ← hp.foldedLine_eq ht]
  -- The four integrals with sampled values and derivatives are genuine.
  have hm : Measurable (fun v : ℝ × ℝ => mass v.1) := by unfold ChainPilot.Same.Folded.mass; fun_prop
  have hi (x : ℝ) (hx : 0 < x) : Integrable (fun v => chainWeight P H v * sampleLine P (mass v.1) x) square := by
    refine (hpw.norm.mul_const (curveBudget P)).mono'
      (hp.toFermions.chainWeight_measurable.mul ((sampleLine_meas P).comp (hm.prodMk measurable_const))).aestronglyMeasurable ?_
    filter_upwards [both] with v hv
    rw [norm_mul, Real.norm_eq_abs (sampleLine P (mass v.1) x)]
    exact mul_le_mul_of_nonneg_left (((hC v hv.1).bound x hx).trans (div_le_self hC0 (by nlinarith))) (norm_nonneg _)
  have hd (x : ℝ) (hx : 0 < x) : Integrable (fun v => chainWeight P H v * deriv (sampleLine P (mass v.1)) x) square := by
    have hmeas : Measurable (fun v : ℝ × ℝ => chainWeight P H v * sampleSlope P (mass v.1) x) := by
      unfold sampleSlope
      have hl := (sampleLine_meas P).comp (hm.prodMk (measurable_const (a := x)))
      have hw := hp.toFermions.chainWeight_measurable
      fun_prop
    refine (hpw.norm.mul_const (curveBudget P)).mono' (hmeas.aestronglyMeasurable.congr
      (both.mono fun v hv => by change chainWeight P H v * sampleSlope P (mass v.1) x = chainWeight P H v * deriv (sampleLine P (mass v.1)) x; rw [sampleSlope_eq hp (ChainPilot.Same.Folded.mass_pos hv.1) hx])) ?_
    filter_upwards [both] with v hv
    rw [norm_mul, Real.norm_eq_abs (deriv (sampleLine P (mass v.1)) x)]
    exact mul_le_mul_of_nonneg_left (((hC v hv.1).slope x hx).trans
      (div_le_self hC0 (one_le_pow₀ (by linarith : 1 ≤ 1 + x)))) (norm_nonneg _)
  simp only [foldedLine]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hd s hs).const_mul _) ((hi s hs).const_mul _),
    ← integral_add ((hd t ht).const_mul _) ((hi t ht).const_mul _)]
  have hleft := ((hd s hs).const_mul A).add ((hi s hs).const_mul B)
  have hright := ((hd t ht).const_mul C).add ((hi t ht).const_mul D)
  exact (integral_sub hleft hright).symm.trans (integral_congr_ae (.of_forall fun v => by
    change A * (chainWeight P H v * deriv (sampleLine P (mass v.1)) s) +
      B * (chainWeight P H v * sampleLine P (mass v.1) s) -
      (C * (chainWeight P H v * deriv (sampleLine P (mass v.1)) t) +
        D * (chainWeight P H v * sampleLine P (mass v.1) t)) = _
    change _ = chainWeight P H v * M (sampleLine P (mass v.1)) u
    rw [hpair]
    ring))

end QED.FourLoop.MuonTau

end

end
