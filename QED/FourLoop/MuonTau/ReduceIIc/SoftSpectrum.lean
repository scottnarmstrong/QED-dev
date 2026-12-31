module

public import QED.FourLoop.MuonTau.ReduceIIc.SpectralVertex

/-! Pass the soft Pauli quotient through the folded spectral integral. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.OrderNine
open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Panel QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.ChainPilot.Mixed (Ends)
open QED.ChainPilot.Same.Folded (mass)
open QED.ChainProof.RepsIntBB QED.PowerCounting
open Complex MeasureTheory Filter Topology
open QFT.Corner (square J both)
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n} {E : Ct}

def chainSection (P : Params) (H : Fin n → HeavyLepton) (E : Ct) (u : ℝ) (v : ℝ × ℝ) :=
  (chainWeight P H v : ℂ) * Uniform.numerator P E u (mass v.1)

def chainQuotient (P : Params) (H : Fin n → HeavyLepton) (E : Ct) (u : ℝ) (v : ℝ × ℝ) :=
  (chainWeight P H v : ℂ) * Uniform.quotient P E u (mass v.1)

def chainResponse (P : Params) (H : Fin n → HeavyLepton) (v : ℝ × ℝ) :=
  (chainWeight P H v : ℂ) * Local.image P (mass v.1)

/-- The finite numerator commutes with the signed spectral average. -/
theorem chainProject (hp : Physical P H) (hd : Lower P H D) (he : lower P E) {u : ℝ}
    (hu : band P (curveMomentum P.m u) (restMomentum P.m)) :
    Integrable (chainSection P H E u) square ∧
    pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
      (chainResult P H E (curveMomentum P.m u) (restMomentum P.m)) =
      ∫ v, chainSection P H E u v ∂square := by
  let q := curveMomentum P.m u
  let p := restMomentum P.m
  let W (j : Idx) := pauliWt P.m q p j.1 j.2.1 j.2.2
  let f (j : Idx) := chainWeighted P H E q p (j.2.1,j.2.2,j.1)
  have hi (j : Idx) (_ : j ∈ Finset.univ) : Integrable (fun v => W j * f j v) square :=
    ((rawSpectral hp hd he hu).1 _).const_mul _
  have h : chainSection P H E u = fun v => ∑ j, W j * f j v := by
    funext v
    rw [chainSection, Uniform.numerator, pauliNum_eq_sum_idx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [h, integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [pauliNum_eq_sum_idx]
  simp only [integral_const_mul]
  rfl

/-- Both sides of the symmetric quotient use the same spectral measure. -/
theorem chainDivide (hp : Physical P H) (hd : Lower P H D) (he : lower P E) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), Integrable (chainQuotient P H E u) square ∧
      evenQuot (fun t => pauliNum P.m (curveMomentum P.m t) (restMomentum P.m)
        (chainResult P H E (curveMomentum P.m t) (restMomentum P.m))) u =
        ∫ v, chainQuotient P H E u v ∂square := by
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have h := Unity.nearby hp.electronPhysical.toRegulated
  filter_upwards [nhdsWithin_le_nhds h, nhdsWithin_le_nhds (hn.eventually h)] with u hu hn'
  obtain ⟨hi, hi'⟩ := chainProject hp hd he hu.1
  obtain ⟨hj, hj'⟩ := chainProject hp hd he hn'.1
  have hv : chainQuotient P H E u = fun v =>
      (chainSection P H E u v + chainSection P H E (-u) v) / (2 * (u : ℂ) ^ 2) := by
    funext v
    unfold chainQuotient Uniform.quotient evenQuot chainSection
    ring
  rw [hv, integral_div, integral_add hi hj, evenQuot, hi', hj']
  exact ⟨(hi.add hj).div_const _, rfl⟩

/-- The raw soft projection is the absolutely convergent average of the one-mass responses. -/
theorem chainSoftSpectrum (hp : Physical P H) (hd : Lower P H D) (he : lower P E) :
    Integrable (chainResponse P H) square ∧
    PiecePauli P.m (chainResult P H E) (∫ v, chainResponse P H v ∂square) := by
  have hp' := hp.electronPhysical
  obtain ⟨B,_,hb⟩ := Uniform.bound hp'.toRegulated E
  have hi := hp.toFermions.chainWeight_integrable.norm.mul_const B
  have h {u : ℝ} (hu : ∀ T, Photon.admits P T → ‖Uniform.quotient P E u T‖ ≤ B)
      {v : ℝ × ℝ} (hv : v.1 ∈ J) : ‖chainQuotient P H E u v‖ ≤ ‖chainWeight P H v‖ * B := by
    rw [chainQuotient, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hu _ (Photon.spectral_mass hp'.toRegulated hv)) (norm_nonneg _)
  have hpw : ∀ᵐ v ∂square, Tendsto (fun u => chainQuotient P H E u v) (𝓝[≠] (0:ℝ))
      (𝓝 (chainResponse P H v)) := by
    filter_upwards [Uniform.regular hp'.toRegulated] with v hv
    exact (Uniform.converge hp' he hv).const_mul _
  have hdiv := chainDivide hp hd he
  have hm : AEStronglyMeasurable (chainResponse P H) square := by
    classical
    let f (u : ℝ) := if Integrable (chainQuotient P H E u) square then chainQuotient P H E u else 0
    have hf (u : ℝ) : AEStronglyMeasurable (f u) square := by
      unfold f
      split
      · exact Integrable.aestronglyMeasurable (by assumption)
      · exact aestronglyMeasurable_zero
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) hf ?_
    filter_upwards [hpw] with v hv
    refine hv.congr' ?_
    filter_upwards [hdiv] with u hu
    simp only [f, ite_eq_left hu.1]
  constructor
  · refine hi.mono' hm ?_
    filter_upwards [hpw, both] with v hv hw
    exact le_of_tendsto hv.norm (hb.mono fun _ hu => h hu hw.1)
  · have hl := tendsto_integral_filter_of_dominated_convergence _
      (hdiv.mono fun _ hu => hu.1.aestronglyMeasurable)
      (hb.mono fun _ hu => both.mono fun _ hv => h hu hv.1) hi hpw
    exact hl.congr' (hdiv.mono fun _ hu => hu.2.symm)

end QED.FourLoop.MuonTau

end

end
