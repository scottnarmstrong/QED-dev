module

public import QED.FourLoop.MuonTau.PhotonIIa.Analytic
public import QED.FourLoop.MuonTau.PhotonIIa.Spectral

/-! The signed reference polarization with independent spectral mass and subtraction. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open OrderNine (Regulated)
open ChainPilot.KS
open ChainPilot.Marked.Coil.Panel.Ports.Single
open TraceLine SpectralLift
open QFT.Corner (μ J mass inside mass_lower mass_meas lambdaRoot lambda_meas square both)
open Chain ChainProof.SetCK ChainProof.SetCRegDisp ChainProof.SetAKS
open ChainPilot
open GradedProof.RPi4 (asmPolLim)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem shiftedProfile_integral {s : ℝ} (hs : 1 ≤ s) (L : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ThreeLoop.piHatFour (q/s) - 3/4*L*ksDm (q/s) =
      ∫ z, shiftedProfile L z * (q/(q+site s z)) ∂μ := by
  have hp := zero_lt_one.trans_le hs
  have hr : -4 < q/s := by linarith [div_nonneg hq hp.le]
  change piHat4 (q/s) - 3/4*L*ksDm (q/s) = _
  rw [ksS_piHat4_sub_ksDm_eq hr, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  simp only [shiftedProfile_spec L hz,ksSpecKer,site,QFT.Corner.mass]
  have h : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  field_simp

/-- A single loop mass with the physical mass of its own species. -/
def copyLift (P : Params) (u M : ℝ) :=
  liftWeighted P (ratio P M) (shiftedProfile (Real.log (M^2/u^2)))

theorem copy_ratio (hm : 0 < P.m) {M : ℝ} (hM : P.m ≤ M) : 1 ≤ ratio P M :=
  (one_le_div (pow_pos hm _)).mpr (pow_le_pow_left₀ hm.le hM 2)

theorem copy_fits (hp : Regulated P) {M : ℝ} (hM : P.m ≤ M) (u : ℝ) :
    Resolvent.Fits P (copyLift P u M) :=
  liftWeighted_fits hp (copy_ratio hp.hm hM) (shiftedProfile_damped _)

theorem copy_axis (hp : Regulated P) {M : ℝ} (hM : P.m ≤ M) (u : ℝ)
    {K : ℝ} (hK : 0 ≤ K) :
    copyLift P u M ↑K = ↑(strength P * spaceQ u M K : ℝ) := by
  have hm := pow_ne_zero 2 hp.hm.ne'
  have hq : 0 ≤ K/P.m^2 := div_nonneg hK (sq_nonneg _)
  have h := liftWeighted_axis hp (copy_ratio hp.hm hM)
    (shiftedProfile (Real.log (M^2/u^2))) hq
  rw [← shiftedProfile_integral (copy_ratio hp.hm hM) _ hq,
    show P.m^2*(K/P.m^2) = K by rw [mul_comm,div_mul_cancel₀ _ hm]] at h
  rw [copyLift, h, spaceQ, ratio, div_div_eq_mul_div, div_mul_cancel₀ _ hm]

/-- Fubini for a signed damped profile, with the mass scale kept independent. -/
theorem weighted_exchange {s : ℝ} (hs : 1 ≤ s) {w : ℝ → ℝ}
    (hw : Insert.Damped w) :
    let A := fun x => setCLambda x * ∫ z, w z * (setCKQ x/(setCKQ x+site s z)) ∂μ
    Integrable A μ ∧
      (∫ z, w z * setCKKernelPairSum (site s z) ∂μ) = ∫ x, A x ∂μ := by
  let F := fun v : ℝ × ℝ => setCLambda v.1 *
    (w v.2 * (setCKQ v.1/(setCKQ v.1+site s v.2)))
  have hmeas : Measurable F := by
    have hs' := site_meas s
    have hl := lambda_meas
    have hw' := hw.1
    unfold F setCKQ
    fun_prop
  have hi : Integrable F square := by
    have hmaj := (Insert.vertex_size.1.mul_prod hw.2).div_const (Real.sqrt s)
    refine hmaj.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [both] with v hv
    have hp := zero_lt_one.trans_le hs
    have hq := Same.qnn hv.1
    have ht : 0 < QFT.Corner.mass v.2 := lt_of_lt_of_le (by norm_num) (mass_lower hv.2)
    simp only [F,lambdaRoot,Insert.damp,Real.norm_eq_abs,abs_mul,site,
      abs_of_nonneg (div_nonneg hq (show 0 ≤ setCKQ v.1+s*QFT.Corner.mass v.2 by positivity))]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Insert.ratio_half hq hp ht) (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hleft : (fun x => setCLambda x * ∫ z, w z * (setCKQ x/(setCKQ x+site s z)) ∂μ) =
      fun x => ∫ z, F (x,z) ∂μ := by
    funext x
    rw [← integral_const_mul]
  have hright : (fun z => w z * setCKKernelPairSum (site s z)) =ᵐ[μ]
      fun z => ∫ x, F (x,z) ∂μ := by
    filter_upwards [inside] with z hz
    have ht : 0 < site s z := lt_of_lt_of_le (by norm_num) (Insert.supported hs hz)
    rw [isSetCKStieltjes_proved _ ht, setCKStieltjes,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    dsimp only [F]
    ring
  dsimp only
  rw [hleft]
  exact ⟨hi.integral_prod_left, (integral_congr_ae hright).trans
    ((integral_prod_symm _ hi).symm.trans (integral_prod _ hi))⟩

theorem copy_limit_integral (hm : 0 < P.m) {M : ℝ} (hM : P.m ≤ M) (u : ℝ) :
    Integrable (fun x => vertexWeight x * spaceQ u M (P.m^2 * setCKQ x)) μ ∧
    (∫ z, shiftedProfile (Real.log (M^2/u^2)) z * setCKKernelPairSum (site (ratio P M) z) ∂μ) =
      ∫ x, vertexWeight x * spaceQ u M (P.m^2 * setCKQ x) ∂μ := by
  have hs := copy_ratio hm hM
  have hw := weighted_exchange hs (shiftedProfile_damped (Real.log (M^2/u^2)))
  dsimp only at hw
  have e : (fun x => vertexWeight x * spaceQ u M (P.m^2*setCKQ x)) =ᵐ[μ]
      fun x => setCLambda x * ∫ z, shiftedProfile (Real.log (M^2/u^2)) z *
        (setCKQ x/(setCKQ x+site (ratio P M) z)) ∂μ := by
    filter_upwards [inside] with x hx
    rw [vertexWeight_eq, ← shiftedProfile_integral hs _ (Same.qnn hx), spaceQ,ratio,
      div_div_eq_mul_div, mul_comm (setCKQ x)]
  exact ⟨hw.1.congr e.symm, hw.2.trans (integral_congr_ae e.symm)⟩

theorem outer_atPair (P : Params) (p : ℝ × ℝ) :
    Insert.outer { P with mγ := p.1, Λ := p.2 } = Insert.outer P := by
  rfl

theorem copy_reading (hp : ChainPilot.KS.Physical P) {M : ℝ} (hM : P.m ≤ M) (u : ℝ) :
    Frame.formula P (copyLift P u M) =
      Insert.reg (Insert.outer P) (ratio P M) (shiftedProfile (Real.log (M^2/u^2))) (P.mγ,P.Λ) :=
  liftWeighted_reading hp (copy_ratio hp.hm hM) (shiftedProfile_damped _)


/-- The copy sum in physical momentum units. -/
theorem sum_spaceQ (P : Params) (H : Fin n → HeavyLepton) (K : ℝ) :
    let Φ := leptonFlavors P H
    ∑ f, Φ.coeff f * spaceQ (Φ.mass (leptonRep f)) (Φ.mass f) K =
      block spaceQ (MuonTau.electron P) K + ∑ i, block spaceQ (H i) K := by
  simp [leptonFlavors, leptonRep, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, Params.loopCoeff, Params.mass, block, electron, add_assoc]

/-- All signed copies, lifted with the spectral subtraction of their own species. -/
def referenceLift (P : Params) (H : Fin n → HeavyLepton) (z : ℂ) :=
  let Φ := leptonFlavors P H
  ∑ f, (Φ.coeff f : ℂ) * copyLift P (Φ.mass (leptonRep f)) (Φ.mass f) z

theorem Fermions.reference_fits (hf : Fermions P H) (hp : Regulated P) :
    Resolvent.Fits P (referenceLift P H) :=
  fits_sum Finset.univ _ fun f _ =>
    (copy_fits hp (hf.config.mass f) _).scale _

theorem Fermions.reference_axis (hf : Fermions P H) (hp : Regulated P)
    {K : ℝ} (hK : 0 ≤ K) :
    units P * (referenceLift P H ↑K).re =
      units P * (asmPolLim (leptonFlavors P H) leptonRep P.e K).re := by
  let Φ := leptonFlavors P H
  have e (f : Flavour n) : copyLift P (Φ.mass (leptonRep f)) (Φ.mass f) ↑K =
      ↑(strength P * spaceQ (Φ.mass (leptonRep f)) (Φ.mass f) K : ℝ) :=
    copy_axis hp (hf.config.mass f) _ hK
  have h := congrArg Complex.re (hf.model hK)
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.ofReal_re] at h
  have he : units P * (asmPolLim Φ leptonRep P.e K).re =
      block spaceQ (MuonTau.electron P) K + ∑ i, block spaceQ (H i) K := by
    rw [units, div_mul_eq_mul_div, mul_div_assoc, h,
      mul_div_cancel₀ _ (by positivity)]
  rw [he, ← sum_spaceQ P H K]
  change units P * (∑ f, (Φ.coeff f : ℂ) * copyLift P (Φ.mass (leptonRep f)) (Φ.mass f) ↑K).re = _
  simp_rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show units P * (Φ.coeff f * (strength P * spaceQ (Φ.mass (leptonRep f)) (Φ.mass f) K)) =
    (units P * strength P) * (Φ.coeff f * spaceQ (Φ.mass (leptonRep f)) (Φ.mass f) K) by ring,
    strength_cancel hp, one_mul]

/-- The regulated value of the reference, with the base fermion parameters fixed. -/
def referenceValue (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) :=
  let Φ := leptonFlavors P H
  ∑ f, Φ.coeff f * Insert.reg (Insert.outer P) (ratio P (Φ.mass f))
    (shiftedProfile (Real.log (Φ.mass f ^ 2 / Φ.mass (leptonRep f) ^ 2))) p

theorem Fermions.reference_reading (hf : Fermions P H) (hp : ChainPilot.KS.Physical P) :
    Frame.formula P (referenceLift P H) = referenceValue P H (P.mγ,P.Λ) := by
  unfold referenceLift referenceValue
  rw [rule_sum Finset.univ _ (Frame.closed hp)
    (fun f _ => (copy_fits hp.toRegulated (hf.config.mass f) _).scale _)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [(Frame.closed hp).real (copy_fits hp.toRegulated (hf.config.mass f) _) _,
    copy_reading hp (hf.config.mass f)]

theorem referenceValue_atPair (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) :
    referenceValue { P with mγ := p.1, Λ := p.2 } H p = referenceValue P H p := by
  rfl

/-- Joint convergence of the reference sum, before any fermion regulator limit. -/
theorem Fermions.reference_limit (hf : Fermions P H) :
    Tendsto (referenceValue P H) Insert.photon (𝓝 (Family.IIa.dispersion P H)) := by
  let Φ := leptonFlavors P H
  let A := fun (f : Flavour n) (x : ℝ) =>
    vertexWeight x * spaceQ (Φ.mass (leptonRep f)) (Φ.mass f) (P.m^2 * setCKQ x)
  have hi (f : Flavour n) := copy_limit_integral hf.hm (hf.config.mass f) (Φ.mass (leptonRep f))
  have hlim (f : Flavour n) :
      Tendsto (fun p => Φ.coeff f * Insert.reg (Insert.outer P) (ratio P (Φ.mass f))
        (shiftedProfile (Real.log (Φ.mass f ^ 2 / Φ.mass (leptonRep f) ^ 2))) p)
        Insert.photon (𝓝 (Φ.coeff f * ∫ x, A f x ∂μ)) := by
    have ht := (Insert.transform (isRegPieceAE_setCKerRe P hf.he hf.hm)
      (copy_ratio hf.hm (hf.config.mass f))
      (shiftedProfile_damped (Real.log (Φ.mass f ^ 2 / Φ.mass (leptonRep f) ^ 2)))).2
    change Tendsto _ _ (𝓝 (∫ z, shiftedProfile (Real.log (Φ.mass f ^ 2 / Φ.mass (leptonRep f) ^ 2)) z *
      setCKKernelPairSum (site (ratio P (Φ.mass f)) z) ∂μ)) at ht
    rw [(hi f).2] at ht
    exact ht.const_mul _
  have hv := tendsto_finsetSum (s := (Finset.univ : Finset (Flavour n))) (fun f _ => hlim f)
  have he : (∑ f, Φ.coeff f * ∫ x, A f x ∂μ) = Family.IIa.dispersion P H := by
    rw [Family.dispersion_eq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun f _ => (hi f).1.const_mul (Φ.coeff f))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [Family.pvDensity, Family.density, total]
    conv_lhs => enter [2, f]; rw [mul_left_comm]
    rw [← Finset.mul_sum, sum_spaceQ P H (P.m^2*setCKQ x)]
    rfl
  rw [← he]
  exact hv

end QED.FourLoop.MuonTau

end

end
