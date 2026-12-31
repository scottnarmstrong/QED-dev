module

public import QED.FourLoop.MuonTau.ReduceIIc.Scalar
public import QED.FourLoop.MuonTau.ReduceIIc.Reality

/-! Transfer of the normalized soft projection through the open donor difference. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params IsOnePI)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.PowerCounting
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli
open QED.ChainProof.CtLoB
open QED.OneLoop
open QED.ChainProof (IsPairQ)
open QFT.Corner (square)
open Complex Filter Topology Set MeasureTheory

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n} {E : Ct}

def rawProjected (P : Params) (H : Fin n → HeavyLepton) (E : Ct) (u : ℝ) : ℂ :=
  Joint.normalization P * formFactorProj₂ P.e P.m (curveMomentum P.m u) (restMomentum P.m)
    (chainResult P H E (curveMomentum P.m u) (restMomentum P.m))

theorem normalized_add (P : Params) (p' p : Momentum) (V W : Vertex) :
    Joint.normalization P * formFactorProj₂ P.e P.m p' p (V + W) =
      Joint.normalization P * formFactorProj₂ P.e P.m p' p V +
      Joint.normalization P * formFactorProj₂ P.e P.m p' p W := by
  simp only [formFactorProj₂_eq_pauliNum]
  rw [show V + W = fun μ => V μ + W μ from rfl, pauliNum_add]
  ring

/-- On a small on-shell window the actual full vertex is the sum of the raw
spectral vertex and the two signed open-line limits. -/
theorem rawProjected_limit (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (hr : Regular .IIc P H (Family.IIc.terms P H D)) :
    Tendsto (rawProjected P H E) (𝓝[≠] (0 : ℝ))
      (𝓝 (Family.IIc.soft P H (Family.IIc.terms P H D) - (chainCredit P H : ℂ))) := by
  let D₁ := electronTerms D
  let D₂ := Donor.remove (chainSlice P H) D₁
  let z := Family.IIc.soft P H (Family.IIc.terms P H D)
  have hcredit : openValue P D₁ - openValue P D₂ = (chainCredit P H : ℂ) :=
    Donor.subtract_share hp.electronPhysical (chainSlice P H) D₁
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hη' : 0 < η/3 := by positivity
  obtain ⟨Q,hQ,hwin⟩ := Family.transfer hp.he hr.covariance hr.mirror hr.differentiable hη'
  obtain ⟨Q₁,hQ₁,hwin₁⟩ := open_at hp.electronPhysical.toRegulated D₁ hη'
  obtain ⟨Q₂,hQ₂,hwin₂⟩ := open_at hp.electronPhysical.toRegulated D₂ hη'
  have hq := (tendsto_curveQ_nhdsGE P.m).mono_right nhdsWithin_le_nhds
  filter_upwards [nhdsWithin_le_nhds (Unity.nearby hp.electronPhysical.toRegulated),
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one),
    self_mem_nhdsWithin, hq.eventually (Iio_mem_nhds hQ),
    hq.eventually (Iio_mem_nhds hQ₁), hq.eventually (Iio_mem_nhds hQ₂)] with u hu hU hU0 hq₀ hq₁ hq₂
  let p' := curveMomentum P.m u
  let p := restMomentum P.m
  have hu0 : u ≠ 0 := hU0
  have hs : IsPairQ P.m p' p := isPairQ_curve hp.hm hU hu0
  have hqeq : Minkowski.dot (p' - p) (p' - p) = curveQ P.m u := dot_curveMomentum_sub P.m hU
  obtain ⟨V₁,F₁,hV₁,hF₁,hw₁⟩ := hwin₁ p' p ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,
    hs.2.2.2.2,hqeq ▸ hq₁⟩
  obtain ⟨V₂,F₂,hV₂,hF₂,hw₂⟩ := hwin₂ p' p ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,
    hs.2.2.2.2,hqeq ▸ hq₂⟩
  let W := chainResult P H E p' p
  let V := W + (V₁ - V₂)
  have hlim : Family.IIc.limit P H (Family.IIc.terms P H D) p' p V := by
    have hraw := (rawSpectral hp hd he hu.1).2
    intro μ i j
    refine ((hraw μ i j).add ((hV₁ μ i j).sub (hV₂ μ i j))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hx := chainVertex_split P H D p' p hε
    exact (congrFun (congrFun (congrFun hx μ) i) j).symm
  obtain ⟨_,hall⟩ := hwin p' p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 (hqeq ▸ hq₀)
  obtain ⟨⟨F,hF⟩,hw⟩ := hall V hlim
  have hf₁ : F₁.2 = formFactorProj₂ P.e P.m p' p V₁ := by
    rw [eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2 hF₁]
  have hf₂ : F₂.2 = formFactorProj₂ P.e P.m p' p V₂ := by
    rw [eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2 hF₂]
  have hf : F.2 = formFactorProj₂ P.e P.m p' p V := by
    rw [eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2 hF]
  have hobs (f : ℂ × ℂ) : observable P f = Joint.normalization P * f.2 := by
    unfold observable Joint.normalization
    ring
  rw [hobs,hf₁] at hw₁
  rw [hobs,hf₂] at hw₂
  have hw := hw F hF
  rw [hf, ← div_mul_eq_mul_div] at hw
  change ‖Joint.normalization P * formFactorProj₂ P.e P.m p' p V - z‖ < η/3 at hw
  have hsum : V + V₂ = W + V₁ := by unfold V; abel
  have hx := congrArg (fun U => Joint.normalization P * formFactorProj₂ P.e P.m p' p U) hsum
  rw [normalized_add P p' p V V₂, normalized_add P p' p W V₁] at hx
  rw [dist_eq_norm]
  change ‖Joint.normalization P * formFactorProj₂ P.e P.m p' p W - (z - (chainCredit P H : ℂ))‖ < η
  rw [← hcredit, show Joint.normalization P * formFactorProj₂ P.e P.m p' p W =
    Joint.normalization P * formFactorProj₂ P.e P.m p' p V +
    Joint.normalization P * formFactorProj₂ P.e P.m p' p V₂ -
    Joint.normalization P * formFactorProj₂ P.e P.m p' p V₁ from eq_sub_of_add_eq hx.symm]
  rw [show Joint.normalization P * formFactorProj₂ P.e P.m p' p V +
    Joint.normalization P * formFactorProj₂ P.e P.m p' p V₂ -
    Joint.normalization P * formFactorProj₂ P.e P.m p' p V₁ - (z - (openValue P D₁ - openValue P D₂)) =
      (Joint.normalization P * formFactorProj₂ P.e P.m p' p V - z) +
      (Joint.normalization P * formFactorProj₂ P.e P.m p' p V₂ - openValue P D₂) -
      (Joint.normalization P * formFactorProj₂ P.e P.m p' p V₁ - openValue P D₁) by ring]
  exact (norm_sub_le _ _).trans_lt (by
    have h := norm_add_le (Joint.normalization P * formFactorProj₂ P.e P.m p' p V - z)
      (Joint.normalization P * formFactorProj₂ P.e P.m p' p V₂ - openValue P D₂)
    have h' : ‖Joint.normalization P * formFactorProj₂ P.e P.m p' p V - z‖ < η/3 := hw
    linarith)

def curveScale (P : Params) (u : ℝ) : ℂ :=
  Joint.normalization P * (((1-u^2 : ℝ) : ℂ)^3 / Unity.divisor P)

theorem rawProjected_eq (hp : Physical P H) {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (hu0 : u ≠ 0) :
    rawProjected P H E u = curveScale P u *
      (pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
        (chainResult P H E (curveMomentum P.m u) (restMomentum P.m)) / (u : ℂ)^2) := by
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  have he := ofReal_ne_zero.mpr hp.he
  have hU := ofReal_ne_zero.mpr hu0
  have h1 := ofReal_ne_zero.mpr (one_sub_sq_pos hu).ne'
  unfold rawProjected curveScale
  rw [formFactorProj₂_eq_pauliNum, dot_curveMomentum_sub P.m hu]
  unfold Unity.divisor curveQ
  push_cast at *
  field_simp
  ring

theorem chainSoft_complex (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (hr : Regular .IIc P H (Family.IIc.terms P H D)) :
    Family.IIc.soft P H (Family.IIc.terms P H D) =
      Joint.normalization P * ((∫ v, chainResponse P H v ∂square) / Unity.divisor P) + (chainCredit P H : ℂ) := by
  let z := Family.IIc.soft P H (Family.IIc.terms P H D) - (chainCredit P H : ℂ)
  let N := fun u => pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
      (chainResult P H E (curveMomentum P.m u) (restMomentum P.m))
  let Z := ∫ v, chainResponse P H v ∂square
  have hraw := rawProjected_limit hp hd he hr
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
      exact neg_ne_zero.mpr hu
  have havg : Tendsto (fun u => (rawProjected P H E u + rawProjected P H E (-u)) / 2)
      (𝓝[≠] 0) (𝓝 z) := by
    convert (hraw.add (hraw.comp hneg)).div_const 2 using 2 <;> first | rfl | ring
  have hscale : Tendsto (curveScale P) (𝓝[≠] 0) (𝓝 (Joint.normalization P / Unity.divisor P)) := by
    have hc : Continuous (curveScale P) := by unfold curveScale; fun_prop
    simpa [curveScale, div_eq_mul_inv] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsoft := (chainSoftSpectrum hp hd he).2
  have hprod := hscale.mul hsoft
  have heq : ∀ᶠ u in 𝓝[≠] (0:ℝ),
      curveScale P u * evenQuot N u = (rawProjected P H E u + rawProjected P H E (-u))/2 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one),
      self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
    rw [rawProjected_eq hp hu hu0, rawProjected_eq hp (neg_mem_Ioo_one hu) (neg_ne_zero.mpr hu0)]
    change curveScale P u * evenQuot N u =
      (curveScale P u * (N u / (u:ℂ)^2) + curveScale P (-u) * (N (-u) / ((-u:ℝ):ℂ)^2))/2
    unfold evenQuot curveScale
    push_cast
    ring
  have h := tendsto_nhds_unique (hprod.congr' heq) havg
  change Joint.normalization P / Unity.divisor P * Z = z at h
  unfold z at h
  linear_combination -h

end QED.FourLoop.MuonTau

end

end
