module

public import QED.FourLoop.MuonTau.ResolventOrder
public import QED.FourLoop.MuonTau.StripPolarization

/-! # Bounds on normalized finite mass differences of both insertions -/

@[expose] public section

open Set MeasureTheory QED.TotalProof.LeptonInt

namespace QED.FourLoop.MuonTau

private noncomputable def threshold (v : ℝ) : ℝ := 4/(1-v^2)

private theorem threshold_ge {v : ℝ} (hv : v ∈ Ioo 0 1) : 4 ≤ threshold v := by
  unfold threshold
  rw [le_div_iff₀ (by nlinarith [hv.1,hv.2] : 0 < 1-v^2)]
  nlinarith

private theorem two_integrable {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun v => spectralWeightTwo v/(1-v^2)*(u/(u+threshold v))) volume 0 1 := by
  have hC : ContinuousOn (fun v:ℝ => spectralWeightTwo v*u/(4+u*(1-v^2))) (Icc 0 1) := by
    apply ContinuousOn.div (by unfold spectralWeightTwo; fun_prop) (by fun_prop)
    intro v hv
    have h : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2]
    positivity
  rw [← uIcc_of_le zero_le_one] at hC
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hi : IntervalIntegrable (fun v:ℝ => spectralWeightTwo v*u/(4+u*(1-v^2))) volume 0 1 := hC.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have h : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have hh : 0 < 4+u*(1-v^2) := by positivity
  unfold threshold
  field_simp
  ring

private theorem four_integrable {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun v => spectralWeightFour v/(1-v^2)*(u/(u+threshold v))) volume 0 1 := by
  refine (QED.Chain.intervalIntegrable_piHat4_integrand hu).congr ?_
  intro v hv
  unfold spectralWeightFour threshold
  change 2*v/(1-v^2)*ThreeLoop.ksRhoFour v*(u/(u+4/(1-v^2))) = _
  ring

private theorem spectralTwo_eq (u : ℝ) (hu : 0 ≤ u) :
    ThreeLoop.piHatTwo u = ∫ v in (0:ℝ)..1, spectralWeightTwo v/(1-v^2)*(u/(u+threshold v)) := by
  change QED.Chain.piHat u = _
  rw [QED.Chain.piHat_eq_spectral (by linarith)]
  rfl

private theorem spectralFour_eq (u : ℝ) :
    ThreeLoop.piHatFour u = ∫ v in (0:ℝ)..1, spectralWeightFour v/(1-v^2)*(u/(u+threshold v)) := by
  unfold ThreeLoop.piHatFour spectralWeightFour threshold
  exact intervalIntegral.integral_congr fun v hv => by ring

theorem piHatTwo_difference {b c : ℝ} (hb : 0 < b) (hc : b ≤ c) :
    (c-b)*(4/(4+c))*ThreeLoop.piHatTwo b/b ≤ ThreeLoop.piHatTwo c-ThreeLoop.piHatTwo b ∧
    ThreeLoop.piHatTwo c-ThreeLoop.piHatTwo b ≤ (c-b)*ThreeLoop.piHatTwo c/c := by
  rw [spectralTwo_eq b hb.le,spectralTwo_eq c (hb.le.trans hc)]
  exact integral_resolvent_difference hb hc (fun v hv => threshold_ge hv)
    (fun v hv => by
      unfold spectralWeightTwo
      have h : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2]
      have h' : 0 ≤ 1-v^2/3 := by nlinarith [hv.1,hv.2]
      positivity)
    (two_integrable hb.le) (two_integrable (hb.le.trans hc))

theorem piHatFour_difference {b c : ℝ} (hb : 0 < b) (hc : b ≤ c) :
    (c-b)*(4/(4+c))*ThreeLoop.piHatFour b/b ≤ ThreeLoop.piHatFour c-ThreeLoop.piHatFour b ∧
    ThreeLoop.piHatFour c-ThreeLoop.piHatFour b ≤ (c-b)*ThreeLoop.piHatFour c/c := by
  rw [spectralFour_eq b,spectralFour_eq c]
  exact integral_resolvent_difference hb hc (fun v hv => threshold_ge hv)
    (fun v hv => by
      unfold spectralWeightFour
      have h : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2]
      have hρ := ksRhoFour_nonneg hv.1 hv.2
      have hv0 := hv.1
      positivity)
    (four_integrable hb.le) (four_integrable (hb.le.trans hc))

end QED.FourLoop.MuonTau
end
