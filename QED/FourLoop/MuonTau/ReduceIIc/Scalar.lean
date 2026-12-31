module

public import QED.FourLoop.MuonTau.ReduceIIc.HostPole
public import QED.FourLoop.MuonTau.ReduceIIc.HostAverage
public import QED.FourLoop.MuonTau.ReduceIIc.SoftSpectrum

/-! The real coefficient of the raw spectral Pauli integral plus the donor is the fixed host. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine (lo hi)
open QED.ChainPilot.Same.Folded (mass supported)
open QFT.Corner (square J both)
open Complex MeasureTheory Filter Topology
open scoped Real

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n} {E : Ct}

def chainSlice (P : Params) (H : Fin n → HeavyLepton) : Donor.Slice :=
  let s := Family.IIc.share P H
  ⟨s.1,s.2.1,s.2.2⟩

def chainCredit (P : Params) (H : Fin n → HeavyLepton) : ℝ :=
  64 * Real.pi^6 * (chainSlice P H).apply P

theorem chainCredit_eq (_hp : Physical P H) :
    chainCredit P H = Balance.sites P (lineC P H) / 2 := by
  unfold chainCredit chainSlice Family.share Shares.shareOf Balance.sites Donor.Slice.apply Donor.linearForm
  dsimp only
  field_simp [Real.pi_ne_zero]
  ring

theorem chainCredit_fold (hp : Physical P H) :
    Integrable (fun v => chainWeight P H v * (Balance.sites P (Balance.triple P (mass v.1)) / 2)) square ∧
    chainCredit P H =
      ∫ v, chainWeight P H v * (Balance.sites P (Balance.triple P (mass v.1)) / 2) ∂square := by
  rw [chainCredit_eq hp]
  let A := Balance.slopeCoeff P
  let B := Donor.b P
  have h (R : ℝ → ℝ) : Balance.sites P R / 2 =
      A * Balance.derivative P R - B * QED.ChainProof.SetCRegDisp.seShellVal R P.m := by
    unfold Balance.sites Donor.linearForm A B Balance.slopeCoeff
    ring
  have he : (fun v => chainWeight P H v * (Balance.sites P (Balance.triple P (mass v.1)) / 2)) =
      (fun v => A * (chainWeight P H v * Balance.slope P (mass v.1)) -
        B * (chainWeight P H v * Balance.shift P (mass v.1))) := by
    funext v
    rw [h]
    unfold Balance.slope Balance.shift
    ring
  obtain ⟨hd,hv,_⟩ := hp.shellIntegrable
  rw [he, h]
  refine ⟨(hd.const_mul A).sub (hv.const_mul B), ?_⟩
  rw [integral_sub (hd.const_mul A) (hv.const_mul B), integral_const_mul, integral_const_mul,
    hp.chainDerivative, hp.chainShellVal]

/-- Scalar normalization of an arbitrary signed weight of the local spectral response. -/
theorem chainSample_reading (hp : Physical P H) (v : ℝ × ℝ) :
    Soft.reading P (chainResponse P H v) =
      chainWeight P H v * (64*Real.pi^6/P.e^6 * (ChainPilot.Marked.Coil.Panel.Ports.extra P (mass v.1) (Local.fixed P)).re) := by
  have he := hp.he
  have hπ := Real.pi_ne_zero
  unfold Soft.reading chainResponse Local.image
  rw [show ∀ x a b : ℂ, x * (a * (Unity.divisor P * b)) / Unity.divisor P =
    x * (a*b) from fun x a b => by have := Unity.divisor_ne hp.electronPhysical.toRegulated; field_simp]
  simp only [ChainPilot.Marked.Coil.Panel.Photon.alpha, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  field_simp
  ring

theorem chainSample_total (hp : Physical P H) {v : ℝ × ℝ} (ht : ChainPilot.Marked.Coil.Panel.Ports.Regular P (mass v.1)) :
    Soft.reading P (chainResponse P H v) +
      chainWeight P H v * (Balance.sites P (Balance.triple P (mass v.1)) / 2) =
    chainWeight P H v * QED.ChainPilot.Cubic.response P P.mγ P.Λ (mass v.1) := by
  have he := hp.he
  have hπ := Real.pi_ne_zero
  have h := QED.ChainPilot.Cubic.complete_extra hp.he hp.hm hp.photon hp.ordered (ht.spectral.pos hp.electronPhysical.toRegulated)
  have hs := Balance.real_part hp.electronPhysical.toRegulated (mass v.1)
  rw [Balance.move hp.electronPhysical ht, Balance.size] at hs
  have hs' : (64*Real.pi^6/P.e^6) * (ChainPilot.Marked.Coil.Panel.Ports.extra P (mass v.1) (Local.shell P)).re =
      Balance.sites P (Balance.triple P (mass v.1)) / 2 := by
    rw [hs]
    field_simp
    ring
  rw [chainSample_reading hp, ← hs', ← h]
  simp only [QED.ChainPilot.Cubic.Sample.extra, Local.complete hp.electronPhysical.toRegulated, Complex.add_re,
    ChainPilot.Marked.Coil.Panel.Ports.extra, Complex.sub_re, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    ChainPilot.Marked.Coil.Panel.Photon.small, ChainPilot.Marked.Coil.Panel.Photon.large]
  ring

theorem chainScalar (hp : Physical P H) (hd : Lower P H D) (he : lower P E) :
    Family.IIc.fixed P H = Soft.reading P (∫ v, chainResponse P H v ∂square) + chainCredit P H := by
  have hi := (chainSoftSpectrum hp hd he).1
  have hr : Integrable (fun v => Soft.reading P (chainResponse P H v)) square ∧
      Soft.reading P (∫ v, chainResponse P H v ∂square) =
        ∫ v, Soft.reading P (chainResponse P H v) ∂square := by
    refine ⟨(hi.div_const (Unity.divisor P)).re.const_mul _, ?_⟩
    unfold Soft.reading
    rw [integral_const_mul, ← integral_div]
    congr 1
    exact (integral_re (hi.div_const (Unity.divisor P))).symm
  obtain ⟨hs,hs'⟩ := chainCredit_fold hp
  rw [hr.2, hs', ← integral_add hr.1 hs]
  change Single.TraceLine.Frame.host P (lineC P H) = _
  rw [(hostAverage hp).2]
  refine integral_congr_ae ?_
  filter_upwards [Uniform.regular hp.electronPhysical.toRegulated] with v hv
  rw [chainSample_total hp hv]
  exact congrArg (chainWeight P H v * ·) (hostPole hp (hv.spectral.pos hp.electronPhysical.toRegulated) hv.lo hv.hi)

end QED.FourLoop.MuonTau

end

end
