module

public import QED.FourLoop.MuonTau.PhotonIIc.CubicHost
public import QED.FourLoop.MuonTau.PhotonIIc.Dispersion

/-! Joint photon removal for the two one-loop insertions on one photon. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open OrderNine
open KS (Physical)
open Integration.TwoLoop
open ChainProof.SetCRegDisp

variable {P : Params} {R S : ℝ → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

theorem readLine_congr (h : Chart ν M) (he : EqOn (normalize P R) (normalize P S) (Ioi 0)) :
    readLine P ν M R = readLine P ν M S :=
  integral_congr_ae (h.sites.mono fun _ hu => pair_congr hu he)

theorem host_congr (hp : Physical P) (h : ∀ x, 0 ≤ x → R x = S x) :
    host P R = host P S := by
  have hn : EqOn (normalize P R) (normalize P S) (Ioi 0) := by
    intro s hs
    have hs' : 0 < s := hs
    simp only [normalize, h _ (by positivity : 0 ≤ P.m^2*s)]
  have hv : seShellVal R P.m = seShellVal S P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [tail_eq h (shellArg_nonneg P.m hx)]
  have hs : seShellSlope R P.m = seShellSlope S P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have ha := shellArg_nonneg P.m hx
    simp only [tail_eq h ha, h _ ha]
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  simp only [host_readings, readLine_congr (chartL P ha hb _) hn,
    readLine_congr (chartS P ha hb _) hn, readLine_congr (chartC P ha hb _) hn,
    readLine_congr (cross_chart _ _) hn, readLine_congr value_chart hn,
    readLine_congr mass_chart hn, hs, hv]

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open ChainPilot
open ChainPilot.Same.Folded (mass factor supported resolvent_eq pull_null)
open ChainPilot.Marked.Coil.Panel.Ports.Single
open TraceLine.Frame (host radialThree cubicRead cubic_rule cubic_pole)
open ChainPilot.Insert (photon)
open ChainProof.SetCK (setCKKernelPairSum)
open QFT.Fold
open QFT.Corner (square both inside J μ)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {h : ℝ → ℝ} {A : ℝ}

/-- The folded weight divided by the spectral mass, in the fourth-root chart. -/
def poleWeight (h : ℝ → ℝ) (u : ℝ × ℝ) :=
  weight h u * u.1 ^ 2 / 4

theorem poleWeight_integrable (hh : Suitable h A) : Integrable (poleWeight h) square := by
  have hi := (QFT.Fold.total hh).1
  refine hi.abs.mono' (((weight_meas hh).mul (measurable_fst.pow_const 2)).div_const 4).aestronglyMeasurable ?_
  filter_upwards [both] with u hu
  rw [poleWeight, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg u.1), abs_of_pos
    (by norm_num : (0 : ℝ) < 4)]
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one (by norm_num : (0 : ℝ) < 4) |>.mpr
    ((pow_le_one₀ hu.1.1.le hu.1.2.le).trans (by norm_num)))

theorem poleWeight_eq {u : ℝ × ℝ} (hu : u.1 ∈ J) :
    poleWeight h u * mass u.1 = weight h u / u.1 ^ 2 := by
  have hx := hu.1
  unfold poleWeight mass
  field_simp

/-- The analytic square of the complete bubble in folded spectral form. -/
def foldedReference (P : Params) (h : ℝ → ℝ) : ℂ → ℂ :=
  TraceLine.SpectralLift.integral square (poleWeight h) (fun u => mass u.1)
    (TraceLine.SpectralLift.poles P)

theorem foldedReference_axis (hp : OrderNine.Regulated P) {q : ℝ} (hq : 0 ≤ q) :
    foldedReference P h ↑(P.m^2*q : ℝ) =
      ↑(strength P * fold h (QFT.Fold.resolvent q) : ℝ) := by
  rw [fold, ← integral_const_mul]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := square)
    (f := fun u => strength P * applyTo h (QFT.Fold.resolvent q) u))
  unfold foldedReference TraceLine.SpectralLift.integral
  refine integral_congr_ae (both.mono fun u hu => ?_)
  have ht := supported hu.1
  simp only [TraceLine.SpectralLift.poles, max_eq_right ht, TraceLine.signal_eq hp,
    Complex.real_smul, ← ofReal_mul, applyTo, resolvent_eq hu.1 hq]
  rw [← mul_assoc (poleWeight h u), poleWeight_eq hu.1]
  congr 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem foldedReference_line (hp : ChainPilot.KS.Physical P) (hf : Fermions P H)
    (x : ℝ) (hx : 0 ≤ x) :
    radialThree P (foldedReference P (foldedProfile P H)) x = lineC P H x := by
  have hm := pow_ne_zero 2 hp.hm.ne'
  let q := x / P.m^2
  have hq : 0 ≤ q := div_nonneg hx (sq_nonneg _)
  have hmul : P.m^2*q = x := mul_div_cancel₀ _ hm
  have he := foldedReference_axis (h := foldedProfile P H) hp.toRegulated hq
  have hq' : fold (foldedProfile P H) (QFT.Fold.resolvent q) =
      regulatedP P H (P.m ^ 2 * q) ^ 2 := (hf.folded_square hq).2
  rw [hq', hmul] at he
  rw [radialThree, radial, TraceLine.Frame.mark, max_eq_left hx, he, ofReal_re,
    ← mul_assoc (units P), strength_cancel hp.toRegulated, one_mul, lineC]
  ring

theorem folded_reading (hp : ChainPilot.KS.Physical P) (hh : Suitable h A) :
    cubicRead P (foldedReference P h) =
      fold h (factor (Cubic.response P P.mγ P.Λ)) := by
  have hmeas : Measurable (fun u : ℝ × ℝ => mass u.1) := by unfold mass; fun_prop
  unfold foldedReference
  rw [(TraceLine.SpectralLift.family hp.toRegulated).commute (cubic_rule hp)
    (poleWeight_integrable hh) hmeas]
  have hA : ∀ᵐ u ∂μ, (TraceLine.lo P)^2 ≠ mass u := by
    apply pull_null
    filter_upwards [ChainProof.SetCRegDisp.ae_ne_heavy_spectral_mass P.m P.mγ] with t ht
    exact ht.symm
  have hB : ∀ᵐ u ∂μ, (TraceLine.hi P)^2 ≠ mass u := by
    apply pull_null
    filter_upwards [ChainProof.SetCRegDisp.ae_ne_heavy_spectral_mass P.m P.Λ] with t ht
    exact ht.symm
  refine integral_congr_ae ?_
  filter_upwards [both, Measure.quasiMeasurePreserving_fst.ae hA,
    Measure.quasiMeasurePreserving_fst.ae hB] with u hu ha hb
  have ht := supported hu.1
  have he := TraceLine.SpectralLift.admitted hp.toRegulated ht
  have hT : TraceLine.opening P ≤ mass u.1 :=
    (TraceLine.opening_le hp.toRegulated).trans ((by norm_num : (1 : ℝ) ≤ 4).trans ht)
  change poleWeight h u * cubicRead P
    (fun z => (↑(max 4 (mass u.1)) : ℂ) * signal P (max 4 (mass u.1)) z) = _
  rw [max_eq_right ht,
    (cubic_rule hp).real (TraceLine.eligible hp.toRegulated he) (mass u.1),
    cubic_pole hp hT ha hb]
  rw [← mul_assoc, poleWeight_eq hu.1]
  unfold applyTo ChainPilot.Same.Folded.factor
  ring

theorem fixed_fold (hp : ChainPilot.KS.Physical P) (hf : Fermions P H) :
    Family.IIc.fixed P H = fold (foldedProfile P H) (Cubic.stage P (P.mγ,P.Λ)) := by
  have h := pull_null (Cubic.response_ae hp.he hp.hm hp.hγ hp.hL)
  have h' : ∀ᵐ u ∂square,
      Cubic.kernel P P.mγ P.Λ (mass u.1) = Cubic.response P P.mγ P.Λ (mass u.1) :=
    Measure.quasiMeasurePreserving_fst.ae h
  change host P (lineC P H) = _
  rw [← TraceLine.Frame.host_congr hp (foldedReference_line hp hf),
    ← cubicRead, folded_reading hp hf.folded_suitable]
  exact integral_congr_ae (h'.mono fun u hu => by
    simp only [applyTo, ChainPilot.Same.Folded.factor, Cubic.stage, hu])

theorem Fermions.photonIIc (hf : Fermions P H) :
    Tendsto (fun p : ℝ × ℝ => Family.IIc.fixed { P with mγ := p.1, Λ := p.2 } H)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Family.IIc.dispersion P H)) := by
  rw [← hf.folded_dispersion]
  refine (folded_tendsto (P := P) hf.folded_suitable hf.he hf.hm).congr' ?_
  have hm := hf.hm
  have e : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 (2 * P.m) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [e.prod_inl atTop, (eventually_ge_atTop (2 * P.m)).prod_inr (𝓝[>] (0 : ℝ))]
    with p ha hb
  let X := { P with mγ := p.1, Λ := p.2 }
  have hp : ChainPilot.KS.Physical X :=
    ⟨⟨hf.he,hf.hm,ha.1,(show 0 < 2*P.m by positivity).trans_le hb,
      hf.electron.first,hf.electron.second,hf.electron.charge,hf.electron.mass⟩,
      ha.2.trans_le hb,ha.2⟩
  have hfX : Fermions X H := ⟨hf.he,hf.hm,hf.heavy,hf.electron,hf.pairs⟩
  exact (fixed_fold hp hfX).symm

/-- The joint photon window for the group with two bubbles on one photon. -/
theorem photonIIc : PhotonLimit .IIc :=
  photon_of_tendsto fun hf => hf.photonIIc

#print axioms photonIIc

end QED.FourLoop.MuonTau

end

end
