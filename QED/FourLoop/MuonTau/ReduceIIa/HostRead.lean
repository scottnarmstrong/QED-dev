module

public import QED.FourLoop.MuonTau.Links

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetCRegDisp
open QED.ChainPilot.Dispersion.Continuation (Expansion)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

namespace QED.FourLoop.MuonTau

variable {P : Params} {E : Ct} {f : ℂ → ℂ} {R : ℝ → ℝ}

/-- Uniqueness on massive-photon signals identifies the marked functional for
any admissible analytic polarization vanishing at zero and real on the positive axis. -/
theorem analytic_host (hp : ChainPilot.KS.Physical P) (hd : lower P E)
    (hf : Expansion (ChainPilot.Marked.Coil.Tube.Second.threshold P) 1 f)
    (hz : f 0 = 0) (hr : ∀ s : ℝ, 0 < s → ((f s).re : ℂ) = f s) :
    hostValue P E f = formula P f := by
  have hj := Resolvent.vanishes hp.toRegulated (Resolvent.restrict (functional hp.toRegulated E))
    (Frame.closed hp) (fun T ht => (at_signal hp hd ht).trans (Frame.all_masses hp ht).symm)
  have hk := Resolvent.kernel hp.toRegulated hj hf hr
  simpa [Resolvent.normalize, hz, sub_eq_zero] using hk

/-- Every chart only samples the radial line at positive arguments. -/
theorem chart_radial (hp : Regulated P) {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : (ℝ → ℝ) → Ω → ℝ} (h : Chart μ M) :
    read P μ M f = ∫ u, M (Frame.normalize P (radial P f)) u ∂μ :=
  integral_congr_ae (h.sites.mono fun _ hM => pair_congr hM (scale_line hp f))

/-- The real host reads the radial function of any analytic insertion. -/
theorem formula_radial (hp : ChainPilot.KS.Physical P) :
    formula P f = Frame.host P (radial P f) := by
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  have hm : main P f = openTerms (lo P) (hi P) (Frame.normalize P (radial P f)) := by
    simp only [main, openTerms, readL, readS, readC,
      chart_radial hp.toRegulated (chartL P ha hb _),
      chart_radial hp.toRegulated (chartS P ha hb _),
      chart_radial hp.toRegulated (chartC P ha hb _)]
  have hx : crossed P f = read P (Δ 4) (cross (lo P) (hi P)) f := rfl
  simp only [formula, Frame.host, hm, remainder, hx, charge, mass, share,
    chart_radial hp.toRegulated (cross_chart _ _), chart_radial hp.toRegulated value_chart,
    chart_radial hp.toRegulated mass_chart]

/-- The marked response, with its shell contribution, has the real radial host value. -/
theorem hostValue_radial (hp : ChainPilot.KS.Physical P) (hd : lower P E)
    (hf : Expansion (ChainPilot.Marked.Coil.Tube.Second.threshold P) 1 f)
    (hz : f 0 = 0) (hr : ∀ s : ℝ, 0 < s → ((f s).re : ℂ) = f s) :
    hostValue P E f = Frame.host P (radial P f) :=
  (analytic_host hp hd hf hz hr).trans (formula_radial hp)

end QED.FourLoop.MuonTau

end
end
