module

public import QED.FourLoop.MuonTau.Assembly
public import QED.FourLoop.MuonTau.AllBounds
public import QED.FourLoop.MuonTau.Prescription
public import QED.FourLoop.MuonTau.ShellShares
public import QED.FourLoop.MuonTau.ReduceIa
public import QED.FourLoop.MuonTau.ReduceIb
public import QED.FourLoop.MuonTau.ReduceIIa
public import QED.FourLoop.MuonTau.ReduceIIc
public import QED.FourLoop.MuonTau.PhotonIIa
public import QED.FourLoop.MuonTau.PhotonIIc

/-!
# Muon and tau loops in four groups of four-loop diagrams

The thirteen statements, without any hypothesis left: for the measured ratios of the lepton
masses, the contributions of muon and tau loops to the groups I(a), I(b), II(a) and II(c)
exist, are unique, and lie in the given intervals.
-/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- The eleven integrals lie in their intervals for all mass ratios in the measured ranges. -/
theorem bounds : Bounds where
  Ia_muon := singleIa_muon_bounds
  Ia_tau := singleIa_tau_bounds
  Ia_both := mixedIa_bounds
  Ib_muon := singleIb_muon_bounds
  Ib_tau := singleIb_tau_bounds
  Ib_both := mixedIb_bounds
  IIa_muon := singleIIa_muon_bounds
  IIa_tau := singleIIa_tau_bounds
  IIc_muon := singleIIc_muon_bounds
  IIc_tau := singleIIc_tau_bounds
  IIc_both := mixedIIc_bounds

/-- All thirteen statements about muon and tau loops. -/
theorem statements : Statements :=
  assemble prescription shareLaws evaluationIa reduceIb evaluationIIa reduceIIc
    photonIIa photonIIc bounds

end QED.FourLoop.MuonTau

end
