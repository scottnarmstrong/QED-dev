module

public import QED.FourLoop.MuonTau.IaMuonBounds
public import QED.FourLoop.MuonTau.IaTauMixedBounds
public import QED.FourLoop.MuonTau.IbBounds
public import QED.FourLoop.MuonTau.VertexBounds
public import QED.FourLoop.MuonTau.SubtotalBounds

/-! # The approved signed subtotal on the full mass and coupling rectangle -/

@[expose] public section

open Set

namespace QED.FourLoop.MuonTau

/-- Uniform signed subtotal in the anomaly, using the approved inverse coupling interval. -/
theorem subtotal_bounds {y z aInv : ℝ}
    (hy : y ∈ Icc 0.00483633159 0.00483633181)
    (hz : z ∈ Icc 0.000287566 0.000287604)
    (ha : aInv ∈ Icc 137.035999156 137.035999198) :
    subtotal y z aInv ∈ Ioo (-5.266460e-15) (-5.266450e-15) :=
  subtotal_of_row_bounds ha (singleIa_muon_tight hy) (singleIa_tau_tight hz) (mixedIa_tight hy hz)
    (singleIb_muon_tight hy) (singleIb_tau_tight hz) (mixedIb_tight hy hz)
    (singleIIa_muon_tight hy) (singleIIa_tau_tight hz)
    (singleIIc_muon_tight hy) (singleIIc_tau_tight hz) (mixedIIc_tight hy hz)

end QED.FourLoop.MuonTau
end
