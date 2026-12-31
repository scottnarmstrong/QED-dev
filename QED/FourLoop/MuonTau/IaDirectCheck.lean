module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! # Direct numerical test on a short block of the I(a) grid -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Four representative muon nodes give a positive finite sum. -/
theorem directSample : (gridBlock (gridIaSingle 0.00483633159) 60 4).geRat 0 = true := by
  decide +kernel

end QED.FourLoop.MuonTau
end
