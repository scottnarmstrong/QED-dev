module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock4 : gridBlock (gridIaSingle 0.00483633159) (-574) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock5 : gridBlock (gridIaSingle 0.00483633159) (-558) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock6 : gridBlock (gridIaSingle 0.00483633159) (-542) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock7 : gridBlock (gridIaSingle 0.00483633159) (-526) 16 = (⟨32081, 32097, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
