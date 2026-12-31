module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock4 : gridBlock (gridIaSingle 0.000287566) (-574) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock5 : gridBlock (gridIaSingle 0.000287566) (-558) 16 = (⟨-4, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock6 : gridBlock (gridIaSingle 0.000287566) (-542) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock7 : gridBlock (gridIaSingle 0.000287566) (-526) 16 = (⟨109, 125, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
