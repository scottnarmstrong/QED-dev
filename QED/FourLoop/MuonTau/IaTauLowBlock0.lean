module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock0 : gridBlock (gridIaSingle 0.000287566) (-638) 16 = (⟨-240553009192, 240553009192, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock1 : gridBlock (gridIaSingle 0.000287566) (-622) 16 = (⟨-27080, 27080, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock2 : gridBlock (gridIaSingle 0.000287566) (-606) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock3 : gridBlock (gridIaSingle 0.000287566) (-590) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
