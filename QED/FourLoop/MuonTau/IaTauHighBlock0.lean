module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock0 : gridBlock (gridIaSingle 0.000287604) (-638) 16 = (⟨-240171886210, 240171886210, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock1 : gridBlock (gridIaSingle 0.000287604) (-622) 16 = (⟨-27038, 27038, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock2 : gridBlock (gridIaSingle 0.000287604) (-606) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock3 : gridBlock (gridIaSingle 0.000287604) (-590) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
