module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock0 : gridBlock (gridIaSingle 0.00483633159) (-638) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock1 : gridBlock (gridIaSingle 0.00483633159) (-622) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock2 : gridBlock (gridIaSingle 0.00483633159) (-606) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock3 : gridBlock (gridIaSingle 0.00483633159) (-590) 16 = (⟨-5, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
