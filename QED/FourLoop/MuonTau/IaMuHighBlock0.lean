module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock0 : gridBlock (gridIaSingle 0.00483633181) (-638) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock1 : gridBlock (gridIaSingle 0.00483633181) (-622) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock2 : gridBlock (gridIaSingle 0.00483633181) (-606) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock3 : gridBlock (gridIaSingle 0.00483633181) (-590) 16 = (⟨-5, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
