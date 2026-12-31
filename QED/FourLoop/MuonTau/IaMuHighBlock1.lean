module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock4 : gridBlock (gridIaSingle 0.00483633181) (-574) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock5 : gridBlock (gridIaSingle 0.00483633181) (-558) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock6 : gridBlock (gridIaSingle 0.00483633181) (-542) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock7 : gridBlock (gridIaSingle 0.00483633181) (-526) 16 = (⟨32081, 32097, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
