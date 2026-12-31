module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock4 : gridBlock (gridIaSingle 0.000287604) (-574) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock5 : gridBlock (gridIaSingle 0.000287604) (-558) 16 = (⟨-4, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock6 : gridBlock (gridIaSingle 0.000287604) (-542) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock7 : gridBlock (gridIaSingle 0.000287604) (-526) 16 = (⟨109, 125, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
