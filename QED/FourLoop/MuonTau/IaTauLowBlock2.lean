module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock8 : gridBlock (gridIaSingle 0.000287566) (-510) 16 = (⟨2996982, 2996998, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock9 : gridBlock (gridIaSingle 0.000287566) (-494) 16 = (⟨79175852362, 79175852378, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock10 : gridBlock (gridIaSingle 0.000287566) (-478) 16 = (⟨2091703868349440, 2091703868349456, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock11 : gridBlock (gridIaSingle 0.000287566) (-462) 16 = (⟨55259589154336924649, 55259589154336924665, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
