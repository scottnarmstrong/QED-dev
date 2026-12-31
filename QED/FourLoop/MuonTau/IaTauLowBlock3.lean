module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock12 : gridBlock (gridIaSingle 0.000287566) (-446) 16 = (⟨1459873091842444826042148, 1459873091842444826042164, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock13 : gridBlock (gridIaSingle 0.000287566) (-430) 16 = (⟨38567594817493396274365582015, 38567594817493396274365582031, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock14 : gridBlock (gridIaSingle 0.000287566) (-414) 16 = (⟨1018896353606382538475555328006800, 1018896353606382538475555328006816, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock15 : gridBlock (gridIaSingle 0.000287566) (-398) 16 = (⟨26917669725193714666484712476728667413, 26917669725193714666484712476728667429, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
