module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock12 : gridBlock (gridIaSingle 0.00483633159) (-446) 16 = (⟨412935567713074280223642079, 412935567713074280223642095, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock13 : gridBlock (gridIaSingle 0.00483633159) (-430) 16 = (⟨10909120628554091756703862835274, 10909120628554091756703862835290, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock14 : gridBlock (gridIaSingle 0.00483633159) (-414) 16 = (⟨288202136588623821336869377843923819, 288202136588623821336869377843923835, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock15 : gridBlock (gridIaSingle 0.00483633159) (-398) 16 = (⟨7613855814999500718692276326767039708228, 7613855814999500718692276326767039708244, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
