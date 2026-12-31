module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock12 : gridBlock (gridIaSingle 0.00483633181) (-446) 16 = (⟨412935605282025105623427498, 412935605282025105623427514, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock13 : gridBlock (gridIaSingle 0.00483633181) (-430) 16 = (⟨10909121621067811784039422623444, 10909121621067811784039422623460, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock14 : gridBlock (gridIaSingle 0.00483633181) (-414) 16 = (⟨288202162809305070079647694143993746, 288202162809305070079647694143993762, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock15 : gridBlock (gridIaSingle 0.00483633181) (-398) 16 = (⟨7613856507709446460534374562206123729519, 7613856507709446460534374562206123729535, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
