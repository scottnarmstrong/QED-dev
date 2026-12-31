module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock8 : gridBlock (gridIaSingle 0.00483633159) (-510) 16 = (⟨847720096, 847720112, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock9 : gridBlock (gridIaSingle 0.00483633159) (-494) 16 = (⟨22395457337993, 22395457338009, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock10 : gridBlock (gridIaSingle 0.00483633159) (-478) 16 = (⟨591653431514669622, 591653431514669638, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuLowBlock11 : gridBlock (gridIaSingle 0.00483633159) (-462) 16 = (⟨15630570867114822858754, 15630570867114822858770, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
