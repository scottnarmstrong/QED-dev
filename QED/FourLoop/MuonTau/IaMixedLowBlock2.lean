module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock8 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-510) 16 = (⟨135, 151, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock9 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-494) 16 = (⟨3703896, 3703912, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock10 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-478) 16 = (⟨97851479203, 97851479219, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock11 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-462) 16 = (⟨2585085117036280, 2585085117036296, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
