module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock0 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-638) 16 = (⟨-9020355, 9020355, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock1 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-622) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock2 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-606) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock3 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-590) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
