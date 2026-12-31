module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock0 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-638) 16 = (⟨-9010824, 9010824, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock1 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-622) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock2 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-606) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock3 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-590) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
