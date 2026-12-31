module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock4 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-574) 16 = (⟨-16, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock5 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-558) 16 = (⟨-4, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock6 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-542) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock7 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-526) 16 = (⟨0, 16, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
