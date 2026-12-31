module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock8 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-510) 16 = (⟨135, 151, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock9 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-494) 16 = (⟨3704877, 3704893, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock10 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-478) 16 = (⟨97877350705, 97877350721, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock11 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-462) 16 = (⟨2585768602246895, 2585768602246911, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
