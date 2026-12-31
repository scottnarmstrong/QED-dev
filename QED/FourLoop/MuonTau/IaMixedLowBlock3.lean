module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock12 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-446) 16 = (⟨68293960563900930557, 68293960563900930573, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock13 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-430) 16 = (⟨1804221075262251821843685, 1804221075262251821843701, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock14 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-414) 16 = (⟨47664737284853369124156456611, 47664737284853369124156456627, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedLowBlock15 : gridBlock (gridIaMixed 0.00483633159 0.000287566) (-398) 16 = (⟨1259228822667338788495169958249380, 1259228822667338788495169958249396, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
