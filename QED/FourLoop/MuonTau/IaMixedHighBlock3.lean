module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock12 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-446) 16 = (⟨68312017188695221325, 68312017188695221341, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock13 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-430) 16 = (⟨1804698103431843476757571, 1804698103431843476757587, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock14 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-414) 16 = (⟨47677339633142508647339355064, 47677339633142508647339355080, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMixedHighBlock15 : gridBlock (gridIaMixed 0.00483633181 0.000287604) (-398) 16 = (⟨1259561757266435377882835049748461, 1259561757266435377882835049748477, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
