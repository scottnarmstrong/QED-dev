module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock12 : gridBlock (gridIaSingle 0.000287604) (-446) 16 = (⟨1460258943072584768826004, 1460258943072584768826020, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock13 : gridBlock (gridIaSingle 0.000287604) (-430) 16 = (⟨38577788411708553411164611137, 38577788411708553411164611153, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock14 : gridBlock (gridIaSingle 0.000287604) (-414) 16 = (⟨1019165652639031983518168914355166, 1019165652639031983518168914355182, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock15 : gridBlock (gridIaSingle 0.000287604) (-398) 16 = (⟨26924784190166049132387041421587906492, 26924784190166049132387041421587906508, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
