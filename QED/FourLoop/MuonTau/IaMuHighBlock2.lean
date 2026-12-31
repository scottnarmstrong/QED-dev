module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock8 : gridBlock (gridIaSingle 0.00483633181) (-510) 16 = (⟨847720173, 847720189, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock9 : gridBlock (gridIaSingle 0.00483633181) (-494) 16 = (⟨22395459375536, 22395459375552, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock10 : gridBlock (gridIaSingle 0.00483633181) (-478) 16 = (⟨591653485343403238, 591653485343403254, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaMuHighBlock11 : gridBlock (gridIaSingle 0.00483633181) (-462) 16 = (⟨15630572289186918831829, 15630572289186918831845, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
