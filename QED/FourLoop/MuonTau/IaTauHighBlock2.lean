module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock8 : gridBlock (gridIaSingle 0.000287604) (-510) 16 = (⟨2997776, 2997792, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock9 : gridBlock (gridIaSingle 0.000287604) (-494) 16 = (⟨79196778907, 79196778923, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock10 : gridBlock (gridIaSingle 0.000287604) (-478) 16 = (⟨2092256715384709, 2092256715384725, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauHighBlock11 : gridBlock (gridIaSingle 0.000287604) (-462) 16 = (⟨55274194520085065924, 55274194520085065940, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
