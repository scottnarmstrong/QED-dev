module

public import QED.FourLoop.MuonTau.IaDirectGrid

/-! Kernel replay of direct one-loop interval evaluations at consecutive photon nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock16 : gridBlock (gridIaSingle 0.000287566) (-382) 16 = (⟨711123305986933863424305156158692482807812, 711123305986933863424305156158692482807828, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock17 : gridBlock (gridIaSingle 0.000287566) (-366) 16 = (⟨18786780634449015934658606791900693764078016163, 18786780634449015934658606791900693764078016179, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock18 : gridBlock (gridIaSingle 0.000287566) (-350) 16 = (⟨496317760415696742394048977978675845048090400835490, 496317760415696742394048977978675845048090400835506, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval computed on these consecutive nodes. -/
theorem iaTauLowBlock19 : gridBlock (gridIaSingle 0.000287566) (-334) 16 = (⟨13111949519022858483713925612570972883330026776549104853, 13111949519022858483713925612570972883330026776549104871, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
